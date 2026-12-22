/* Option 4: Layer-mask clique search for BoxCube n x n x n.
 *
 * PROBLEM REDUCTION (justified):
 *   A cube is GOOD iff every PAIR of z-layers has no shared rectangle.
 *   Proof sketch: any box uses exactly two distinct x's, y's, z's; its 8 corners
 *   lie in two layers at positions determined by {x1,x2}×{y1,y2}. If those 4 cells
 *   are filled in BOTH layers, the box is bad. Conversely if some pair of layers
 *   shares such a rectangle, that box exists. So pairwise-compatibility across all
 *   layer pairs is necessary and sufficient. This was verified empirically for n=3
 *   (crosscheck disagreements = 0) and matches brute4.c literal checker.
 *
 * SEARCH STRUCTURE:
 *   We choose n layer masks m_0,...,m_{n-1} ∈ [0,2^(n²)) maximizing total popcount
 *   subject to compat(m_i,m_j)=1 for all i<j. This is a maximum-weight clique in the
 *   compatibility graph with vertices=masks, edges=compatible pairs (including loops).
 *
 * KEY OPTIMIZATIONS:
 *   1. Precompute compat[] as symmetric boolean table indexed by mask pair.
 *      Store upper triangle with offsets: compat_row[a] points to array of size LM-a.
 *   2. Order layers by numeric mask value (non-decreasing) for symmetry breaking.
 *      JUSTIFICATION: any solution can be reordered so masks appear in non-decreasing order;
 *      since we're maximizing sum and compat is symmetric, reordering doesn't change feasibility or value.
 *   3. Bound prune at each depth: if cur_sum + remaining_slots * max_possible_pop ≤ best_total, cut.
 *   4. No assumed answer — exhaustive exploration with sound pruning only.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 5
#define LM_MAX (1u<<(MAXN*MAXN)) /* 2^25 for n=5 safety margin */

static int N;                /* current dimension */
static uint32_t LM;          /* 1 << (N*N) */
static unsigned char pc[LM_MAX];     /* popcount table up to LM_MAX */
static uint8_t *rows;                /* dynamically allocated: rows[mask*N + y] */

/* compat storage: symmetric, stored as upper triangle in flat array with offsets.
 * compat_row[a] is a pointer to (LM - a) bytes; entry [k] represents pair (a, a+k).
 */
static uint8_t **compat_row; /* allocated dynamically: size LM pointers, each → (LM-a) bytes */

/* per-depth candidate buffers: each recursion level needs its OWN buffer.
 * (A single shared static buffer is a bug: a child's collection clobbers the
 * parent's list mid-iteration, corrupting both completeness and canonicity.)
 * Allocated in main once LM is known: (MAXN+1) rows of LM uint32_t. */
static uint32_t *cand_buf;

/* progress tracking */
static double search_start_wall;
static unsigned long long nodes_expanded = 0;
static int best_total = -1;
static uint32_t best_layers[MAXN];
static unsigned int max_layer_pc; /* trivial upper bound on single-layer popcount = N² */

/* forward decls */
static void dfs(int depth, uint32_t cur_sum, uint32_t prev_mask, uint32_t *layers);

int main(int argc, char **argv){
    if(argc < 2){ fprintf(stderr,"usage: %s N [--crosscheck]\n", argv[0]); return 1; }
    N = atoi(argv[1]);
    int crosscheck = (argc>2 && strcmp(argv[2],"--crosscheck")==0);

    LM = 1u << (N*N);
    if(LM > LM_MAX){ fprintf(stderr,"N too large\n"); return 1; }

    /* allocate compat row pointers */
    compat_row = calloc(LM, sizeof(uint8_t*));
    if(!compat_row){ fprintf(stderr,"OOM alloc compat_row ptrs\n"); exit(2); }

    /* allocate and build popcount table + row extraction */
    rows = calloc(LM * N, sizeof(uint8_t));
    if(!rows){ fprintf(stderr,"OOM alloc rows\n"); exit(2); }
    for(uint32_t m=0; m<LM; m++){
        pc[m] = __builtin_popcount(m);
        for(int y=0; y<N; y++) rows[m*N + y] = (m >> (N*y)) & ((1u<<N)-1);
    }

    /* allocate per-depth candidate buffers: (MAXN+1) levels x LM masks */
    cand_buf = calloc((size_t)(MAXN + 1) * LM, sizeof(uint32_t));
    if(!cand_buf){ fprintf(stderr,"OOM alloc cand_buf\n"); exit(2); }

    /* allocate upper-triangular compat storage */
    for(uint32_t a=0; a<LM; a++){
        uint32_t len = LM - a;
        compat_row[a] = calloc(len, sizeof(uint8_t));
        if(!compat_row[a]){ fprintf(stderr,"OOM compat row %u\n",a); exit(2); }
    }

    /* build compat table using literal rectangle criterion */
    for(uint32_t a=0; a<LM; a++)
        for(uint32_t b=a; b<LM; b++){
            int ok = 1;
            for(int y1=0; y1<N && ok; y1++)
                for(int y2=y1+1; y2<N && ok; y2++){
                    uint32_t inter = rows[a*N+y1] & rows[b*N+y1] & rows[a*N+y2] & rows[b*N+y2];
                    if(__builtin_popcount(inter) >= 2) ok = 0;
                }
            compat_row[a][b-a] = (uint8_t)ok;
        }

    fprintf(stderr,"compat table built for N=%d, LM=%u\n",N,LM); fflush(stderr);

    /* optional random-pair crosscheck against literal checker */
    if(crosscheck){
        srand(987654321u);
        int bad = 0;
        for(int t=0; t<200000; t++){
            uint32_t a = (uint32_t)rand() & (LM-1);
            uint32_t b = (uint32_t)rand() & (LM-1);
            if(a>b){ uint32_t tmp=a; a=b; b=tmp; }

            /* literal check: enumerate all 4-corner rectangles explicitly */
            int lit_ok = 1;
            for(int x1=0;x1<N;x1++)for(int x2=x1+1;x2<N;x2++)
                for(int y1=0;y1<N;y1++)for(int y2=y1+1;y2<N;y2++){
                    int allfilled = ((a>>(N*y1+x1))&1) && ((a>>(N*y1+x2))&1)
                                 && ((a>>(N*y2+x1))&1) && ((a>>(N*y2+x2))&1)
                                 && ((b>>(N*y1+x1))&1) && ((b>>(N*y1+x2))&1)
                                 && ((b>>(N*y2+x1))&1) && ((b>>(N*y2+x2))&1);
                    if(allfilled){ lit_ok=0; break; }
                }

            int cw = compat_row[a][b-a];
            if(lit_ok != cw){ bad++; if(bad<=5) fprintf(stderr,"MISMATCH a=%u b=%u lit=%d tab=%d\n",a,b,lit_ok,cw); }
        }
        fprintf(stderr,"random-pair crosscheck mismatches: %d\n",bad); fflush(stderr);
        if(bad){ fprintf(stderr,"ABORT: compat predicate broken\n"); return 3; }
    }

    /* initial search state */
    memset(best_layers,0,sizeof best_layers);
    best_total = -1;
    nodes_expanded = 0;
    max_layer_pc = N*N; /* trivial upper bound per layer */
    search_start_wall = (double)clock()/CLOCKS_PER_SEC;

    uint32_t layers[MAXN];
    memset(layers,0,sizeof layers);
    dfs(0, 0, 0, layers);

    double elapsed = (double)clock()/CLOCKS_PER_SEC - search_start_wall;

    printf("n = %d\n",N);
    printf("DFS nodes expanded: %llu\n",nodes_expanded);
    printf("time: %.2f s\n",elapsed);
    printf("MAXIMUM filled count of a GOOD cube: %d\n",best_total);
    printf("one optimal layer set (sorted by numeric mask value):\n");
    for(int i=0;i<N;i++) printf("%u ",best_layers[i]);
    printf("\n");

    /* print best cube as grid layers */
    printf("\nBest cube (layers bottom-to-top):\n");
    for(int z=0; z<N; z++){
        uint32_t m = best_layers[z];
        for(int y=N-1;y>=0;y--){
            for(int x=0;x<N;x++) putchar(((m>>(N*y+x))&1)?'1':'0');
            putchar('\n');
        }
        if(z+1<N) putchar('\n');
    }

    return 0;
}

/* candidate sort for option-4 ordering: decreasing filled count (popcount),
 * ties broken by ascending mask value. This is the exploration order Rob
 * specified ("choose layers in order of decreasing filled count"). It does NOT
 * change which layer multisets are searched: every path still picks masks in
 * non-decreasing numeric order along depth (child requires m >= parent's mask),
 * so each multiset is enumerated exactly once. Sorting only reorders siblings,
 * which lets dense (high-fill) branches — and therefore strong incumbents and
 * strong bound pruning — appear early instead of late. */
static int cand_cmp(const void *a, const void *b){
    uint32_t ma = *(const uint32_t*)a, mb = *(const uint32_t*)b;
    if(pc[ma] != pc[mb]) return (int)pc[mb] - (int)pc[ma]; /* decreasing popcount */
    return (int)ma - (int)mb;                              /* ascending mask value */
}

static unsigned long long depth_nodes[MAXN+1]; /* nodes expanded per depth level */

static void dfs(int depth, uint32_t cur_sum, uint32_t prev_mask, uint32_t *layers){
    nodes_expanded++;
    depth_nodes[depth]++;

    /* periodic progress flush: at least every 60 s (protocol wants >= every 5 min),
     * with per-depth node counts so remaining work can be estimated */
    static double last_report = -1e9;
    double now = (double)clock()/CLOCKS_PER_SEC - search_start_wall;
    if(now - last_report >= 60.0){
        fprintf(stderr,"[progress] t=%.0fs nodes=%llu best=%d",now,nodes_expanded,best_total); fflush(stderr);
        for(int d=0; d<=N; d++) fprintf(stderr," d%d=%llu",d,depth_nodes[d]);
        fputc('\n',stderr); fflush(stderr);
        last_report = now;
    }

    /* base case: all N layers chosen */
    if(depth == N){
        /* signed compare: cur_sum is uint32_t, best_total may be -1 */
        if((long)cur_sum > (long)best_total){
            best_total = cur_sum;
            memcpy(best_layers, layers, sizeof best_layers);
            fprintf(stderr,"new best: %d (nodes=%llu)\n",best_total,nodes_expanded); fflush(stderr);
        }
        return;
    }

    /* bound prune. NOTE: must be signed comparison — best_total starts at -1,
     * and an unsigned compare would promote -1 to UINT_MAX and prune everything. */
    int remaining = N - depth;
    long ubound = (long)cur_sum + (long)remaining * (long)max_layer_pc;
    if(ubound <= best_total) return;

    /* collect all compatible candidates m >= prev_mask, then explore them in
     * decreasing-popcount order (option-4 ordering; see cand_cmp comment).
     * Each depth level uses its own slice of cand_buf — never shared. */
    uint32_t *buf = cand_buf + (size_t)depth * LM;
    int nc = 0;
    for(uint32_t m = prev_mask; m < LM; m++){
        /* bound: even this layer + max possible remaining can't beat best_total? */
        if((long)cur_sum + (long)pc[m] + (long)(remaining-1)*(long)max_layer_pc <= best_total)
            continue;
        /* check compat with ALL previously chosen layers */
        int compatible = 1;
        for(int j=0;j<depth;j++){
            uint32_t a = layers[j], b = m;
            if(a>b){ uint32_t t=a; a=b; b=t; }
            if(!compat_row[a][b-a]){ compatible=0; break; }
        }
        if(!compatible) continue;
        buf[nc++] = m;
    }
    qsort(buf, nc, sizeof buf[0], cand_cmp);

    for(int i=0;i<nc;i++){
        uint32_t m = buf[i];
        layers[depth] = m;
        dfs(depth+1, cur_sum + pc[m], m, layers);
    }
}
