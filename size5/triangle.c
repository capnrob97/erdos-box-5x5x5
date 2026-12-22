/* triangle.c -- n=5 near-limit cube search, SIMPLE rewrite of genproof.c.
 *
 * Written fresh 2026-12-21 after the previous session's tool output was lost;
 * genproof.c is kept UNTOUCHED as a reference only (it does not compile).
 * This program implements exactly the four steps agreed for this project:
 *
 *   (a) For each 12-grid E (the step-1 representatives of enum12.c, i.e. the
 *       2 canonical classes of pc=12 rectangle-free 5x5 grids under row/col
 *       permutations + transpose), list every layer CONTAINING E whose
 *       popcount is in the proved band for the target (see below).
 *   (b) Pairs L1, L2 from that list with L1 & L2 == E EXACTLY.
 *   (c) For each pair, all L3 whose overlap with BOTH is exactly 12 cells
 *       (the third vertex of the forced exact-12 triangle; STEP3_GRAPH.md).
 *   (d) The last two layers L4, L5: each compatible with ALL placed layers,
 *       total == target. Every completion is re-verified by the literal
 *       8-corner box test before being counted.
 *
 * SOUNDNESS / PROVED FACTS USED (all from BOUNDS_n5.md, written before use):
 *   - A cube is GOOD iff every pair of z-layers is compatible; compat(A,B)
 *     means the common filled cells contain no rectangle (two rows x two
 *     columns). The literal criterion below is copied verbatim from
 *     phaseb.c / brute4_layer.c (validated ground truth): bad iff some row
 *     pair's intersection masks share >= 2 columns.
 *   - Bound 1: compatible => |A & B| <= 12.
 *   - Bound 3: compatible => pc(A) + pc(B) <= 37 (union <= 25 cells, overlap
 *     <= 12).
 *   - Bound 5: T <= 90 for any GOOD cube; at T=90 every pair overlaps exactly
 *     12; at T=89 at least 7 of 10 pairs do, and Mantel forces an exact-12
 *     triangle {L1,L2,L3} (STEP3_GRAPH.md). So steps (b)+(c) are exhaustive
 *     for targets 89/90: every such cube has a pair with L1&L2 = E (a pc=12
 *     rect-free grid, hence one of the enum12 classes up to symmetry) and an
 *     L3 overlapping both in exactly 12.
 *   - Bound 6 / 6b layer band: for target T >= 89 every layer has
 *       max(1, T-76) <= pc <= min(floor((148-T)/3), 25).
 *     For control targets below 89 the lower limit stays 1 and the upper is
 *     Bound 6b (proved at ANY total). The program computes both from T; no
 *     value is assumed. Note every pool member contains E, so pc >= 12 always.
 *   - Symmetry: global row/col permutations + transpose map GOOD cubes to
 *     GOOD cubes preserving T, and can map any pc=12 rect-free grid onto one
 *     of the two enum12 class reps (enum12.c justification). Hence pinning
 *     E to a class rep loses no cube; each cube is found once per rep whose
 *     class contains its pinned intersection.
 *
 * PRECOMPUTATION (per Rob's instruction): for every candidate layer we build,
 * once per E, the full list of pool members it is compatible with (bitset),
 * so steps (b),(c),(d) only ever test pairs from those lists.
 *
 * BIT CONVENTIONS: cell(x,y) filled <=> bit (N*y + x) set in the layer mask;
 * row y of a mask = (m >> N*y) & 31 with bit x = column x. The two class reps
 * below were cross-checked against results/enum12_classes.txt by reversing
 * each printed line (file prints "%05b" = columns x=4..0, rows y=4 first):
 * rep0 = 0x32a63e = 3319358, rep1 = 0x32aad9 = 3320537. selftest asserts it.
 *
 * MODES:
 *   ./triangle gen TARGET [--tmax SEC] [--cap K]
 *       Run the full search for total == TARGET (default tmax 2100 s = 35 min,
 *       per protocol "no run longer than ~30-60 min without go-ahead").
 *       --cap K: stop after finding K cubes (control runs only).
 *   ./triangle check L0 L1 L2 L3 L4
 *       Literal box test on 5 decimal layer masks; prints GOOD/BAD + total.
 *   ./triangle selftest
 *       Verify the two hardcoded class reps match enum12_classes.txt exactly,
 *       are pc=12 and rectangle-free; that compat()/overlap() agree with a
 *       naive brute force on random masks; and that cube_good_check() agrees
 *       with an independent 8-corner enumeration on random cubes.
 *
 * Build: gcc -O2 -Wall -Wextra -o triangle triangle.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define N 5
#define NN (N*N)
typedef uint32_t mask_t;

static double T0;                 /* wall clock at start, for caps/progress */
static double tmax_sec = 2100.0;  /* hard cap per run */

/* search counters (declared early so tick_check can report them) */
static long long n_pairs_raw = 0, n_pairs_compat = 0;
static long long n_triples = 0, n_cubes = 0;
static long long n_pairs_processed = 0;   /* chunk-mode coverage counter */

/* fast stage-c state (Rob 2026-12-22 08:38):
 *   g_bm        - bitmap over all 2^25 masks: "is this mask in the pool?"
 *   use_oldc    - 1 = force the legacy full-scan stage c (equivalence tests)
 *   chunk_lo/hi - [lo,hi) window of raw anchor-pair indices for chunk mode
 *   ckpt_path   - checkpoint file when chunking; NULL otherwise */
static uint8_t *g_bm = NULL;
static int use_oldc = 0;
static long long chunk_lo = -1, chunk_hi = -1;
static const char *ckpt_path = NULL;
static double last_prog = 0.0;

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}
static void tick_check(const char *where) {
    double t = now() - T0;
    if (t > tmax_sec) {
        fprintf(stderr, "[TIMECAP] %s at t=%.0fs -- aborting run\n", where, t);
        exit(2);
    }
    if (t - last_prog >= 300.0) {
        last_prog = t;
        fprintf(stderr, "[progress] %s t=%.0fs pairs_raw=%lld pairs_compat=%lld triples=%lld cubes=%lld\n",
                where, t, n_pairs_raw, n_pairs_compat, n_triples, n_cubes);
        fflush(stderr);
    }
}

/* ---------------- basic tables ---------------- */

static int PC[1 << NN];              /* popcount of every mask */
static uint8_t ROWS[(1 << NN) * N];  /* rows[m*N+y] = (m >> 5y) & 31, bit x = col x */

/* compatibility: common filled cells contain no rectangle.
 * BAD iff two rows y1<y2 have intersection row-masks sharing >= 2 columns.
 * Copied verbatim from phaseb.c (validated ground-truth criterion). */
static int compat(mask_t a, mask_t b) {
    for (int y1 = 0; y1 < N; y1++) {
        uint8_t x1 = ROWS[a*N + y1] & ROWS[b*N + y1];
        if (!x1 || !(x1 & (x1 - 1))) continue;   /* need >=2 cols in row y1 */
        for (int y2 = y1 + 1; y2 < N; y2++) {
            uint8_t x2 = ROWS[a*N + y2] & ROWS[b*N + y2];
            if ((x1 & x2) & ((x1 & x2) - 1)) return 0;
        }
    }
    return 1;
}

static int overlap(mask_t a, mask_t b) {
    int c = 0;
    for (int y = 0; y < N; y++) c += PC[ROWS[a*N + y] & ROWS[b*N + y]];
    return c;
}

/* ---------------- per-line excess budgets (PROVEN, BOUNDS_n5.md Claims B1-B3) ---
 * ex(d) = C(d,2) - (3d-6) >= 0 for every whole d (Claim B1; equals
 * (d-3)(d-4)/2). Summed over the 25 lines of one direction in any GOOD cube:
 * sum ex <= 270 - 3T (Claim B2). Hence each single layer's row excess and
 * col excess are individually <= 270 - 3T (Claim B3), so pool filtering by
 * those bounds is sound, and cumulative pruning as layers are chosen is
 * sound because every ex term is nonnegative. */
static int EXD[NN + 1] = { 6, 3, 1, 0, 0, 1 };   /* d=0..5; pc<=20 so d<=5 always */

static int row_excess(mask_t m) {
    int e = 0;
    for (int y = 0; y < N; y++) e += EXD[PC[ROWS[m*N + y]]];
    return e;
}

static int col_excess(mask_t m) {
    uint8_t c[N];
    memset(c, 0, sizeof c);
    for (int y = 0; y < N; y++) {
        uint8_t r = ROWS[m*N + y];
        while (r) { int x = __builtin_ctz(r); c[x]++; r &= r - 1; }
    }
    int e = 0;
    for (int x = 0; x < N; x++) e += EXD[c[x]];
    return e;
}

/* excess budget state: cap = 270 - 3T, active only for T in {88,89,90} */
static int excess_cap = 0;
static int excess_active = 0;

/* literal box check: independent of the pairwise criterion. A "box" is any
 * two distinct x, two distinct y, two distinct z with ALL 8 corners filled,
 * i.e. for some z-pair both layers carry all four cells of one footprint.
 * Enumerates every (z1<z2, x1<x2, y1<y2) and tests the full 4-cell square in
 * each layer; cross-checked against brute force in selftest. */
static int cube_good_check(const mask_t L[5]) {
    uint8_t cell[N][N][N]; /* [z][y][x] */
    memset(cell, 0, sizeof cell);
    for (int z = 0; z < N; z++)
        for (int y = 0; y < N; y++)
            for (int x = 0; x < N; x++)
                if ((L[z] >> (N*y + x)) & 1) cell[z][y][x] = 1;
    for (int z1 = 0; z1 < N; z1++)
        for (int z2 = z1+1; z2 < N; z2++)
            for (int y1 = 0; y1 < N; y1++)
                for (int y2 = y1+1; y2 < N; y2++)
                    for (int x1 = 0; x1 < N; x1++)
                        for (int x2 = x1+1; x2 < N; x2++) {
                            if (cell[z1][y1][x1] && cell[z1][y1][x2] &&
                                cell[z1][y2][x1] && cell[z1][y2][x2] &&
                                cell[z2][y1][x1] && cell[z2][y1][x2] &&
                                cell[z2][y2][x1] && cell[z2][y2][x2]) return 0;
                        }
    return 1;
}

/* ---------------- the two enum12 class representatives ---------------- */
/* From results/enum12_classes.txt (enum12.c: pc=12 rectangle-free grids,
 * exactly 2 classes under row perms x col perms x transpose). The file prints
 * rows y=4 first and each line as "%05b" (leftmost char = column x=4); the
 * strings below are converted to triangle.c's convention (element [yr] is
 * row y = N-1-yr, character x = column x) and their masks verified equal to
 * the file reps by selftest: rep0=3319358 (0x32a63e), rep1=3320537 (0x32aad9). */
static const char *REP_ROWS[2][N] = {
    { "11000",   /* yr=0 -> y=4 */
      "10100",   /* yr=1 -> y=3 */
      "10010",   /* yr=2 -> y=2 */
      "10001",   /* yr=3 -> y=1 */
      "01111" }, /* yr=4 -> y=0 */
    { "11000",
      "10100",
      "01010",
      "01101",
      "10011" },
};
static const mask_t REP_MASK[2] = { 3319358u, 3320537u };

static mask_t rep_to_mask(const char *rows[N]) {
    mask_t m = 0;
    for (int yr = 0; yr < N; yr++)
        for (int x = 0; x < N; x++)
            if (rows[yr][x] == '1') m |= 1u << (N*(N-1-yr) + x);
    return m;
}

/* ---------------- candidate layer pool for one E ---------------- */

typedef struct {
    mask_t *m;        /* masks, pc in band, excess-filtered (see run_rep) */
    int *pc;          /* popcounts */
    int n;            /* count */
    int cap;
} Pool;

static void pool_add(Pool *p, mask_t m) {
    if (p->n == p->cap) {
        int ncap = p->cap ? p->cap * 2 : 1024;   /* first alloc: cap was 0 */
        p->cap = ncap;
        p->m = realloc(p->m, (size_t)p->cap * sizeof(mask_t));
        p->pc = realloc(p->pc, (size_t)p->cap * sizeof(int));
        if (!p->m || !p->pc) { fprintf(stderr, "realloc fail\n"); exit(1); }
    }
    p->m[p->n] = m;
    p->pc[p->n] = PC[m];
    p->n++;
}

/* enumerate all supersets of E with pc in [lo,hi]: L = E | S where S is a
 * subset of ~E with popcount in [max(0,lo-12), min(hi-12, nb)]. Walks all
 * 2^nb subsets and filters by popcount (nb <= 13, cheap). */
static void pool_supersets(Pool *p, mask_t E, int lo, int hi) {
    mask_t comp = (~E) & ((1u << NN) - 1);
    int bits[NN]; int nb = 0;
    for (int i = 0; i < NN; i++) if ((comp >> i) & 1) bits[nb++] = i;
    if (nb != NN - PC[E]) { fprintf(stderr, "bad comp\n"); exit(1); }
    int slo = lo - 12, shi = hi - 12;
    if (slo < 0) slo = 0;
    if (shi > nb) shi = nb;
    for (uint32_t s = 0; s < (1u << nb); s++) {
        int sp = PC[s];
        if (sp < slo || sp > shi) continue;
        mask_t L = E;
        uint32_t t = s;
        while (t) {
            int b = __builtin_ctz(t);
            L |= 1u << bits[b];
            t &= t - 1;
        }
        pool_add(p, L);
    }
}

/* ---------------- compat precomputation ---------------- */

/* One full n x n compatibility bitset per E (word-per-row layout), built once
 * and used by every stage so we only ever test pairs from these lists. */
static uint64_t *COMPAT = NULL;   /* row i occupies words [i*W, i*W+W) */
static int CN = 0;                /* pool size it was built for */
static int CW = 0;                /* words per row */

static int compat_bit(int i, int j) {
    return (COMPAT[(size_t)i * CW + (j >> 6)] >> (j & 63)) & 1ull;
}
static void set_compat_bit(int i, int j) {
    COMPAT[(size_t)i * CW + (j >> 6)] |= 1ull << (j & 63);
}

static void build_compat(Pool *p) {
    CN = p->n;
    CW = (CN + 63) / 64; if (CW < 1) CW = 1;
    COMPAT = calloc((size_t)CN * CW, sizeof(uint64_t));
    if (!COMPAT) { fprintf(stderr, "alloc fail\n"); exit(1); }
    for (int i = 0; i < CN; i++) {
        set_compat_bit(i, i); /* a layer is compatible with itself */
        for (int j = i + 1; j < CN; j++) {
            if (compat(p->m[i], p->m[j])) {
                set_compat_bit(i, j);
                set_compat_bit(j, i);
            }
        }
        if ((i & 0x3FF) == 0) tick_check("compat build");
    }
}

/* ---------------- search state ---------------- */

static long long find_cap = 0;      /* 0 = no cap */
static int target = 0, lo_band = 1, hi_band = 25;
/* pool-index anchors fixed before stage c/d (test mode); -1 when unused */
static int anchor_idx[3] = { -1, -1, -1 };
static int n_anchor = 0;
/* Budget A (PROVEN, BOUNDS_n5.md): sum over all 10 layer pairs of
 * (12 - overlap) <= 120 - m(T), with m(88)=114, m(89)=117, m(90)=120.
 * All terms are >= 0 (Bound 1: overlap <= 12), so incremental prefix
 * pruning is sound. NOTE: cap 0 is a REAL cap at T=90 (m(90)=120 forces
 * every pair to overlap in exactly 12), so the on/off state needs its own
 * flag: budget_active = 0 disables the prune for targets where Budget A
 * was not proved (T outside {88,89,90}). */
static int budget_cap = 0;
static int budget_active = 0;

/* verify + count one completed cube (literal 8-corner box test) */
static void record_cube(const mask_t L[5]) {
    if (!cube_good_check(L)) {
        fprintf(stderr, "[BUG] literal box test FAILED on a counted completion\n");
        exit(1);
    }
    n_cubes++;
    int tot = 0;
    for (int i = 0; i < 5; i++) tot += PC[L[i]];
    printf("CUBE #%lld total=%d pcs=", n_cubes, tot);
    for (int i = 0; i < 5; i++) printf("%d ", PC[L[i]]);
    printf("masks=");
    for (int i = 0; i < 5; i++) printf("%u ", L[i]);
    printf("\n");
    fflush(stdout);
    if (find_cap && n_cubes >= find_cap) {
        printf("[CAP] reached cap of %lld cubes\n", find_cap);
        exit(0);
    }
}

/* popcount buckets over the pool: ONE contiguous arena holds all pool
 * indices grouped by popcount; members with popcount c live at
 * BUCKET_ARENA[BUCKET_OFF[c] .. BUCKET_OFF[c+1]-1]. Built once per rep;
 * lets stage d jump straight to exact-pc candidates for L5. */
static int *BUCKET_ARENA = NULL;
static int BUCKET_N[NN + 2];    /* count per popcount (filled, then kept) */
static int BUCKET_OFF[NN + 2];  /* prefix offsets into the arena */

static void build_buckets(Pool *p) {
    for (int k = 0; k <= NN + 1; k++) { BUCKET_N[k] = 0; BUCKET_OFF[k] = 0; }
    for (int i = 0; i < p->n; i++) {
        int c = PC[p->m[i]];
        if (c < 0 || c > NN) { fprintf(stderr, "[BUG] bucket idx %d out of range at i=%d mask=%u\n", c, i, p->m[i]); exit(1); }
        BUCKET_N[c]++;
    }
    int tot = 0;
    for (int k = 0; k <= NN; k++) { BUCKET_OFF[k] = tot; tot += BUCKET_N[k]; }
    BUCKET_OFF[NN + 1] = tot;
    free(BUCKET_ARENA); BUCKET_ARENA = NULL;
    if (tot) {
        BUCKET_ARENA = malloc((size_t)tot * sizeof(int));
        if (!BUCKET_ARENA) { fprintf(stderr, "alloc fail\n"); exit(1); }
    }
    int cur[NN + 1];
    for (int k = 0; k <= NN; k++) cur[k] = BUCKET_OFF[k];
    for (int i = 0; i < p->n; i++) {
        int c = PC[p->m[i]];
        if (cur[c] >= BUCKET_OFF[c + 1]) { fprintf(stderr, "[BUG] bucket %d overflow at i=%d\n", c, i); exit(1); }
        BUCKET_ARENA[cur[c]++] = i;
    }
}

/* stage d: the three triangle layers are fixed in anchor_idx (pool indices),
 * with cumulative Budget-A shortfall short0 over their 3 pairs. Place L4 and
 * L5 from the FULL pool, each compatible with ALL placed layers, total ==
 * target. Incremental prunes (all terms nonnegative => sound):
 *   - Budget A: pair shortfall <= budget_cap = 120 - m(T)      (PROVEN)
 *   - row excess and col excess cumulative <= excess_cap = 270-3T (Claims B2/B3, PROVEN)
 *   - reachability: remaining layers can still bring the total to target.
 * L5 candidates come from the exact-popcount bucket. Every completion goes
 * through record_cube's literal 8-corner re-verification. */
static void stage_d(const Pool *pool, int short0) {
    mask_t L[5];
    int pc3 = 0, rex3 = 0, cex3 = 0;
    for (int t = 0; t < 3; t++) {
        L[t] = pool->m[anchor_idx[t]];
        pc3 += PC[L[t]];
        rex3 += row_excess(L[t]);
        cex3 += col_excess(L[t]);
    }

    /* reachability prune: the two remaining layers contribute at most
     * 2*hi_band cells; if that cannot reach target, this triple is dead. */
    if (pc3 + 2 * hi_band < target) return;

    for (int i4 = 0; i4 < pool->n; i4++) {
        tick_check("stage d");
        mask_t L4 = pool->m[i4];
        /* L4 compatible with all three placed layers */
        if (!compat(L[0], L4)) continue;
        if (!compat(L[1], L4)) continue;
        if (!compat(L[2], L4)) continue;
        int p4 = pool->pc[i4];
        /* Bound 3 against each placed layer */
        if (PC[L[0]] + p4 > 37) continue;
        if (PC[L[1]] + p4 > 37) continue;
        if (PC[L[2]] + p4 > 37) continue;
        int need = target - pc3 - p4;   /* required popcount of L5 */
        if (need < lo_band || need > hi_band) continue;
        /* Budget A: pairs (L4, anchors) add their shortfalls. All terms
         * >= 0, so once over cap no completion can come back under. */
        int s4 = short0;
        if (budget_active) {
            s4 += (12 - overlap(L4, L[0])) + (12 - overlap(L4, L[1])) + (12 - overlap(L4, L[2]));
            if (s4 > budget_cap) continue;
        }
        /* cumulative excess budgets over the four placed layers */
        int rex4 = rex3, cex4 = cex3;
        if (excess_active) {
            rex4 += row_excess(L4);
            cex4 += col_excess(L4);
            if (rex4 > excess_cap || cex4 > excess_cap) continue;
        }
        for (int b = BUCKET_OFF[need]; b < BUCKET_OFF[need + 1]; b++) {
            int i5 = BUCKET_ARENA[b];
            mask_t L5 = pool->m[i5];
            if (!compat(L[0], L5)) continue;
            if (!compat(L[1], L5)) continue;
            if (!compat(L[2], L5)) continue;
            if (!compat(L4, L5)) continue;      /* L4 vs L5 */
            if (p4 + need > 37) continue;       /* Bound 3 for the new pair */
            /* Budget A: pairs (L5, all four placed). After this check all
             * 10 pairs of the cube have been accounted for. */
            if (budget_active) {
                int s5 = s4 + (12 - overlap(L5, L[0])) + (12 - overlap(L5, L[1]))
                       + (12 - overlap(L5, L[2])) + (12 - overlap(L5, L4));
                if (s5 > budget_cap) continue;
            }
            /* cumulative excess budgets over all five layers */
            if (excess_active) {
                int rex5 = rex4 + row_excess(L5);
                int cex5 = cex4 + col_excess(L5);
                if (rex5 > excess_cap || cex5 > excess_cap) continue;
            }
            L[3] = L4;
            L[4] = L5;
            record_cube(L);
        }
    }
}

/* ---------------- one representative branch ---------------- */

/* binary search for mask m in pool->m (pool is built in ascending-mask order) */
static int pool_find(const Pool *pool, mask_t m) {
    int lo = 0, hi = pool->n - 1;
    while (lo <= hi) {
        int mid = lo + (hi - lo) / 2;
        if (pool->m[mid] == m) return mid;
        if (pool->m[mid] < m) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

/* ---------------- fast stage c: pool bitmap + per-L1 candidate lists -------
 * (Rob 2026-12-22 08:38)
 *
 * For a fixed L1, every valid L3 satisfies overlap(L3,L1) == 12 exactly,
 * so G := L3 & L1 is one of the C(19,12)=50388 twelve-cell subsets of L1.
 * Enumerate them directly (enum_rf_rec): DFS over L1's rows choosing a
 * submask per row with incremental rectangle-freeness checks. NOTE: an
 * earlier version placed enum12 class reps with pinned row-popcount vectors;
 * that missed every G whose row-pc ordering differed from the two fixed rep
 * vectors (the equiv-test mismatch) and was replaced by this direct DFS.
 * Then L3 = G | S with S any subset of the cells
 * OUTSIDE L1 (so overlap(L3,L1) == 12 automatically); keep L3 only if the
 * pool bitmap contains it and compat(L1, L3) holds. Per-L1 lists are built
 * once and cached; a pair's candidates are the intersection of two sorted
 * lists. This replaces scanning all ~7M pool masks per anchor pair.
 *
 * Completeness argument: any pool L3 with overlap 12 vs L1 yields G =
 * L3&L1, which is pc=12 rectangle-free (compat(L1,L3) is required); the
 * direct DFS enumerates EVERY rectangle-free 12-subset of L1 (no class or
 * ordering assumption), so every valid L3 is generated. Soundness: generated masks
 * always have overlap exactly 12 with L1 and pass the pool bitmap.
 *
 * Budget-A note (sound for T in {88,89,90}): at those targets every anchor
 * pair already overlaps in exactly 12 and Bound-3 forces pc(L3) >= 13,
 * so any triangle member has shortfall >= 1 against BOTH anchors; with the
 * proved caps 6/3/0 a third positive term cannot fit, hence short0 == 0 for
 * every surviving triple (the old code computed it "anyway" and got 0).
 * Stage d is entered with short0 = 0 under both schemes. */

static void build_bitmap(const Pool *pool) {
    if (!g_bm) g_bm = calloc((size_t)1 << NN, 1);   /* 2^25 bytes = 32 MB */
    if (!g_bm) { fprintf(stderr, "alloc fail\n"); exit(1); }
    for (int i = 0; i < pool->n; i++) g_bm[pool->m[i]] = 1;
}

/* Direct DFS: every rectangle-free pc=12 subset G of L1. Row y contributes
 * a submask s of L1's row y (s != 0 allowed only while count < 12); a leaf
 * is reached when count == 12. Rectangle-freeness is checked incrementally:
 * two rows sharing >= 2 common columns form a rectangle, so after choosing
 * row y's submask we AND it against every earlier row's chosen submask.
 * This covers ALL placements (any row-pc ordering, any transposition),
 * unlike the previous class-rep scheme which pinned each row's popcount to
 * one of two fixed vectors -- that was the equiv-test mismatch cause. */
static void enum_rf_rec(const uint8_t lr[N], int ycur, mask_t G, int count,
                        uint8_t chosen[N], long long cap, long long *cnt,
                        mask_t *out) {
    if (count == 12) {
        if (*cnt >= cap) { fprintf(stderr, "[BUG] subset list overflow\n"); exit(1); }
        out[(*cnt)++] = G;
        return;
    }
    if (ycur == N) return;   /* rows exhausted without reaching 12: dead branch */
    int need = 12 - count;
    for (int s = 0; s < (1 << N); s++) {
        int pc = PC[s];
        if (pc > need || (s & ~lr[ycur])) continue;
        /* incremental rectangle check vs earlier chosen rows */
        int bad = 0;
        for (int y2 = 0; y2 < ycur && !bad; y2++) {
            uint8_t x = s & chosen[y2];
            if ((x & (x - 1)) != 0) bad = 1;   /* >= 2 common cols */
        }
        if (bad) continue;
        chosen[ycur] = s;
        enum_rf_rec(lr, ycur + 1, G | ((mask_t)s << (N*ycur)), count + pc,
                    chosen, cap, cnt, out);
    }
}

static long long enum12_subsets(mask_t L1, mask_t *out, long long cap) {
    uint8_t lr[N];
    for (int y = 0; y < N; y++) lr[y] = ROWS[L1*N + y];
    long long cnt = 0;
    uint8_t chosen[N];
    enum_rf_rec(lr, 0, 0, 0, chosen, cap, &cnt, out);
    return cnt;
}

/* comparator for pool-index lists: sorts by MASK VALUE so two anchors'
 * lists can be intersected with a merge walk. Pool masks are unique and
 * the pool is ascending, so mask order == index order; either works. */
static int cmp_pi(const void *a, const void *b) {
    return *(const int *)a - *(const int *)b;
}
/* dedup a sorted index list in place; returns new length */
static int uniq_ints(int *a, int n) {
    if (n < 2) return n;
    int w = 1;
    for (int i = 1; i < n; i++) if (a[i] != a[w-1]) a[w++] = a[i];
    return w;
}

/* per-anchor cached L3 candidate list: pool indices sorted by mask value.
 * CANDS[i] non-NULL once built (lazily, on first use of anchor i). */
typedef struct { int *pi; int n; } CandList;
static CandList *CANDS = NULL;

/* Build the cached L3 list for one anchor (Rob 08:38 step 2):
 *   a) every rectangle-free 12-cell subset G of L1 (enum_rf_rec direct DFS),
 *   b) L3 = G | S for every subset S of the cells OUTSIDE L1 (so
 *      overlap(L3,L1) == 12 automatically),
 *   c) keep L3 iff it is in the pool bitmap and compat(L1, L3).
 * pc(L3) >= lo_band follows from membership (pool only holds band masks);
 * hi_band likewise. Returns list length; *pi_out allocated by caller's
 * realloc bookkeeping below. */
static int build_l3list(const Pool *pool, mask_t L1, int **pi_buf, int *cap_buf) {
    long long sub_cap = 500000;   /* placements <= ~2*C(19,12); generous */
    mask_t *subs = malloc((size_t)sub_cap * sizeof(mask_t));
    if (!subs) { fprintf(stderr, "alloc fail\n"); exit(1); }
    long long nsub = enum12_subsets(L1, subs, sub_cap);

    int ob[NN]; int nb = 0;
    for (int i = 0; i < NN; i++) if ((L1 >> i) & 1u) continue; else ob[nb++] = i;

    int cap = *cap_buf ? *cap_buf : 4096;
    int *out = realloc(*pi_buf, (size_t)cap * sizeof(int));
    if (!out) { fprintf(stderr, "alloc fail\n"); exit(1); }
    *pi_buf = out; *cap_buf = cap;

    int n = 0;
    for (long long t = 0; t < nsub; t++) {
        mask_t G = subs[t];
        /* b) all subsets S of ~L1 with pc(S) in [lo_band-12, hi_band-12] */
        int slo = lo_band - 12; if (slo < 0) slo = 0;
        for (uint32_t s = 0; s < (1u << nb); s++) {
            int spc = PC[s];
            if (spc < slo || spc + 12 > hi_band) continue;
            mask_t L3 = G;
            uint32_t u = s;
            while (u) { int b = __builtin_ctz(u); L3 |= 1u << ob[b]; u &= u - 1; }
            /* c) pool membership + compatibility with L1 */
            if (!g_bm[L3]) continue;
            if (!compat(L1, L3)) continue;
            int pi = pool_find(pool, L3);
            if (pi < 0) { fprintf(stderr, "[BUG] bitmap/pool mismatch\n"); exit(1); }
            if (n == cap) {
                int ncap = cap * 2;
                int *o2 = realloc(out, (size_t)ncap * sizeof(int));
                if (!o2) { fprintf(stderr, "alloc fail\n"); exit(1); }
                out = o2; cap = ncap;
            }
            out[n++] = pi;
        }
    }
    free(subs);
    *pi_buf = out;   /* CRITICAL: growth realloc may have moved the buffer */
    *cap_buf = cap;
    qsort(out, (size_t)n, sizeof(int), cmp_pi);
    n = uniq_ints(out, n);
    return n;
}

/* lazily build anchor i's cached L3 candidate list (fast path, step 2) */
static void ensure_list(const Pool *pool, const Pool *anch, int i) {
    if (CANDS[i].pi) return;
    int cap = 4096;
    CANDS[i].pi = malloc((size_t)cap * sizeof(int));
    if (!CANDS[i].pi) { fprintf(stderr, "alloc fail\n"); exit(1); }
    double tl = now();
    CANDS[i].n = build_l3list(pool, anch->m[i], &CANDS[i].pi, &cap);
    fprintf(stderr, "[l3list] anchor %d mask=%u list_n=%d built in %.2fs t=%.1fs\n",
            i, anch->m[i], CANDS[i].n, now() - tl, now() - T0);
    fflush(stderr);
}

/* legacy full-scan stage c in resumable init/step form: scans every pool
 * mask for overlap 12 vs L1/L2 (verbatim pre-08:38 semantics). Used by the
 * equivalence tests and --oldc runs. old_step resumes at any k; emit buffer
 * grows as needed so long chunk rescans cannot overflow. */
typedef struct {
    const Pool *pool;
    mask_t A1, A2;
    int pi0, pi1;
    int k;
} OldScanCtx;
static void old_scan_init(OldScanCtx *c, const Pool *pool, mask_t A1, mask_t A2,
                          int pi0, int pi1) {
    c->pool = pool; c->A1 = A1; c->A2 = A2; c->pi0 = pi0; c->pi1 = pi1;
    c->k = 0;
}
static void old_scan_step(OldScanCtx *c, int **emit_buf, long long *emit_cap,
                          int *emit_n, long long *n_pre, long long *n_ov) {
    const Pool *pool = c->pool;
    mask_t A1 = c->A1, A2 = c->A2;
    while (c->k < pool->n) {
        tick_check("old stage c");
        int k = c->k++;
        if (k == c->pi0 || k == c->pi1) continue;
        mask_t Lk = pool->m[k];
        int o1 = overlap(Lk, A1);
        if (o1 != 12) continue;
        (*n_pre)++;
        int o2 = overlap(Lk, A2);
        if (o2 != 12) continue;
        int s = pool->pc[k];
        if (PC[A1] + s > 37 || PC[A2] + s > 37) continue;   /* Bound 3 */
        (*n_ov)++;
        if (!compat(A1, Lk) || !compat(A2, Lk)) continue;
        int rex0 = row_excess(A1), cex0 = col_excess(A1);
        int rex1 = row_excess(A2), cex1 = col_excess(A2);
        if (rex0 + rex1 > excess_cap || cex0 + cex1 > excess_cap) continue;
        if (rex0 + rex1 + row_excess(Lk) > excess_cap) continue;
        if (cex0 + cex1 + col_excess(Lk) > excess_cap) continue;
        if (*emit_n >= *emit_cap) {
            int *nb = realloc(*emit_buf, (size_t)(*emit_cap + 8192) * sizeof(int));
            if (!nb) { fprintf(stderr, "[BUG] emit realloc fail\n"); exit(1); }
            *emit_buf = nb; *emit_cap += 8192;
        }
        (*emit_buf)[(*emit_n)++] = k;
    }
}

/* fast stage c for one pair: intersect the two cached per-L1 lists, then
 * apply exactly the old checks (overlap 12 vs L2 is automatic by list
 * construction but re-checked literally here anyway; Bound 3, compat, and
 * cumulative triangle excess). Counters match the old scan's semantics. */
static void fast_scan_pair(const Pool *pool, int pi0, int pi1,
                           CandList *l0, CandList *l1,
                           long long *n_pre, long long *n_ov,
                           int **emit_buf, long long *emit_cap, int *emit_n) {
    mask_t A1 = pool->m[pi0], A2 = pool->m[pi1];
    /* overlap-12-vs-L1 counter: list members all satisfy it by construction;
     * the old scan counted every non-(pi0,pi1) pool mask with ov==12 vs L1,
     * which for anchors is exactly the (deduped) candidate set minus {pi0,pi1}
     * when those appear. pi1 can only appear if it overlaps L1 in 12 cells;
     * exclude both anchors literally to match old behavior. */
    long long cnt_pre = 0;
    int i = 0, j = 0;
    while (i < l0->n && j < l1->n) {
        int a = l0->pi[i], b = l1->pi[j];
        mask_t ma = pool->m[a], mb = pool->m[b];
        if (ma == mb) {
            i++; j++;
            if (a == pi0 || a == pi1 || b == pi0 || b == pi1) continue;
            cnt_pre++;
            mask_t Lk = ma;
            int s = pool->pc[a];
            if (overlap(Lk, A2) != 12) continue;   /* automatic; checked literally */
            if (PC[A1] + s > 37 || PC[A2] + s > 37) continue;
            (*n_ov)++;
            if (!compat(A1, Lk) || !compat(A2, Lk)) continue;
            int rex0 = row_excess(A1), cex0 = col_excess(A1);
            int rex1 = row_excess(A2), cex1 = col_excess(A2);
            if (rex0 + rex1 > excess_cap || cex0 + cex1 > excess_cap) continue;
            if (rex0 + rex1 + row_excess(Lk) > excess_cap) continue;
            if (cex0 + cex1 + col_excess(Lk) > excess_cap) continue;
            if (*emit_n >= *emit_cap) {
                int *nb = realloc(*emit_buf, (size_t)(*emit_cap + 8192) * sizeof(int));
                if (!nb) { fprintf(stderr, "[BUG] emit realloc fail\n"); exit(1); }
                *emit_buf = nb; *emit_cap += 8192;
            }
            (*emit_buf)[(*emit_n)++] = a;
        } else if (ma < mb) i++;
        else j++;
    }
    *n_pre += cnt_pre;
}

/* Scheme per Rob 2026-12-22 07:14 (fixes the common-core bug):
 *   - POOL = every band layer whose ROW excess AND COL excess are each
 *     <= 270 - 3T (PROVEN sound, BOUNDS_n5.md Claim B3). NO containment
 *     requirement beyond anchoring.
 *   - L1, L2: anchor pool = supersets of E with pc in band that ALSO pass
 *     the excess filter; pairs with L1 & L2 == E exactly and compatible.
 *   - L3: ANY pool layer (need NOT contain E) overlapping both anchors in
 *     exactly 12 cells and compatible with both.
 *   - L4, L5: ANY pool layers, each compatible with all placed layers;
 *     pruned incrementally on Budget A (pair shortfall <= 120-m(T)),
 *     cumulative row excess and col excess (each <= 270-3T), plus the
 *     reachability prune. */
static void run_rep(mask_t E, int rep_id) {
    long long n_l3_pre = 0, n_l3_ov = 0, n_l3_ok = 0;
    printf("== REP%d: E = %u (pc=%d, hex=0x%x) ==\n", rep_id, E, PC[E], E);
    fflush(stdout);

    /* full-band pool, excess-filtered */
    Pool pool = {NULL, NULL, 0, 0};
    long long n_raw = 0;
    for (uint32_t m = 0; m < (1u << NN); m++) {
        int c = PC[m];
        if (c < lo_band || c > hi_band) continue;
        n_raw++;
        if (excess_active &&
            (row_excess(m) > excess_cap || col_excess(m) > excess_cap)) continue;
        pool_add(&pool, m);
    }
    printf("pool: raw band masks=%lld  after row/col excess filter (cap=%d): %d\n",
           n_raw, excess_cap, pool.n);
    fflush(stdout);

    /* anchor pool: supersets of E with pc in band that pass the excess filter */
    Pool anch = {NULL, NULL, 0, 0};
    {
        Pool sup = {NULL, NULL, 0, 0};
        pool_supersets(&sup, E, lo_band, hi_band);
        printf("anchor prefilter: supersets of E in band: %d\n", sup.n);
        for (int i = 0; i < sup.n; i++) {
            if (excess_active &&
                (row_excess(sup.m[i]) > excess_cap || col_excess(sup.m[i]) > excess_cap)) continue;
            pool_add(&anch, sup.m[i]);
        }
        printf("anchor pool: supersets of E passing excess filter: %d\n", anch.n);
        free(sup.m); free(sup.pc);
    }
    fflush(stdout);

    /* compat bitsets over the anchor pool only (small; stages b/c anchor side) */
    build_compat(&anch);
    /* popcount buckets for L5 over the FULL pool */
    build_buckets(&pool);

    n_anchor = anch.n;

    /* fast-path support: pool membership bitmap + per-anchor cached lists */
    build_bitmap(&pool);
    CANDS = calloc((size_t)anch.n, sizeof(CandList));
    if (!CANDS) { fprintf(stderr, "alloc fail\n"); exit(1); }

    /* (b) enumerate stage-b qualifying pairs in deterministic order:
     * compat + L1&L2 == E exactly + Bound 3. Same filters/order as the old
     * inline loop; pair index p is stable across processes, so chunk mode
     * and resume work on this enumeration. */
    long long P = 0, pcap = 4096;
    int *p_pi0 = malloc((size_t)pcap * sizeof(int));
    int *p_pi1 = malloc((size_t)pcap * sizeof(int));
    if (!p_pi0 || !p_pi1) { fprintf(stderr, "alloc fail\n"); exit(1); }
    for (int i = 0; i < anch.n; i++) {
        tick_check("stage b");
        for (int j = i + 1; j < anch.n; j++) {
            n_pairs_raw++;
            if (!compat_bit(i, j)) continue;
            if ((anch.m[i] & anch.m[j]) != E) continue;
            n_pairs_compat++;
            int s12 = anch.pc[i] + anch.pc[j];
            if (s12 > 37) continue; /* Bound 3 */
            if (P >= pcap) {
                pcap *= 2;
                p_pi0 = realloc(p_pi0, (size_t)pcap * sizeof(int));
                p_pi1 = realloc(p_pi1, (size_t)pcap * sizeof(int));
                if (!p_pi0 || !p_pi1) { fprintf(stderr, "alloc fail\n"); exit(1); }
            }
            p_pi0[P] = i; p_pi1[P] = j;   /* ANCHOR indices */
            P++;
        }
    }
    printf("stage b: qualifying pairs=%lld (raw=%lld compat+E-exact=%lld)\n",
           P, n_pairs_raw, n_pairs_compat);
    fflush(stdout);

    /* chunk window + checkpoint resume */
    long long lo = 0, hi = P;
    if (chunk_lo >= 0) { lo = chunk_lo; hi = (chunk_hi < P) ? chunk_hi : P; }
    long long done_upto = lo;   /* pairs [lo, done_upto) already finished */
    FILE *ck = NULL;
    if (ckpt_path) {
        ck = fopen(ckpt_path, "r");
        if (ck) {
            long long v = -1;
            if (fscanf(ck, "%lld", &v) == 1 && v >= lo) done_upto = v + 1;
            fclose(ck);
            printf("resume: checkpoint %s -> done_upto=%lld\n", ckpt_path, done_upto);
            fflush(stdout);
        }
    }

    /* (c)+(d) per pair */
    int *emit = malloc((size_t)(1 << 16) * sizeof(int));
    long long emit_cap = 1 << 16;
    if (!emit) { fprintf(stderr, "alloc fail\n"); exit(1); }
    for (long long p = done_upto; p < hi; p++) {
        tick_check("stage c pair");
        int ia0 = p_pi0[p], ia1 = p_pi1[p];   /* anchor indices */
        mask_t A1 = anch.m[ia0], A2 = anch.m[ia1];
        int pi0 = pool_find(&pool, A1), pi1 = pool_find(&pool, A2);
        if (pi0 < 0 || pi1 < 0) { fprintf(stderr, "[BUG] anchor not in pool\n"); exit(1); }
        long long n_pre = 0, n_ov = 0;
        int emit_n = 0;

        if (use_oldc) {
            OldScanCtx oc;
            old_scan_init(&oc, &pool, A1, A2, pi0, pi1);
            old_scan_step(&oc, &emit, &emit_cap, &emit_n, &n_pre, &n_ov);
        } else {
            ensure_list(&pool, &anch, ia0);
            ensure_list(&pool, &anch, ia1);
            fast_scan_pair(&pool, pi0, pi1, &CANDS[ia0], &CANDS[ia1],
                           &n_pre, &n_ov, &emit, &emit_cap, &emit_n);
        }

        n_pairs_processed++;
        n_l3_pre += n_pre; n_l3_ov += n_ov; n_l3_ok += emit_n;

        for (int t = 0; t < emit_n; t++) {
            tick_check("stage d");
            int k = emit[t];
            /* Budget A over the triangle's own 3 pairs: all overlaps are
             * exactly 12 by construction, so short0 = 0 (see note above). */
            n_triples++;
            anchor_idx[0] = pi0; anchor_idx[1] = pi1; anchor_idx[2] = k;
            n_anchor = 3;
            stage_d(&pool, 0);   /* (d) */
        }

        if (ck || ckpt_path) {
            FILE *cf = fopen(ckpt_path ? ckpt_path : "/dev/null", "w");
            if (cf) { fprintf(cf, "%lld\n", p); fclose(cf); }
        }
        if ((p - lo) % 100 == 99 || p + 1 == hi) {
            printf("[chunk] rep%d pair %lld/%lld done triples=%lld cubes=%lld t=%.0fs\n",
                   rep_id, p + 1 - lo, hi - lo, n_triples, n_cubes, now() - T0);
            fflush(stdout);
        }
    }

    printf("REP%d DONE pairs=%lld L3_pre_ov12=%lld L3_ov12_bound3=%lld L3_compat_ok=%lld triples=%lld cubes_so_far=%lld t=%.0fs\n",
           rep_id, hi - lo, n_l3_pre, n_l3_ov, n_l3_ok, n_triples, n_cubes, now() - T0);
    printf("REP%d COVERAGE pairs_processed=%lld window=[%lld,%lld) of P=%lld\n",
           rep_id, n_pairs_processed, lo, hi, P);
    fflush(stdout);

    free(COMPAT); COMPAT = NULL; CN = 0; CW = 0;
    free(BUCKET_ARENA); BUCKET_ARENA = NULL;
    for (int k = 0; k <= NN + 1; k++) { BUCKET_N[k] = 0; BUCKET_OFF[k] = 0; }
    if (CANDS) {
        for (int i = 0; i < anch.n; i++) free(CANDS[i].pi);
        free(CANDS); CANDS = NULL;
    }
    free(p_pi0); free(p_pi1); free(emit);
    free(pool.m); free(pool.pc);
    free(anch.m); free(anch.pc);
}


/* ---------------- test mode: fixed L1/L2 from test_C.txt, stages c+d only, T=88 --- */

/* Masks verified against test_C.txt (read as-is; bit = 5*i + x with i the
 * line index from top; Python cross-check 2026-12-21): layer 1 pc=19,
 * layer 2 pc=18, overlap exactly 12, E = L1&L2 = 0x64aa7c (pc 12). */
#define TEST_L1_MASK ((mask_t)24574846u)
#define TEST_L2_MASK ((mask_t)15576829u)

/* Equivalence test (Rob step 4): sample random stage-b anchor pairs at a
 * given target and verify the fast per-anchor-list path emits EXACTLY the
 * same L3 index lists as the legacy full scan. Deterministic LCG sampling;
 * prints one PASS/FAIL line per pair plus a final summary; exit 1 on any
 * mismatch. Counter semantics note: old n_pre counts every pool mask with
 * overlap==12 vs L1 (including those failing the L2 check); fast n_pre only
 * counts intersection members -- emitted lists must still match exactly. */
static void run_equiv(int target, int per_rep, unsigned seed) {
    hi_band = (148 - target) / 3; if (hi_band > NN) hi_band = NN;
    lo_band = (target >= 89) ? (target - 76) : 1;
    excess_cap = 270 - 3 * target;
    excess_active = 1;

    int total_fail = 0, total_pairs = 0;
    for (int r = 0; r < 2; r++) {
        mask_t E = REP_MASK[r];
        Pool pool = {NULL, NULL, 0, 0};
        for (uint32_t m = 0; m < (1u << NN); m++) {
            int c = PC[m];
            if (c < lo_band || c > hi_band) continue;
            if (row_excess(m) > excess_cap || col_excess(m) > excess_cap) continue;
            pool_add(&pool, m);
        }
        Pool anch = {NULL, NULL, 0, 0};
        {
            Pool sup = {NULL, NULL, 0, 0};
            pool_supersets(&sup, E, lo_band, hi_band);
            for (int i = 0; i < sup.n; i++) {
                if (row_excess(sup.m[i]) > excess_cap || col_excess(sup.m[i]) > excess_cap) continue;
                pool_add(&anch, sup.m[i]);
            }
            free(sup.m); free(sup.pc);
        }
        build_compat(&anch);
        build_bitmap(&pool);

        long long P = 0, pcap = 4096;
        int *p_pi0 = malloc((size_t)pcap * sizeof(int));
        int *p_pi1 = malloc((size_t)pcap * sizeof(int));
        for (int i = 0; i < anch.n; i++) {
            for (int j = i + 1; j < anch.n; j++) {
                if (!compat_bit(i, j)) continue;
                if ((anch.m[i] & anch.m[j]) != E) continue;
                if (anch.pc[i] + anch.pc[j] > 37) continue;
                if (P >= pcap) {
                    pcap *= 2;
                    p_pi0 = realloc(p_pi0, (size_t)pcap * sizeof(int));
                    p_pi1 = realloc(p_pi1, (size_t)pcap * sizeof(int));
                }
                p_pi0[P] = i; p_pi1[P] = j; P++;   /* ANCHOR indices */
            }
        }
        printf("equiv rep%d: stage-b pairs P=%lld\n", r, P);
        fflush(stdout);

        /* deterministic Fisher-Yates partial shuffle of [0,P) */
        unsigned st = seed + (unsigned)r * 7919u;
        for (long long t = 0; t < per_rep && t < P; t++) {
            st = st * 1664525u + 1013904223u;
            long long pick = (long long)(st >> 8) % (P - t);
            long long idx = (long long)t + pick;
            int tmp = p_pi0[t]; p_pi0[t] = p_pi0[idx]; p_pi0[idx] = tmp;
            tmp = p_pi1[t]; p_pi1[t] = p_pi1[idx]; p_pi1[idx] = tmp;
        }

        CANDS = calloc((size_t)anch.n, sizeof(CandList));
        int *emit_o = malloc((size_t)(1 << 16) * sizeof(int));
        int *emit_f = malloc((size_t)(1 << 16) * sizeof(int));
        long long cap_o = 1 << 16, cap_f = 1 << 16;
        for (int t = 0; t < per_rep && t < P; t++) {
            total_pairs++;
            int ia0 = p_pi0[t], ia1 = p_pi1[t];   /* anchor indices */
            mask_t A1 = anch.m[ia0], A2 = anch.m[ia1];
            int pi0 = pool_find(&pool, A1), pi1 = pool_find(&pool, A2);
            if (pi0 < 0 || pi1 < 0) { fprintf(stderr, "[BUG] anchor not in pool\n"); exit(1); }

            long long pre_o = 0, ov_o = 0; int no = 0;
            OldScanCtx oc;
            old_scan_init(&oc, &pool, A1, A2, pi0, pi1);
            old_scan_step(&oc, &emit_o, &cap_o, &no, &pre_o, &ov_o);

            ensure_list(&pool, &anch, ia0);
            ensure_list(&pool, &anch, ia1);
            long long pre_f = 0, ov_f = 0; int nf = 0;
            fast_scan_pair(&pool, pi0, pi1, &CANDS[ia0], &CANDS[ia1],
                           &pre_f, &ov_f, &emit_f, &cap_f, &nf);

            int match = (no == nf);
            for (int q = 0; match && q < no; q++)
                if (pool.m[emit_o[q]] != pool.m[emit_f[q]]) { match = 0; break; }
            if (!match) total_fail++;
            printf("equiv rep%d pair#%d (%u,%u): old_emit=%d fast_emit=%d LIST_%s "
                   "n_pre old=%lld fast=%lld n_ov old=%lld fast=%lld\n",
                   r, t, A1, A2, no, nf, match ? "MATCH" : "MISMATCH",
                   pre_o, pre_f, ov_o, ov_f);
            fflush(stdout);
        }
        for (int i = 0; i < anch.n; i++) free(CANDS[i].pi);
        free(CANDS); CANDS = NULL;
        free(emit_o); free(emit_f); free(p_pi0); free(p_pi1);
        free(COMPAT); COMPAT = NULL; CN = 0; CW = 0;
        free(pool.m); free(pool.pc);
        free(anch.m); free(anch.pc);
    }
    printf("equiv SUMMARY: %d/%d pairs LIST_MATCH t=%.1fs\n",
           total_pairs - total_fail, total_pairs, now() - T0);
    if (total_fail) { printf("EQUIV FAIL\n"); exit(1); }
    printf("EQUIV OK\n");
}

static void usage(void) {
    fprintf(stderr,
        "usage:\n"
        "  ./triangle gen TARGET [--tmax SEC] [--cap K] [--rep N]\n"
        "  ./triangle check L0 L1 L2 L3 L4\n"
        "  ./triangle selftest\n"
        "  ./triangle test       # stages c+d only, fixed test_C.txt L1/L2, T=88\n");
    exit(1);
}

/* Test mode: pin L1/L2 to the two layers of test_C.txt (overlap verified
 * exactly 12) and run ONLY stages c and d at T=88. Unlike the production
 * path, the candidate pool here is the FULL band [lo_band, hi_band], NOT
 * supersets of E: wf.cube's third layer overlaps L1/L2 in exactly 12 but
 * does NOT contain E, so a superset-of-E pool structurally cannot find it.
 * Pool size at T=88 is ~33.5M masks; compatibility with the two fixed
 * anchors is checked directly (no n x n bitset). Budget A (PROVEN) prunes
 * L4/L5 placements exactly as in production stage_d. */
static void run_test_mode(void) {
    printf("=== TEST MODE: T=88, fixed L1/L2 from test_C.txt (stages c+d only) ===\n");
    fflush(stdout);

    mask_t L1 = TEST_L1_MASK, L2 = TEST_L2_MASK;
    int pc1 = PC[L1], pc2 = PC[L2];
    printf("L1=%u (pc=%d), L2=%u (pc=%d)\n", L1, pc1, L2, pc2);

    mask_t E = L1 & L2;
    int ov = overlap(L1, L2);
    printf("overlap(L1,L2)=%d -> %s ; E=0x%x (pc=%d)\n",
           ov, ov == 12 ? "PASS" : "FAIL", E, PC[E]);
    if (ov != 12) { fprintf(stderr, "ERROR: overlap not exactly 12; aborting\n"); exit(1); }

    /* T=88 band: lo stays 1 (Bound 6b note), hi = floor((148-88)/3) = 20 */
    target = 88;
    hi_band = (148 - target) / 3; if (hi_band > NN) hi_band = NN;
    lo_band = 1;
    budget_cap = 120 - 114;   /* m(88)=114 -> cap 6 (Budget A, PROVEN) */
    budget_active = 1;
    excess_cap = 270 - 3 * target;   /* = 6 (Claims B2/B3, PROVEN) */
    excess_active = 1;

    printf("Band=[%d,%d], Budget A cap=120-m(88)=%d, excess cap=270-3T=%d\n",
           lo_band, hi_band, budget_cap, excess_cap);
    fflush(stdout);

    /* Pool per the FIXED scheme: every band layer whose row AND col excess
     * are each <= 270 - 3T. Enumerated in increasing-mask order so the L3
     * candidate list is deterministic and pool_find's binary search works. */
    Pool pool = {NULL, NULL, 0, 0};
    long long n_raw = 0;
    for (uint32_t m = 0; m < (1u << NN); m++) {
        int c = PC[m];
        if (c < lo_band || c > hi_band) continue;
        n_raw++;
        if (excess_active &&
            (row_excess(m) > excess_cap || col_excess(m) > excess_cap)) continue;
        pool_add(&pool, m);
    }
    printf("Pool: raw band masks=%lld  after row/col excess filter: %d\n", n_raw, pool.n);
    fflush(stdout);

    /* popcount buckets over the full pool so stage d's L5 search jumps
     * straight to the exact required popcount instead of rescanning. */
    build_buckets(&pool);

    /* anchors must be in the filtered pool. Test_C layers have row/col excess
     * 0 (verified), so they pass any cap >= 0; still check via pool_find. */
    int idx_L1 = pool_find(&pool, L1);
    int idx_L2 = pool_find(&pool, L2);
    printf("L1 at pool index %d, L2 at pool index %d\n", idx_L1, idx_L2);
    if (idx_L1 < 0 || idx_L2 < 0) { fprintf(stderr, "ERROR: anchor missing from filtered pool\n"); exit(1); }

    /* stage c per the FIXED scheme: L3 = ANY pool layer with overlap EXACTLY
     * 12 vs both anchors and compatible with both. NOT required to contain E.
     * Cumulative triangle excess budgets pruned here (all terms >= 0). */
    int *l3 = malloc((size_t)pool.n * sizeof(int));
    if (!l3) { fprintf(stderr, "alloc fail\n"); exit(1); }
    long long n_l3_pre = 0, n_l3_ov = 0, n_l3 = 0;
    int rex0 = row_excess(L1), cex0 = col_excess(L1);
    int rex1 = row_excess(L2), cex1 = col_excess(L2);
    if (rex0 + rex1 > excess_cap || cex0 + cex1 > excess_cap) {
        fprintf(stderr, "ERROR: anchor pair already over excess cap\n"); exit(1);
    }
    for (int k = 0; k < pool.n; k++) {
        tick_check("test stage c");
        if (k == idx_L1 || k == idx_L2) continue;
        mask_t Lk = pool.m[k];
        if (overlap(Lk, L1) != 12) continue;
        n_l3_pre++;
        if (overlap(Lk, L2) != 12) continue;
        int s = PC[Lk];
        if (pc1 + s > 37 || pc2 + s > 37) continue;   /* Bound 3 */
        n_l3_ov++;
        if (!compat(Lk, L1) || !compat(Lk, L2)) continue;
        if (rex0 + rex1 + row_excess(Lk) > excess_cap) continue;
        if (cex0 + cex1 + col_excess(Lk) > excess_cap) continue;
        l3[n_l3++] = k;
    }
    printf("stage c: L3 overlap-12-with-L1 (pre second check): %lld\n", n_l3_pre);
    printf("stage c: L3 overlap-12-with-both + Bound 3:        %lld\n", n_l3_ov);
    printf("stage c: L3 candidates after compat + excess prunes: %lld\n", n_l3);
    fflush(stdout);

    /* stage d: delegate to the SAME production stage_d via anchor_idx, so
     * this control exercises the exact fixed search path. */
    long long n_triples = 0;
    for (int t = 0; t < n_l3; t++) {
        tick_check("test stage d");
        int k = l3[t];
        /* triangle pairs all overlap exactly 12 by construction -> short0=0 */
        int tot3 = pc1 + pc2 + pool.pc[k];
        if (tot3 + 2 * hi_band < target) continue;   /* reachability prune */
        n_triples++;
        anchor_idx[0] = idx_L1; anchor_idx[1] = idx_L2; anchor_idx[2] = k;
        stage_d(&pool, 0);
    }

    printf("\nTEST RESULTS:\n");
    printf("  L3 overlap-12-with-L1 (pre second check):          %lld\n", n_l3_pre);
    printf("  L3 overlap-12-with-both + Bound 3:                 %lld\n", n_l3_ov);
    printf("  L3 after compat + excess prunes:                   %lld\n", n_l3);
    printf("  Triples tried (stage d entered):                  %lld\n", n_triples);
    printf("  Cubes found:                                      %lld\n", n_cubes);

    if (n_cubes == 0)
        fprintf(stderr, "WARNING: no cubes found in test mode; expected at least one.\n");

    free(l3);
    free(pool.m); free(pool.pc);
}

int main(int argc, char **argv) {
    T0 = now();
    if (argc < 2) usage();

    /* build popcount + row tables */
    for (uint32_t m = 0; m < (1u << NN); m++) {
        PC[m] = __builtin_popcount(m);
        for (int y = 0; y < N; y++) ROWS[(size_t)m*N + y] = (m >> (N*y)) & 31;
    }

    if (!strcmp(argv[1], "selftest")) {
        /* 1) hardcoded reps: match enum12 values, pc=12, rectangle-free */
        for (int r = 0; r < 2; r++) {
            mask_t m = rep_to_mask(REP_ROWS[r]);
            if (m != REP_MASK[r]) {
                fprintf(stderr, "SELFTEST FAIL: rep%d mask %u != expected %u\n", r, m, REP_MASK[r]);
                return 1;
            }
            int pc = PC[m];
            int rf = 1;
            for (int y1 = 0; y1 < N && rf; y1++)
                for (int y2 = y1+1; y2 < N && rf; y2++) {
                    uint8_t x = ROWS[m*N+y1] & ROWS[m*N+y2];
                    if ((x & (x-1)) != 0) rf = 0;
                }
            printf("rep%d mask=%u pc=%d rectfree=%d\n", r, m, pc, rf);
            if (pc != 12 || !rf) { fprintf(stderr, "SELFTEST FAIL\n"); return 1; }
        }

        /* test-mode anchors: must match test_C.txt values and overlap exactly 12 */
        if (PC[TEST_L1_MASK] != 19 || PC[TEST_L2_MASK] != 18) {
            fprintf(stderr, "SELFTEST FAIL: test anchor pcs wrong\n"); return 1;
        }
        if (overlap(TEST_L1_MASK, TEST_L2_MASK) != 12) {
            fprintf(stderr, "SELFTEST FAIL: test anchors overlap != 12\n"); return 1;
        }
        printf("test anchors OK: L1=%u pc=19, L2=%u pc=18, overlap=12\n",
               TEST_L1_MASK, TEST_L2_MASK);

        /* 2) compat()/overlap() vs naive brute force on random masks */
        srand(12345);
        for (int t = 0; t < 200000; t++) {
            mask_t a = 0, b = 0;
            int na = rand() % 26, nb = rand() % 26;
            for (int i = 0; i < na; i++) a |= 1u << (rand() % NN);
            for (int i = 0; i < nb; i++) b |= 1u << (rand() % NN);
            int fast = compat(a, b);
            uint8_t ir[N];
            for (int y = 0; y < N; y++) ir[y] = ROWS[a*N+y] & ROWS[b*N+y];
            int slow = 1;
            for (int y1 = 0; y1 < N && slow; y1++)
                for (int y2 = y1+1; y2 < N && slow; y2++) {
                    uint8_t x = ir[y1] & ir[y2];
                    if ((x & (x-1)) != 0) slow = 0;
                }
            if (fast != slow) { fprintf(stderr, "SELFTEST compat mismatch\n"); return 1; }
            int ov = 0;
            for (int y = 0; y < N; y++) ov += PC[ROWS[a*N+y] & ROWS[b*N+y]];
            if (ov != PC[a & b]) { fprintf(stderr, "SELFTEST overlap mismatch\n"); return 1; }
        }

        /* 3) cube_good_check vs independent full 8-corner enumeration */
        for (int t = 0; t < 50000; t++) {
            mask_t L[5];
            for (int z = 0; z < 5; z++) {
                int np = 12 + rand() % 8;   /* pc in [12,19] like real cubes */
                uint32_t m = 0;
                while (PC[m] < np) m |= 1u << (rand() % NN);
                L[z] = m;
            }
            int fast = cube_good_check(L);
            /* slow: every combination of 2 x, 2 y, 2 z, all 8 corners */
            int slow = 1;
            for (int x1 = 0; x1 < N && slow; x1++)
                for (int x2 = x1+1; x2 < N && slow; x2++)
                    for (int y1 = 0; y1 < N && slow; y1++)
                        for (int y2 = y1+1; y2 < N && slow; y2++)
                            for (int z1 = 0; z1 < N && slow; z1++)
                                for (int z2 = z1+1; z2 < N && slow; z2++) {
                                    int all = 1;
                                    for (int x = 0; x < 2 && all; x++)
                                        for (int y = 0; y < 2 && all; y++)
                                            for (int z = 0; z < 2 && all; z++) {
                                                int xx = x ? x2 : x1, yy = y ? y2 : y1, zz = z ? z2 : z1;
                                                if (!((L[zz] >> (N*yy + xx)) & 1)) all = 0;
                                            }
                                    if (all) slow = 0;
                                }
            if (fast != slow) {
                fprintf(stderr, "SELFTEST cube_good_check mismatch fast=%d slow=%d\n", fast, slow);
                return 1;
            }
        }

        /* 4) Budget A sanity: wf.cube at T=88 has pair-shortfall sum 5 <= cap 6.
         *    Recompute it here so a regression in overlap() would be caught. */
        {
            mask_t wf[5] = { 24574846u, 15576829u, 14639019u, 28964295u, 6251895u };
            int tot = 0;
            for (int i = 0; i < 5; i++) tot += PC[wf[i]];
            if (tot != 88) { fprintf(stderr, "SELFTEST FAIL: wf total %d != 88\n", tot); return 1; }
            int short_sum = 0;
            for (int i = 0; i < 5; i++)
                for (int j = i+1; j < 5; j++)
                    short_sum += 12 - PC[wf[i] & wf[j]];
            printf("wf.cube shortfall sum=%d (cap at T=88 is %d)\n", short_sum, 120 - 114);
            if (short_sum > 120 - 114) { fprintf(stderr, "SELFTEST FAIL: wf violates Budget A\n"); return 1; }
            if (!cube_good_check(wf)) { fprintf(stderr, "SELFTEST FAIL: wf not GOOD\n"); return 1; }
        }

        printf("selftest OK (reps verified vs enum12_classes.txt values, "
               "200k compat/overlap checks agree, 50k cube_good_check crosschecks agree, "
               "test anchors + Budget A wf sanity pass)\n");
        return 0;
    }

    if (!strcmp(argv[1], "test")) {
        run_test_mode();
        return n_cubes > 0 ? 0 : 3;
    }

    if (!strcmp(argv[1], "check")) {
        if (argc != 7) usage();
        mask_t L[5];
        int tot = 0;
        for (int i = 0; i < 5; i++) {
            L[i] = (mask_t)strtoul(argv[2+i], NULL, 10);
            tot += PC[L[i]];
        }
        printf("total=%d GOOD=%d\n", tot, cube_good_check(L));
        return 0;
    }

    if (!strcmp(argv[1], "equiv")) {
        int target = (argc > 2) ? atoi(argv[2]) : 89;
        int per_rep = (argc > 3) ? atoi(argv[3]) : 10;
        unsigned seed = (argc > 4) ? (unsigned)strtoul(argv[4], NULL, 10) : 20261222u;
        if (target < 5 || target > 125 || per_rep < 1) { fprintf(stderr, "bad equiv args\n"); return 1; }
        run_equiv(target, per_rep, seed);
        return 0;
    }

    if (!strcmp(argv[1], "gen")) {
        if (argc < 3) usage();
        int only_rep = -1;   /* -1 = both reps; 0/1 = single rep, one per core */
        target = atoi(argv[2]);
        for (int ai = 3; ai < argc; ai++) {
            if (!strcmp(argv[ai], "--tmax") && ai + 1 < argc)
                tmax_sec = atof(argv[++ai]);
            else if (!strcmp(argv[ai], "--cap") && ai + 1 < argc)
                find_cap = atoll(argv[++ai]);
            else if (!strcmp(argv[ai], "--oldc")) {
                use_oldc = 1;
            } else if (!strcmp(argv[ai], "--chunk") && ai + 1 < argc) {
                const char *s = argv[++ai];
                char *colon = strchr(s, ':');
                if (!colon) { fprintf(stderr, "bad --chunk (want A:B)\n"); return 1; }
                chunk_lo = strtoll(s, NULL, 10);
                chunk_hi = strtoll(colon + 1, NULL, 10);
                if (chunk_lo < 0 || chunk_hi <= chunk_lo) { fprintf(stderr, "bad --chunk\n"); return 1; }
            } else if (!strcmp(argv[ai], "--ckpt") && ai + 1 < argc)
                ckpt_path = argv[++ai];
            else if (!strcmp(argv[ai], "--rep") && ai + 1 < argc) {
                only_rep = atoi(argv[++ai]);
                if (only_rep < 0 || only_rep > 1) { fprintf(stderr, "bad --rep\n"); return 1; }
            }
            else { fprintf(stderr, "unknown arg %s\n", argv[ai]); usage(); }
        }
        if (target < 5 || target > 125) { fprintf(stderr, "bad target\n"); return 1; }

        /* proved bands from T (BOUNDS_n5.md Bound 6/6b) */
        hi_band = (148 - target) / 3; if (hi_band > NN) hi_band = NN;
        lo_band = (target >= 89) ? (target - 76) : 1;
        if (lo_band < 1) lo_band = 1;

        /* Budget A cap: PROVEN only for T in {88,89,90} (BOUNDS_n5.md). */
        switch (target) {
            case 88: budget_cap = 120 - 114; budget_active = 1; break;
            case 89: budget_cap = 120 - 117; budget_active = 1; break;
            case 90: budget_cap = 120 - 120; budget_active = 1; break; /* real cap 0 */
            default: budget_cap = 0; budget_active = 0; break;  /* not proved -> no prune */
        }

        /* Exact per-line excess budgets (BOUNDS_n5.md Claims B2/B3):
         * sum ex over one direction's 25 lines <= 270 - 3T. */
        if (target >= 88 && target <= 90) {
            excess_cap = 270 - 3 * target;   /* T=88 -> 6, 89 -> 3, 90 -> 0 */
            excess_active = 1;
        } else {
            excess_cap = 0; excess_active = 0;
        }

        printf("triangle gen: target=%d band=[%d,%d] tmax=%.0fs cap=%lld budgetA_cap=%d active=%d rep=%d\n",
               target, lo_band, hi_band, tmax_sec, find_cap, budget_cap, budget_active, only_rep);
        fflush(stdout);

        for (int r = 0; r < 2; r++) {
            if (only_rep >= 0 && r != only_rep) continue;
            mask_t E = REP_MASK[r];
            if (PC[E] != 12) { fprintf(stderr, "rep pc wrong\n"); return 1; }
            n_pairs_raw = n_pairs_compat = n_triples = 0; /* cubes accumulate */
            run_rep(E, r);
        }
        printf("ALLDONE target=%d total_cubes=%lld t=%.0fs\n",
               target, n_cubes, now() - T0);
        return 0;
    }

    usage();
    return 0;
}
