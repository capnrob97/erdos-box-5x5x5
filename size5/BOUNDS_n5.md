# Upper-bound notes for n = 5 (written BEFORE any search uses them)

Notation: a cube is given by five z-layers, each an n x n grid of cells.
Identify a layer with its bitmask M (bit N*y + x set iff cell (x,y) filled),
pc(M) = popcount. For layers A, B let inter(A,B)[y] = rows(A,y) & rows(B,y).

## Given facts (allowed by the problem statement)

- FACT A: two layers together are bad exactly when the cells filled in BOTH
  contain all 4 corners of a rectangle. I.e. cube is GOOD iff for every pair
  of z-layers, compat(A,B) holds, where compat means: no two rows y1<y2 share
  two columns x1,x2 with (x1,y1),(x2,y1),(y... precisely: inter(A,B)[y1] &
  inter(A,B)[y2] has at most 1 bit set, for every pair of rows.
- FACT B: a 5 x 5 grid with no rectangle of 4 filled corners has at most 12
  filled cells (Zarankiewicz z(5,5;2,2) = 12).

## Bound 1 — pairwise intersection cap

CLAIM: In any GOOD cube, for every pair of layers A,B: pc(A & B) <= 12.

PROOF: The set A & B is a 5x5 grid. If it contained all 4 corners of some
rectangle, then by FACT A the two layers would be bad together, contradicting
GOODness. So A & B contains no rectangle of 4 filled corners; by FACT B applied
to that grid, pc(A & B) <= 12. QED

## Bound 2 — the compatibility-cap function M(L), and its popcount version f(c)

For a fixed layer mask L define
    M(L) = max { pc(B) : compat(L,B) },   (max over all 2^25 masks B)
and for a popcount c define
    f(c) = max { pc(B) : exists A with pc(A)=c and compat(A,B) }
         = max { M(A) : pc(A) = c }.

Both are computed by EXHAUSTIVE enumeration over all mask pairs (2^25 masks,
upper triangle ~ 5.6e14 pair checks (earlier notes misstated 5.6e11),
parallelized; the per-pair test is the
same literal criterion brute4_layer.c uses and crosschecks). No assumption of
any value goes in: M(L) and f(c) are measured outputs of that enumeration.

CLAIM (monotonicity): f is non-decreasing in c.
PROOF: Let c' < c and B be compatible with some A', pc(A')=c'. Choose a
superset A of A' with pc(A)=c (possible since c<=25). Since A' subset of A,
inter(A',B) is rowwise a subset of inter(A,B); any rectangle in inter(A',B)
would also be a rectangle in inter(A,B), so compat(A,B) holds. Hence B is
witnessed for popcount c too: f(c') <= f(c). QED

CLAIM (pair bound): If A and B are compatible layers then
    pc(B) <= M(A)  and  pc(A) <= f(pc(A)),
by definition of M and f. Consequently, in any GOOD cube with layers
L_1..L_5: if L_j is compatible with every other layer, then
    pc(L_j) <= min over i != j of f(pc(L_i)).

PRUNING RULE (sound): at a partial assignment with k layers chosen, sums S and
r = 5-k remaining layers, prune if
    S + r * f(c_min(chosen)) <= best_found_so_far.
This only discards branches that cannot beat the incumbent; it never changes
the set of feasible cubes (compatibility is still checked literally per pair).

## Bound 3 — pair-total cap (option-3 style) and why overlap ALONE is not enough

First, a negative observation (so we do not chase it): a LOWER bound on
overlap does NOT exist from GOODness. Two disjoint layers are always
compatible (their intersection has no cells at all), so two dense
disjoint layers can coexist. "Limited overlap" therefore cannot by itself
force large totals; the useful direction is the contrapositive used in
Bound 1: LARGE intersection (> 12) is FORBIDDEN.

CLAIM (pair-total cap): In any GOOD cube, for every pair of z-layers A,B:
    pc(A) + pc(B) <= 37.
PROOF: Let o = pc(A & B). By inclusion-exclusion,
    pc(A) + pc(B) = |A cup B| + |A cap B| <= 25 + o.
By Bound 1, o <= 12 (A & B contains no rectangle of 4 filled corners, so
FACT B applies to it). Hence pc(A)+pc(B) <= 25+12 = 37. QED

## Bound 4 — HAND-PROVED UPPER LIMIT for n = 5: T <= 92

CLAIM: Every GOOD 5x5x5 cube has at most 92 filled cells.
PROOF: Let the five z-layers have sizes s_1..s_5 and total T = sum s_i.
Sum the pair-total cap of Bound 3 over all C(5,2) = 10 pairs:
    sum_{i<j} (s_i + s_j) <= 10 * 37 = 370.
Each index i appears in exactly 4 pairs (with each of the other four layers),
so the left side equals 4T. Hence 4T <= 370, T <= 92.5, and since T is an
integer, T <= 92. QED

This uses ONLY the two given facts (FACT A + FACT B). Current state:
lower bound from found cubes = 82 (heuristic); unconditional construction of
88 (step-5 cube, verified GOOD by check_cube.py); hand-proved upper limit =
90 by Bound 5 below.

## Bound 5 — vertical-line counting: T <= 90 (sharpens Bound 4)

Notation: for each column position (x,y) in the base grid, let d(x,y) be the
number of filled cells on that VERTICAL line (the 5 cells with that x,y as z
varies). Then sum over all 25 positions:
    SUM_{(x,y)} d(x,y) = T.

CLAIM 1 (line-pair identity):
    SUM_{(x,y)} C(d(x,y), 2) = SUM_{i<j} pc(A_i & A_j).
PROOF: A term C(d,2) counts unordered pairs {z1,z2} of levels at which the
vertical line at (x,y) is filled in BOTH. Each such triple ((x,y),{z1,z2})
is exactly one cell counted in pc(A_{z1} & A_{z2}): the cell (x,y,z1) lies in
both layers z1 and z2, and each cell of an intersection lies in exactly one
such pair. Both sides count the same set of triples. QED

CLAIM 2 (upper bound on the right side): SUM_{i<j} pc(A_i & A_j) <= 10*12 = 120.
PROOF: There are C(5,2)=10 layer pairs; Bound 1 gives pc(A_i&A_j)<=12 each.
QED

CLAIM 3 (lower bound on the left side given T):
    SUM_{(x,y)} C(d(x,y),2) >= T(T-25)/50,
with equality iff all d equal. Hence for integer d with sum T the minimum is
attained by the most-even distribution: write T = 25q + r, 0<=r<25; then
    min = r*C(q+1,2) + (25-r)*C(q,2).
PROOF: C(d,2)=d(d-1)/2 is convex in d, so by the convexity/Cauchy-Schwarz
counting lemma, SUM C(d_l,2) >= 25 * C(T/25, 2) = T(T-25)/50; among integers
the minimum of a separable convex sum with fixed total is the balanced split
(some q's and some q+1's). QED

CLAIM (new limit): In any GOOD 5x5x5 cube,
    T(T-25)/50 <= 120, i.e. T^2 - 25T - 6000 <= 0, so
    T <= (25 + sqrt(24625))/2 = 90.96..., hence T <= 90.
PROOF: Combine Claims 1-3: the left side is >= T(T-25)/50 and the right side
is <= 120, so T(T-25)/50 <= 120. Solving the quadratic gives T < 90.97;
T integer implies T <= 90. QED

CHECK (integer table of min overlap-sum vs cap 120):
    T=88 -> 114, T=89 -> 117, T=90 -> 120, T=91 -> 123 > 120 EXCLUDED.
So Bound 5 excludes T >= 91 and improves on Bound 4 (which allowed up to 92).

### Near-limit structure forced by Bound 5 (used in the revised plan)

- T = 90: min overlap-sum is exactly 120 = the cap, so EVERY inequality must
  be equality. Two consequences:
    (a) the line-count distribution must be EXACTLY the balanced split, else
        the convex sum exceeds 120: any deviation (some line with d>=5 or
        some line with d<=2) strictly increases SUM C(d,2) above its minimum.
        For T=90 the balanced split is fifteen lines with d=4 and ten lines
        with d=3 (sum = 15*6 + 10*3 = 120). So a T=90 cube, if it existed,
        would have exactly that line profile AND every pair overlap = 12.
    (b) every layer pair has overlap EXACTLY 12 (Bound 1 equality on all 10).
- T = 89: min overlap-sum 117, slack 3 against the cap. Distribution must be
  fourteen lines d=4 and eleven lines d=3; at most 3 units of total overlap
  deficit across the 10 pairs (each pair within 3 of 12 in aggregate).
- T = 88: min overlap-sum 114, slack 6.
These deficits are what Phase B prunes on: a partial cube whose current and
projected line counts force overlap-sum > remaining budget is dead.

### Budget A — pair-shortfall pruning from Bound 5 identity (PROVEN)

CLAIM: For any GOOD 5x5x5 cube of total T ∈ {88,89,90}, define m(T) as the
minimum overlap-sum given by Claim 3's balanced split:
    m(88)=114, m(89)=117, m(90)=120.
Then the sum of all 10 pair shortfalls (12−overlap for each layer pair) satisfies
    SUM_{i<j} [12 − pc(A_i∩A_j)] ≤ 120 − m(T).
PROOF: By Claim 2, SUM_{i<j} pc(A_i&A_j) ≤ 120. By Claim 3,
SUM_{i<j} pc(A_i&A_j) ≥ T(T−25)/50 = m(T). Hence
    SUM_{i<j} [12 − pc(A_i∩A_j)] = 120 − SUM_{i<j} pc(A_i&A_j)
                                ≤ 120 − m(T).
All terms (12−overlap) are nonnegative since overlap≤12 by Bound 1, so
prefix pruning is sound: if a partial cube has already accumulated shortfall >
cap before choosing all layers, it cannot be completed to a GOOD cube.
QED

Use in search: track cumulative shortfall incrementally as each new layer pair
is added; prune when exceeding cap = 120 − m(T). This is budget (a) from [m:253].

### Budgets B and C — exact per-line excess form (PROVEN, [m:253] + Rob 07:14)

The earlier claim “sum of all within-layer row-pairs C(u_y,2) over the whole cube
is at most 120” was DISPROVEN as stated (wf.cube transpose gives rows=114,
cols=115 — no equality with the overlap-sum; and no global ≤120 cap on that sum
was ever proved). It is REPLACED by the following exact per-line formulation,
which IS proved. Per Rob's instruction of 2026-12-22 07:14 this supersedes the
old unproven rows/cols ≤ 120 caps; those old caps are NOT used anywhere.

Definition (line excess). For a line with d filled cells,
    ex(d) = C(d, 2) − (3d − 6).
Table for d = 0..5:   ex(0)=6, ex(1)=3, ex(2)=1, ex(3)=0, ex(4)=0, ex(5)=1.

CLAIM B1 (pointwise nonnegativity): For every whole number d ≥ 0,
    C(d,2) ≥ 3d − 6,   i.e. ex(d) ≥ 0.
PROOF: Algebraically,
    ex(d) = [d(d−1) − 6d + 12]/2 = (d² − 7d + 12)/2 = (d−3)(d−4)/2.
For integer d the product (d−3)(d−4) is negative only when 3 < d < 4, which
contains no integers; hence ex(d) ≥ 0 for all whole d, with equality exactly at
d ∈ {3, 4}. (Small cases checked directly: d=0: 0 ≥ −6; d=1: 0 ≥ −3;
d=2: 1 ≥ 0.) QED

CLAIM B2 (global excess bound): In any GOOD cube of total T,
    Σ over the 25 lines in one direction of ex(d) ≤ 270 − 3T.
PROOF: Take the 25 vertical lines (fixed (x,y), z varying); each line has
d(x,y) filled cells and Σ_{(x,y)} d(x,y) = T. Then
    Σ ex(d) = Σ C(d,2) − Σ (3d − 6)
            = Σ C(d,2) − 3T + 150.
By Bound 5 Claim 1 the identity gives Σ C(d,2) = Σ_{i<j} pc(A_i ∩ A_j), and by
Bound 5 Claim 2 / Bound 1 that sum is ≤ 10·12 = 120. Hence
    Σ ex(d) ≤ 120 − (3T − 150) = 270 − 3T.
QED
The same argument applies verbatim to the 25 lines in the other direction
(columns), since Bound 5 Claim 1's identity is symmetric — it counts, for each
pair of layers and each cell filled in both, one term; a cell lies in exactly
one vertical line regardless of which direction its row/column is read along.

CLAIM B3 (per-layer pool filter): For any GOOD cube of total T with layers
L_1..L_5, for every layer L_i:
    (row excess of L_i)  = Σ_{y} ex(u_y) ≤ 270 − 3T,
    (col excess of L_i)  = Σ_{x} ex(v_x) ≤ 270 − 3T,
where u_y / v_x are the row / column fill counts of layer L_i.
PROOF: By Claim B1 every term ex(u_y), ex(v_x) is nonnegative, so each single
layer's excess is at most the total over all lines in that direction. The
totals are bounded by 270 − 3T by Claims B1 + B2 (one per direction).
Hence a layer violating either bound cannot belong to any GOOD cube of that
total: filtering the candidate pool by “row excess ≤ 270−3T AND col excess
≤ 270−3T” is sound. QED

Specialized caps: T=88 → cap 6; T=89 → cap 3; T=90 → cap 0.
Note the coincidence at T=90: both the pair-shortfall budget (a) and the
excess budgets (b)/(c) have cap 0 there, forcing every pair overlap = 12 AND
every line profile to be exactly balanced (all d ∈ {3,4}, i.e. every row/col
of every layer has 3 or 4 cells).
Sanity check: wf.cube (T=88 witness) has per-layer row excesses
[0,0,0,0,1] and col excesses [0,0,0,0,0] — passes caps at all three totals,
even cap 0 for its first four layers.
Use in search: prune incrementally as layers are chosen; a partial cube whose
cumulative row (resp. col) excess exceeds 270−3T is dead. Together with
budget (a) (pair shortfall ≤ 120 − m(T)) these are the three hard budgets.

## Bound 6 — layer-popcount band for near-limit cubes (corollary of Bounds 3+5)

CLAIM: If a GOOD 5x5x5 cube has total T >= 89, then every z-layer L satisfies
    13 <= pc(L) <= 19   (and for T = 90 the sharper lower bound is 14).
PROOF: Upper side. Fix layer i and sum the pair-total cap of Bound 3,
pc(L_i)+pc(L_j) <= 37, over its four partners j:
    4*pc(L_i) + SUM_{j != i} pc(L_j) <= 148
    4*pc(L_i) + (T - pc(L_i)) <= 148
    3*pc(L_i) <= 148 - T.
For T = 89: pc(L_i) <= 59/3 < 20, so pc <= 19. For T = 90: pc <= 58/3 < 20,
so pc <= 19 again. Lower side: every other layer is <= 19 by the upper side,
and the five layers sum to T >= 89, so
    pc(L_i) = T - SUM_{j != i} pc(L_j) >= 89 - 4*19 = 13.
For T = 90: pc(L_i) >= 90 - 76 = 14. QED

Measured consequence for the search: masks with popcount in [13,19] number
sum_{c=13..19} C(25,c) = 16,708,810 (about half of all 2^25 masks). Any
Phase-A'-style scan restricted to this band is still huge (~1.4e14 pairs),
so the band alone does NOT make a blanket sweep feasible; it only makes the
PRUNED DFS cheap, because P3 (pc(new)+pc(chosen) <= 37) and the deficit /
column-budget prunes bite from the first layers onward.

## Bound 6b — per-layer cap at ANY total (generalizes Bound 6's upper side)

CLAIM: In any GOOD 5x5x5 cube of total T, every z-layer L satisfies
    pc(L) <= floor((148 - T)/3).
PROOF: Identical to Bound 6's upper side, which used only the pair-total cap
pc(L_i)+pc(L_j) <= 37 (Bound 3), valid at EVERY total:
    sum over j != i of [pc(L_i)+pc(L_j) <= 37]
    4*pc(L_i) + (T - pc(L_i)) <= 148,   so   pc(L_i) <= (148-T)/3.
Specializations: T=90 -> pc <= 19; T=89 -> pc <= 19; T=88 -> pc <= 20;
T=85 -> pc <= 21. QED

Use in the code (genproof.c): the per-layer cap is computed as
    capd = min(floor((148-target)/3), 25)
for EVERY target, not just >= 89. For T in {89,90} this coincides with Bound 6;
for control targets below 89 it is likewise PROVED (no heuristic restriction).
The lower band lo = max(1, target-76) is used only when target >= 89 (Bound 6
lower side); for control runs the per-layer lower limit stays at 1.


Status: Bounds 1, 3, 4 and 5 are complete hand proofs from the two given facts.
Current proven limits for n=5: 88 (construction) <= answer <= 90 (Bound 5).
Bound 2's f/M tables are measured exhaustively, with proofs of monotonicity
and soundness of the resulting prune above. No bound was used inside a search
before being written here.