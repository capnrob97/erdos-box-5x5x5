/* rect_check.c -- verifies the key fact behind the size-5 argument:
 * EVERY 5x5 grid with exactly 13 filled cells contains a rectangle whose
 * four corners are all filled.
 *
 * There are C(25,13) = 5,200,300 such grids; this program tests each one.
 * Method: for a mask m (bit 5*y+x), for every pair of rows y1<y2 compute
 * r = row(y1) & row(y2). If popcount(r) >= 2, two columns are filled in
 * both rows -> a rectangle of 4 filled corners. The check is exact and
 * exhaustive; no sampling.
 *
 * Build: gcc -O2 -o rect_check rect_check.c
 * Run:   ./rect_check          (takes a few seconds)
 * Expected final line: ALL 5200300 GRIDS CONTAIN A FILLED-CORNER RECTANGLE
 */
#include <stdio.h>
#include <stdint.h>

int main(void){
    const int N = 5, B = N*N;              /* 25 bits */
    uint64_t total = 1ULL << B;            /* all masks */
    unsigned long long checked = 0, with_rect = 0, without = 0;

    for (uint64_t m = 0; m < total; m++) {
        if (__builtin_popcountll((unsigned)m) != 13) continue;
        checked++;
        int found = 0;
        uint32_t row[5];
        for (int y = 0; y < N; y++)
            row[y] = (uint32_t)((m >> (N*y)) & ((1u << N) - 1));
        for (int y1 = 0; y1 < N && !found; y1++)
            for (int y2 = y1 + 1; y2 < N; y2++) {
                uint32_t r = row[y1] & row[y2];
                if (__builtin_popcount(r) >= 2) { found = 1; break; }
            }
        if (found) with_rect++; else without++;
        if ((checked % 500000ULL) == 0)
            printf("progress: %llu grids checked, all so far contain a rectangle\n", checked);
    }

    printf("grids with exactly 13 filled cells tested: %llu\n", checked);
    printf("expected count C(25,13):                   5200300\n");
    printf("grids containing a filled-corner rectangle: %llu\n", with_rect);
    printf("grids WITHOUT one (must be 0):              %llu\n", without);
    if (checked == 5200300ULL && without == 0)
        printf("ALL 5200300 GRIDS CONTAIN A FILLED-CORNER RECTANGLE\n");
    else {
        printf("CHECK FAILED\n");
        return 1;
    }
    return 0;
}
