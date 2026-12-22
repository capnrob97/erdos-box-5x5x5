# Reproducing the results

Everything in this release can be rebuilt from source with a C compiler and
Python 3. The searches are exhaustive; the expected outputs below were
produced on an ARM64 Linux machine (aarch64, kernel 7.0.x) with:

- gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0
- Python 3.12.3

Times below are from that machine; other hardware will differ.

## Layout

```
README.md              the project write-up (unedited)
LICENSE                MIT, Copyright (c) 2026 Robert Foster
REPRODUCE.md           this file
check_cube.py          checks a cube file: filled count + no full box
size4/                 complete search for n = 4 (maximum 49)
  brute4_layer.c       the program (also handles sizes 2 and 3)
  cube_49.txt          one witness with 49 filled cells
  logs/search_summary.txt   final summary of the complete search
  logs/search_progress.log  progress log of the same run
size5/                 results for n = 5 (maximum 88, no cube at 89 or 90)
  triangle.c           the size-5 search program (self-contained)
  BOUNDS_n5.md         all proofs behind the budgets used by triangle.c
  rect_check.c         checks every 5x5 grid with 13 filled cells
  rect_check_output.txt output of that check (see below)
  cube_88.txt          witness with 88 filled cells, no full box
  test_C.txt           L1/L2 masks for the hidden control test
  patterns/representatives.txt  the 2 pattern representatives for T = 90
  equiv_test.log       fast-vs-slow method equivalence check (20 pairs)
  control_test_t88.log hidden control test at T = 88 (finds 12 cubes)
  t90_cleanroom.log    complete T = 90 search (both reps), produced in the
                       clean room by building triangle.c from this release
                       with `gcc -O2 -Wall -Wextra` (source sha256 listed in
                       SHA256SUMS; see "Program version" note below)
  t89_logs/            all logs and checkpoints of the complete T = 89 run
```

## Build

From this directory:

```sh
gcc -O2 -Wall -Wextra -o check_size4 size4/brute4_layer.c
gcc -O2 -Wall -Wextra -o triangle size5/triangle.c
gcc -O2 -o rect_check size5/rect_check.c
python3 --version   # any Python 3; no third-party packages needed
```

## Check 1: the two witness cubes

`check_cube.py` reads a cube file (five 5x5 grids, or four 4x4 grids for
size 4, one blank line between layers) and verifies the filled count and
that none of the boxes has all 8 corners filled.

```sh
python3 check_cube.py size5/cube_88.txt
# expected:
#   n = 5
#   filled = 88
#   GOOD

python3 check_cube.py size4/cube_49.txt
# expected:
#   n = 4
#   filled = 49
#   GOOD
```

## Check 2: every 5x5 grid with 13 filled cells has a filled-corner rectangle

The size-5 argument rests on the fact that any two layers share at most 12
filled cells, because a 5x5 grid with no filled-corner rectangle has at most
12 filled cells. `size5/rect_check.c` verifies the underlying fact by
exhaustion: it tests all C(25,13) = 5,200,300 grids with exactly 13 filled
cells and reports whether each contains a rectangle whose four corners are
all filled.

```sh
./rect_check > rect_check_output.txt   # takes about a minute
# expected final lines:
#   grids with exactly 13 filled cells tested: 5200300
#   expected count C(25,13):                   5200300
#   grids containing a filled-corner rectangle: 5200300
#   grids WITHOUT one (must be 0):              0
#   ALL 5200300 GRIDS CONTAIN A FILLED-CORNER RECTANGLE
```

The saved output of this check is `size5/rect_check_output.txt`. The program
exits non-zero if any grid lacks such a rectangle.

## Check 3: sizes 2 and 3 (and the size-4 search)

`brute4_layer.c` runs a complete layered search for an n x n x n cube; `N` is
the size. With `--crosscheck` it independently re-verifies each candidate by
literal box checks. Size 5 is far too large for this program (2^125 fillings).

```sh
./check_size4 2 --crosscheck   # expected: MAXIMUM filled count of a GOOD cube: 7
./check_size4 3 --crosscheck   # expected: MAXIMUM filled count of a GOOD cube: 22
# The complete size-4 search is included in this release (see size4/logs/);
# rerunning it takes about an hour on one core and should print the same:
#   MAXIMUM filled count of a GOOD cube: 49
```

## Check 4: hidden control test for the size-5 search (T = 88)

`test_C.txt` holds two layers L1, L2 taken from a known 88-cube that overlap
in exactly 12 cells. `./triangle test` runs only stages c and d of the real
search with these fixed layers at T = 88; it must find all completions.

```sh
./triangle test
# expected (from control_test_t88.log):
#   L3 overlap-12-with-L1 (pre second check):          3030928
#   L3 overlap-12-with-both + Bound 3:                 522088
#   L3 after compat + excess prunes:                   10
#   Triples tried (stage d entered):                  10
#   Cubes found:                                      12
```

The full saved log is `size5/control_test_t88.log`. One of the 12 cubes is
`cube_88.txt`; verify with:

```sh
python3 check_cube.py size5/cube_88.txt   # filled = 88, GOOD (see Check 1)
```

## Check 5: fast method equals slow method (equivalence test)

The complete T = 89 run used a cached per-layer candidate-list method instead
of scanning every pool layer for each pair. `equiv_test.log` compares the two
methods on 20 random pairs and prints LIST_MATCH for each, ending with EQUIV OK.

```sh
grep 'equiv rep' size5/equiv_test.log | grep -c LIST_MATCH   # expected: 20
tail -3 size5/equiv_test.log              # expected last line: EQUIV OK
```

## Check 6: complete searches at T = 90 and T = 89

Both pattern representatives are hard-coded in `triangle.c` (REP_MASK), so a
single command runs both, one after the other:

```sh
./triangle gen 90            # default per-run cap is 2100 s; actual run ~70 s total
# expected totals (see size5/t90_cleanroom.log):
#   rep0: pairs=1518, cubes_so_far=0
#   rep1: pairs=4569, cubes_so_far=0
./triangle gen 89 --tmax 45000   # single-core; the archived run used 20 cores in chunks (~6 h wall)
# expected: no CUBE FOUND lines; every chunk ends with an ALLDONE line reporting total_cubes=0
```

You do NOT need to rerun T = 89: all logs and checkpoints of the complete
archived run are included under `size5/t89_logs/`. The commands above let you
rerun any part yourself. To search only one representative: `--rep 0` or
`--rep 1`.

## Verifying the coverage records (T = 89)

The T = 89 run was split into chunks across cores; each chunk writes a COVERAGE
record for the pair range it actually completed. The completeness proof uses
these records only: they must tile [0, P) with no gaps (overlaps are allowed —
some pairs were searched twice by overlapping relaunches).

P values from the logs: rep0 P = 647376, rep1 P = 706827.

```sh
# list every COVERAGE record for one rep:
grep -h 'COVERAGE' size5/t89_logs/*.log | grep REP0   # (or REP1)
```

Each line looks like:

```
REP0 COVERAGE pairs_processed=71931 window=[0,71931) of P=647376
```

To verify tiling with no gaps, extract all windows for a rep, sort by start,
and check that they cover [0, P) contiguously (a later window may start before
an earlier one ends; nothing may be skipped). Example in Python:

```python
import re, glob
for rep, P in (("REP0", 647376), ("REP1", 706827)):
    wins = []
    for f in glob.glob("size5/t89_logs/*.log"):
        for line in open(f):
            m = re.search(rep + r" COVERAGE pairs_processed=\d+ window=\[(\d+),(\d+)\) of P=(\d+)", line)
            if m and int(m.group(3)) == P:
                wins.append((int(m.group(1)), int(m.group(2))))
    wins.sort()
    cur = 0; gaps = []
    for a, b in wins:
        if a > cur: gaps.append((cur, a))
        cur = max(cur, b)
    print(rep, "covered to", cur, "of P =", P, "| gaps:", gaps if gaps else "NONE")
```

Expected output: both reps covered fully (`covered to 647376 of P = 647376`
and `... 706827 ...`) with `gaps: NONE`. The saved logs also contain the final
tiling check performed during the run (see the report accompanying this
release); the records above are the authoritative source.

## Provenance of the T = 89 logs

Every chunk log under `size5/t89_logs/` was produced by one binary,
`./triangle`, compiled on 2026-12-22 at 09:31:21 from the exact source in this
release. Evidence chain:

- Released `size5/triangle.c` sha256:
  `ba4e4ff0ddeb37de8510ffc0a3d6ae0931356203a7edba4dfbdefac06a9a1fb6`
  (also listed in SHA256SUMS; byte-identical to the source file that was
  edited — last edit 09:31:16, no later modification).
- The binary that ran all T = 89 chunks had sha256:
  `6c4f028f1017d39ea8dde322c65c41448d38e4abd19b5915e3ba787f94a2d505`
  (built 09:31:21 with `gcc -O2` from that source; the clean-room rebuild of
  this release's triangle.c with `gcc -O2 -Wall -Wextra` on the same machine
  produced a byte-identical binary, confirming the source-to-binary link).
- All launch paths (the driver script and the watcher/rebalance scripts) invoke
  that single `./triangle`; no other production binary exists anywhere in the
  project tree.
- Original chunk logs were written between 09:39:56 and 15:24:27 on Dec 22 —
  entirely after the final source edit and rebuild. Every log shipped here is
  byte-identical to its original (verified with cmp).

Conclusion: no T = 89 chunk ran on an earlier version of triangle.c. The only
archived logs that predated a source change were the old T = 90 fixed-run
logs, which have been replaced by `t90_cleanroom.log` (see above).

## What each log contains

- `size4/logs/search_summary.txt` — final lines of the complete size-4 search,
  including the maximum (49) and witness masks 31711, 48510, 55230, 61171.
- `size4/logs/search_progress.log` — per-progress output of that same run.
- `size5/t90_cleanroom.log` — complete T = 90 search (both reps in one run):
  pool sizes, pair counts, stage totals, and ALLDONE lines with total_cubes=0.

## Program version of t90_cleanroom.log

`t90_cleanroom.log` was produced by building the released `size5/triangle.c`
itself (clean-room build: `gcc -O2 -Wall -Wextra -o triangle size5/triangle.c`,
gcc 13.3.0, ARM64). Its source is exactly the file in this release — verify
with `sha256sum -c SHA256SUMS`. Earlier archived T = 90 logs were removed from
this release because they predate a stage-c speedup of triangle.c; the numbers
below match only the current source.
- `size5/control_test_t88.log` — the hidden control test (12 cubes at T = 88).
- `size5/equiv_test.log` — fast-vs-slow equivalence on 20 pairs.
- `size5/t89_logs/` — every chunk log and checkpoint of the complete T = 89
  run, including gap-relaunch chunks (gap_*.log) and the driver launches.
