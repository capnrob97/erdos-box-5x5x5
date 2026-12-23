# The Erdős box problem for small cubes: 49 for size 4, 88 for size 5

**Status: size 4 = 49 is proved by a short counting argument, machine-checked in Lean (`lean/`). Read the proof in [Box_size4_proof.pdf](Box_size4_proof.pdf) (3 pages), or alongside its Lean code in [Box_size4_Lean_proof.pdf](Box_size4_Lean_proof.pdf). Size 5 = 88 is a computer-assisted proof; its bounds 88 ≤ answer ≤ 90 are also checked in Lean. Nobody outside this project has checked this work yet.** If you find a mistake, please open an issue.

## The puzzle

Take an n × n × n cube made of small cells, and fill in as many cells as you can. The rule is that no box may have all 8 of its corners filled. A box is any choice of 2 different x values, 2 different y values and 2 different z values, so its sides can be any length, as long as they run along the grid.

Erdős asked about this in 1964. Recent work has settled how fast the maximum grows for very large cubes, but exact values were known only for the smallest sizes.

## Results

| Size n | Maximum | Notes |
| ---: | ---: | --- |
| 2 | 7 | Agrees with Yang (2020) |
| 3 | 22 | Agrees with Yang (2020) |
| 4 | **49** | Proved in Lean. Yang (2020) gives 47; see "A correction for size 4" |
| 5 | **88** | New, as far as we know. Computer search; 88 ≤ answer ≤ 90 checked in Lean |

## A correction for size 4

[Yang (2020)](https://arxiv.org/abs/2011.15010) counts the cells that must be left empty. Any two layers of the 4 × 4 × 4 cube need at least 7 empty cells between them, and Table 1 lists the possibilities by the number of empty cells in each layer. Its last row has 3, 4, 4 and 4 empty cells, with the total given as 19. The sum is 15. With that corrected, the smallest total is 15 instead of 17, so the paper's own argument shows the maximum is at most 64 − 15 = 49.

49 can be reached. Here are the four layers of one example (1 = filled):

```
Layer 1   Layer 2   Layer 3   Layer 4
 0111      1111      0111      1010
 1101      1011      1110      0111
 1110      1101      1011      1111
 1011      1110      1101      0111
```

A complete computer search confirms that 49 is the maximum (`size4/`).

### A short proof, checked in Lean

There is also a self-contained proof that 49 is the maximum, with no search:

1. A 4 × 4 grid with no rectangle of 4 filled corners has at most 9 cells, so any two layers share at most 9 filled cells.
2. Counting pairs of filled cells on the same vertical line: Σ C(d, 2) over the 16 lines equals the total of the 6 layer overlaps, so it is at most 54. Since C(d, 2) + 6 ≥ 3d, with equality only for d = 3 or 4, we get 3T ≤ 54 + 96 = 150, so T ≤ 50.
3. If T = 50, everything is tight: every line has 3 or 4 filled cells (exactly 2 lines have 4), and every pair of layers shares exactly 9. Layer 1's overlaps with the other three layers then add up to 27. Counted cell by cell, the same total is 2 for each of its cells on a 3-line plus 3 for each of its 2 cells on the 4-lines, which is even. 27 is odd, so T = 50 is impossible.

Every step of this, together with the 49-cell example, is checked in Lean 4 with Mathlib. The main theorem is `IsGreatest (BoxFreeSizes 4) 49`, and it uses only Lean's three standard axioms. See `lean/`. The proof is written up in two PDFs: [Box_size4_proof.pdf](Box_size4_proof.pdf), the proof alone, and [Box_size4_Lean_proof.pdf](Box_size4_Lean_proof.pdf), each step next to its Lean code.

## Size 5: why 88 is possible

`size5/cube_88.txt` is a 5 × 5 × 5 cube with 88 filled cells and no full box. `check_cube.py` checks all 1,000 boxes directly.

## Size 5: why 91 or more is impossible

1. Think of the cube as 5 layers, each a 5 × 5 grid. Two layers form a full box exactly when the cells filled in **both** contain the 4 corners of a rectangle.
2. A 5 × 5 grid with no rectangle of 4 filled corners has at most 12 filled cells. So any two layers share at most 12 filled cells, and the 10 pairs of layers share at most 120 in total.
3. Look at the 25 vertical lines through the cube. A line with d filled cells contributes C(d, 2) shared cells to those pairs. With T cells filled in all, the total is smallest when the lines are as even as possible: 114 for T = 88, 117 for T = 89, 120 for T = 90, and 123 for T = 91.
4. 123 is more than 120, so 91 is impossible.

This bound, at most 90, is also checked in Lean, by the same counting as for size 4, together with the 88-cell example (`lean/`).

## Size 5: why 90 and 89 are impossible

The same counting is very tight near the limit:

- **At T = 90 every pair of layers shares exactly 12 cells. At T = 89, at least 7 of the 10 pairs do.** Seven pairs among 5 layers always include a triangle: three layers that pairwise share exactly 12.
- **Every row and column of every layer must be nearly even.** Write ex(d) = C(d, 2) − (3d − 6), which is 6, 3, 1, 0, 0, 1 for d = 0 to 5. Adding it over the 25 lines in any one direction gives at most 270 − 3T: 0 at T = 90 and 3 at T = 89. At T = 90, every line in every direction has exactly 3 or 4 filled cells.
- **There are only 2 patterns for the shared 12 cells.** There are 7,800 rectangle-free 5 × 5 grids with 12 filled, and only 2 up to reordering rows and columns.

The search fixes two layers L1 and L2 that share exactly one of those 2 patterns, adds a third layer sharing exactly 12 with both, and then tries every way to add the last two, keeping track of all three budgets.

| | T = 90 | T = 89 |
| --- | ---: | ---: |
| Layers that pass the row and column budgets | 99,990 | 7,106,565 |
| Pairs (L1, L2) searched, pattern 1 + pattern 2 | 1,518 + 4,569 | 647,376 + 706,827 |
| Cubes found | **0** | **0** |
| Time | under a minute | about 6 hours on 20 cores |

## How it was checked

- **Hidden test.** Given two layers taken from a known 88 cube, the search found 12 completions to 88, including the known cube.
- **Fast method matches slow method.** For 20 random pairs, the method used for the full run found exactly the same third layers as a full scan of every candidate.
- **Every pair was searched.** Each worker writes a completion record after finishing. These records cover every pair for both patterns, with no gaps.
- **A separate program agrees.** Claude wrote its own search, sharing no code with Clyde's, which also finds no cube with 89 or 90.
- **Small sizes match.** The methods give 7, 22 and 49 for sizes 2 to 4.

## What could still be wrong

- Both size 5 programs use the same mathematical shortcuts: the triangle of layers sharing 12, and the three budgets. A mistake in that reasoning would affect both. The proofs are written out in `size5/BOUNDS_n5.md`.
- During the run, several stopped workers were not restarted, which left gaps. They were found by the coverage check and rerun. The final proof uses only completion records.
- The programs were written by AI tools, and nobody outside the project has checked them.

The Lean proofs in `lean/` don't depend on any of this: Lean's kernel checks every step. They cover size 4 completely and the bounds 88 ≤ answer ≤ 90 for size 5. Ruling out 89 and 90 still rests on the search above.

## Run it yourself

See `REPRODUCE.md`. The size 4 search takes about an hour on one core. The size 5 search for T = 90 takes about a minute; T = 89 takes several hours on 20 cores.

To check the Lean proofs, install [elan](https://github.com/leanprover/elan), then in `lean/`:

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

Each of the five `#print axioms` lines must print `[propext, Classical.choice, Quot.sound]`. The project uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Who did what

- **Robert Foster** ([capnrob97](https://github.com/capnrob97)) directed the project, ran the work, and is responsible for these results.
- **Clyde**, an AI agent built on OpenClaw and Qwen4-35B-A3B and running on a DGX Spark, wrote and ran the main programs: the complete search for size 4, and the size 5 searches. Clyde also wrote the Lean proofs.
- **Claude**, an AI model from Anthropic, suggested the problem, found the 49 example and the error in Table 1, worked out the counting bounds and the search plan, wrote the separate checking program and the hidden tests, reviewed the results, and helped draft this README. For the Lean proofs, Claude found the size 4 counting argument, wrote the frozen statement files and the step plan, reviewed each proof, and wrote the PDF.

## Related work

- C. Yang, [A Problem of Erdős Concerning Lattice Cubes](https://arxiv.org/abs/2011.15010) (2020), sizes 2 to 4.
- P. Erdős, On extremal problems of graphs and generalized graphs, Israel J. Math. 2 (1964), 183–190.
- D. Menezes, [The Three-Dimensional Erdős Box Problem Has Exponent 11/4](https://arxiv.org/abs/2609.22381) (2026), growth for large cubes.

## License

MIT. See `LICENSE`.
