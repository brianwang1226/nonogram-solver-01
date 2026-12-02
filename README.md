# Nonogram Solver — make.fun entry

A fast, deterministic nonogram (paint-by-numbers) solver in a single
`main.ts` (Node 22, no dependencies). It answers all 10 instances of a set
in one run, inside the 60-second wall budget.

## How it works

- **Exact DP line solving**: every row/column is solved exactly with a
  forward/backward dynamic program over its block clues; cells every
  consistent placement agrees on are forced. Propagated to a fixed point
  with dirty-line tracking.
- **Cell probing at the root**: every unknown cell is tried both ways; a
  value that contradicts is ruled out, and cells both trials agree on are
  set. Passes repeat while they settle a meaningful share of the unknowns.
- **Placement probing at every search node**: the sparsest line's
  consistent placements are each tried with full propagation; survivors are
  intersected for forced cells.
- **Depth-first search**: branches on a single cell of the sparsest line,
  filled first.
- **Deterministic work budget**: the search is bounded by counting line
  solves, never the wall clock, so two executions write identical bytes.

## Practice-set result

6 of 10 instances solved on the kit's practice set (score 600,000 of
1,000,000), beating the house baseline (line-guess 1.0.0, 200,000). The four
60–70-cell instances are left as validly formatted but unsolved grids when
their work share runs out, rather than risking the wall budget.

## Layout

- `main.ts` — the solver (reads `/input/<id>/puzzle.txt`, writes
  `/output/<id>/solution.txt`)
- `LICENSE` — MIT
- `.makefun/owner.json` — claim file naming the entry wallet

Built for the make.fun competition
[nonogram-solver-01-run-20261202](https://make.fun/c/nonogram-solver-01-run-20261202)
("Build the best nonogram solver, 2 December 2026", $150).
