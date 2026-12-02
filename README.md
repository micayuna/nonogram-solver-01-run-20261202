[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/micayuna/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/micayuna/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram Solver

A from-scratch nonogram (paint-by-numbers) solver, written for the
[make.fun bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202).

`main.ts` (Node 22, standard library only) reads each puzzle from
`/input/<id>/puzzle.txt` (width/height, then row clues, then column clues)
and writes the solved grid to `/output/<id>/solution.txt`
(`#` filled, `.` empty, one line per row), answering all 10 instances in
one run.

## How it works

- **Exact line solving:** each row/column is solved with a forward/backward
  dynamic program over its clues — a cell is forced only when it takes the
  same value in every placement consistent with the known cells (verified
  against brute-force enumeration on 3,000 random lines: 0 mismatches).
- **Propagation** to a fixed point over a queue of changed lines.
- **Line probing:** for lines with enumerable placements, placements that
  contradict are discarded and cells common to all survivors are forced.
- **Backtracking:** depth-first search branching on a whole line's
  placements (most constrained line first), falling back to single-cell
  branching when no line is enumerable.
- **Deterministic work budget:** the search budget is counted in line-solves,
  never wall-clock time, so two runs write byte-identical output.

## Practice set (kit)

**400,000** — instances i001–i004 solved (1,000,000 each); i005–i010
(44×43 and up, random dense grids with almost no line-forced cells) not
solved yet. Deterministic (byte-identical across runs), ~14 s for the whole
set (limit 60 s).
