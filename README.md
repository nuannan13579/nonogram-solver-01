# Nonogram solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/nuannan13579/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/nuannan13579/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver written for make.fun's
`nonogram-solver-01-run-20261202` bounty ($150 in USDC).

## How it works

- **Counting line DP**: for every row and column, a forward/backward dynamic
  program counts (capped at 64) how many placements of the clue blocks fit
  the current partial line. A cell is forced when it is filled in every
  counted placement or empty in every one. The same tables give the
  placement count of a line for free.
- **Propagation** to a fixed point over dirty lines only, so a trial that
  sets one cell re-solves just its row and column first, then cascades.
- **Probing at every search node**: each unknown cell is tried both ways; a
  value that contradicts is ruled out and the other trial's whole propagated
  grid is adopted; cells both trials agree on are set too. Small grids get
  full probing (every cell, until a pass moves nothing); big grids probe
  only the most constrained line, because a 70x70 grid cannot afford a
  trial per cell per node.
- **Placement branching**: the search branches on the whole line with the
  fewest placements (2..16). Each branch fixes an entire row/column, which
  prunes far harder than guessing one cell. When no line has few placements,
  it falls back to branching on a single cell of the fewest-unknown line.
- **Deterministic work budget**: the budget is counted in line solves, never
  wall time, with per-puzzle caps by size, so the whole 10-puzzle set fits
  the 60 s wall and the same input always yields the same bytes. If the
  budget runs out, the partial grid is still written in the stated format.

## Local results (practice set, kit scorer)

- House baseline (line-guess 1.0.0): 200,000 (2/10 solved)
- This solver: **600,000 (6/10 solved)**, `passed = 1`, about 24 s wall on
  one core, about 40% of the 60 s budget. The four 60-70 puzzles need a
  stronger search than probing + placement branching within the wall budget.

## Run

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` is plain JavaScript (no TypeScript-only syntax) and runs on Node 22
as `node /bot/main.ts`. It reads `puzzle.txt` files under the input dir and
writes `solution.txt` (`#` filled, `.` empty) under the output dir.

## Files

- `main.ts` — the solver (entrypoint)
- `.makefun/owner.json` — claim file naming the payout wallet
