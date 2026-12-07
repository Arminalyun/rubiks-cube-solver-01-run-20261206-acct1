# Rubik's Cube Solver — Kociemba Two-Phase

[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/Arminalyun/rubiks-cube-solver-01-run-20261206-acct1/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/Arminalyun/rubiks-cube-solver-01-run-20261206-acct1/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

A Rubik's Cube 3x3 solver for the [make.fun bounty](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206): one program answers 10 scrambled cubes, each scored by solution length against par (scramble length − 2) in the half-turn metric.

## How it works

`main.ts` implements Kociemba's two-phase algorithm from scratch, cubie-level,
with no dependencies and no precomputed tables in the repo:

- **Coordinates**: corner twist (3^7), edge flip (2^11), slice-edge FRtoBR
  (11,880) for phase 1; corner URFtoDLF (20,160, folded with corner parity)
  and edge URtoDF (665,280) for phase 2.
- **Tables built at runtime**: all move tables and pruning tables (combined
  twist+flip BFS, slice BFS to the in-slice goal set, phase-2 BFS tables) are
  built when the program starts, so the repository stays small (~18 KB).
- **Search**: IDA* in both phases with canonical move ordering (never the same
  face twice, opposite faces only in U D / R L / F B order). Phase 1 secures
  one valid solution first (safety net), then the optimiser tries more
  phase-1 solutions and deeper phase-1 depths, keeping the shortest total.
  Every budget is a node count, never wall time, so two runs on the same set
  write identical bytes.

## Run

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/cube.txt` (54-letter Kociemba facelet string) and writes
`/output/<id>/solution.txt` (space-separated moves, half-turn metric).

## Local results (practice set, Node 22)

- Score: **586,697 / 1,000,000** (10/10 valid, solutions 19–24 moves)
- Total runtime: **~9.3 s** for 10 cubes (limit 60 s)
- Entry size: ~18 KB (limit 1 MiB)
