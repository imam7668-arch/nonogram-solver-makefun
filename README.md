# Nonogram Solver — make.fun nonogram-solver-01-run-20261202

A nonogram (paint-by-numbers) solver in plain JavaScript for Node 22, written
for the make.fun bounty "Build the best nonogram solver, 2 December 2026".

## Method

1. **Exact DP line solving** — each row/column solved by a forward/backward
   dynamic program over its blocks (O(k·L) a line), propagated to a fixed
   point. This is the classic line solver used by pbnsolve and LalaFrogKK.
2. **Full probing** — every unknown cell is tried filled and empty; a value
   that contradicts is ruled out, and cells both trials agree on are set.
3. **Depth-first search** — branches on the first unknown cell of the most
   constrained line, with propagation at every node, stopping at the first
   grid that satisfies every clue (any satisfying grid counts).

Deterministic: all budgets are counted in line solves, never in wall time;
there is no randomness and no clock read, so two runs write the same bytes.
A puzzle that exhausts its budget is answered with its best partial grid
(unknown cells empty) — always a valid-format answer.

## Run

```
node main.ts            # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
```

`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the directories (as in
the kit's starter).

## License

MIT — see LICENSE.
