// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Method (from the published solvers the bounty names — pbnsolve, LalaFrogKK,
// FastNonogramSolver — and the kit's own reference): exact DP line solving to
// a fixed point, then full probing (each unknown cell tried both ways), then
// depth-first search branching on the first unknown cell of the most
// constrained line, with propagation at every node. Any grid satisfying every
// clue counts, so the search stops at the first solution.
//
// Determinism: every budget is counted in line solves, never in wall time;
// there is no randomness and no clock read, so two runs write the same bytes.
// A puzzle that exhausts its budget is answered with its best partial grid
// (unknown cells empty), which is a valid-format answer worth 0 points.
//
// Node 22 runs `node /bot/main.ts`; plain JavaScript, no dependencies.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budgets per puzzle, counted in line solves (deterministic).
// Probing gets its own cap; DFS gets a node cap plus a shared line-solve cap.
// The whole set must fit one 60-second wall; probing is skipped on large
// puzzles (area > 2500), where it settles almost nothing.
const PROBE_LINE_BUDGET = 200000;
const DFS_NODE_BUDGET = 7000;
const PUZZLE_LINE_BUDGET = 100000;
const PROBE_MAX_AREA = 2500;

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/ +/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

class Solver {
  constructor(p) {
    this.p = p;
    this.W = p.width;
    this.H = p.height;
    const L = Math.max(p.width, p.height);
    let K = 0;
    for (const c of [...p.rows, ...p.cols]) K = Math.max(K, c.length);
    this.maxL = L;
    this.maxK = K;
    // Scratch reused by every line solve (zeroed where the DP never writes).
    this.fwd = new Uint8Array((K + 1) * (L + 1));
    this.bwd = new Uint8Array((K + 1) * (L + 2));
    this.canEmpty = new Uint8Array(L);
    this.fillMark = new Int32Array(L + 1);
    this.emptyBefore = new Int32Array(L + 1);
    this.filledBefore = new Int32Array(L + 1);
    this.lineBuf = new Int8Array(L);
    this.outBuf = new Int8Array(L);
    this.lineSolves = 0;
    this.nodes = 0;
  }

  // One line solved exactly: `lineBuf[0..L)` against `clue`. Writes the cells
  // every consistent placement agrees on into `outBuf`; false = contradiction.
  // Forward/backward DP over the blocks, O(k * L).
  solveLineInto(clue, L) {
    const line = this.lineBuf;
    const out = this.outBuf;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const canEmpty = this.canEmpty;
    const fillMark = this.fillMark;
    const emptyBefore = this.emptyBefore;
    const filledBefore = this.filledBefore;
    const k = clue.length;
    fwd.fill(0);
    bwd.fill(0);
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    // fwd[j * W1 + i]: blocks 0..j-1 fit in [0, i).
    const W1 = L + 1;
    for (let i = 0; i <= L; i++) fwd[i] = filledBefore[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const pbase = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && emptyBefore[i] - emptyBefore[s] === 0) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[pbase + s - 1] === 1;
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    // bwd[j * W2 + i]: blocks j..k-1 fit in [i, L).
    const W2 = L + 2;
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = filledBefore[L] - filledBefore[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const nbase = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && emptyBefore[e] - emptyBefore[i] === 0) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[nbase + e + 1] === 1;
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    for (let c = 0; c < L; c++) canEmpty[c] = 0;
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    for (let i = 0; i <= L; i++) fillMark[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (emptyBefore[s + len] - emptyBefore[s] !== 0) continue;
        const left = j === 0
          ? fwd[s] === 1
          : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1
          ? bwd[k * W2 + e] === 1
          : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  // Line solving to a fixed point on `grid` (changed in place), starting from
  // the dirty lines given (all of them by default).
  // 'solved' | 'stuck' | 'contradiction'
  propagate(grid, rowDirty = null, colDirty = null) {
    const W = this.W;
    const H = this.H;
    const rows = this.p.rows;
    const cols = this.p.cols;
    if (!rowDirty) {
      rowDirty = new Uint8Array(H).fill(1);
      colDirty = new Uint8Array(W).fill(1);
    }
    for (let more = true; more;) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unk = 0;
        for (let x = 0; x < W; x++) {
          this.lineBuf[x] = grid[y * W + x];
          if (grid[y * W + x] === UNKNOWN) unk++;
        }
        if (unk === 0) continue;
        this.lineSolves++;
        if (!this.solveLineInto(rows[y], W)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.outBuf[x] !== this.lineBuf[x]) {
            grid[y * W + x] = this.outBuf[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unk = 0;
        for (let y = 0; y < H; y++) {
          this.lineBuf[y] = grid[y * W + x];
          if (grid[y * W + x] === UNKNOWN) unk++;
        }
        if (unk === 0) continue;
        this.lineSolves++;
        if (!this.solveLineInto(cols[x], H)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.outBuf[y] !== this.lineBuf[y]) {
            grid[y * W + x] = this.outBuf[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  verify(grid) {
    const W = this.W;
    const H = this.H;
    const clueOf = (cells) => {
      const out = [];
      let run = 0;
      for (const c of cells) {
        if (c === FILLED) run++;
        else if (run > 0) {
          out.push(run);
          run = 0;
        }
      }
      if (run > 0) out.push(run);
      return out;
    };
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < H; y++) {
      if (!same(clueOf(grid.subarray(y * W, (y + 1) * W)), this.p.rows[y])) return false;
    }
    const col = new Int8Array(H);
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
      if (!same(clueOf(col), this.p.cols[x])) return false;
    }
    return true;
  }

  // Probing on `grid` (changed in place): every unknown cell tried filled and
  // empty; a value that contradicts is ruled out, and cells both trials agree
  // on are set. Repeats until a full pass moves nothing.
  // 'solved' | 'stuck' | 'contradiction'
  probe(grid, budget) {
    const W = this.W;
    const H = this.H;
    for (let moved = true; moved;) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.lineSolves >= budget) return 'stuck';
        const y = (cell / W) | 0;
        const x = cell % W;
        let solvedGrid = null;
        let contraF = false;
        let contraE = false;
        const grids = [null, null];
        for (let vi = 0; vi < 2; vi++) {
          const v = vi === 0 ? FILLED : EMPTY;
          const g = grid.slice();
          g[cell] = v;
          const rd = new Uint8Array(H);
          const cd = new Uint8Array(W);
          rd[y] = 1;
          cd[x] = 1;
          const st = this.propagate(g, rd, cd);
          if (st === 'contradiction') {
            if (vi === 0) contraF = true;
            else contraE = true;
          } else if (st === 'solved') {
            solvedGrid = g;
            break;
          } else {
            grids[vi] = g;
          }
        }
        if (solvedGrid) {
          grid.set(solvedGrid);
          return 'solved';
        }
        if (contraF && contraE) return 'contradiction';
        if (contraF) {
          grid[cell] = EMPTY;
          moved = true;
        } else if (contraE) {
          grid[cell] = FILLED;
          moved = true;
        } else if (grids[0] && grids[1]) {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && grids[0][i] !== UNKNOWN && grids[0][i] === grids[1][i]) {
              grid[i] = grids[0][i];
              moved = true;
            }
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  // The unknown cell to branch on: the first unknown cell in row-major
  // order. (Cheapest choice per node; the most-constrained-line variant
  // costs a full grid scan per node and searched no better on the practice
  // set's large puzzles.)
  branchCell(grid) {
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return i;
    return -1;
  }

  // Depth-first search with an explicit stack (no recursion: a search path
  // can be thousands of guesses deep). Returns the solved grid or null.
  dfs(startGrid, nodeBudget, lineBudget) {
    const stack = [];
    const push = (grid, branch = -1) => {
      let st;
      if (branch >= 0) {
        const rd = new Uint8Array(this.H);
        const cd = new Uint8Array(this.W);
        rd[(branch / this.W) | 0] = 1;
        cd[branch % this.W] = 1;
        st = this.propagate(grid, rd, cd);
      } else {
        st = this.propagate(grid);
      }
      if (st === 'contradiction') return false;
      if (st === 'solved') {
        this.solution = grid;
        return true;
      }
      const cell = this.branchCell(grid);
      stack.push({ grid, cell, tried: 0 });
      return false;
    };
    if (push(startGrid)) return this.solution;
    while (stack.length > 0) {
      if (this.nodes >= nodeBudget || this.lineSolves >= lineBudget) return null;
      const frame = stack[stack.length - 1];
      if (frame.tried >= 2) {
        stack.pop();
        continue;
      }
      const v = frame.tried === 0 ? FILLED : EMPTY;
      frame.tried++;
      this.nodes++;
      const g = frame.grid.slice();
      g[frame.cell] = v;
      if (push(g, frame.cell)) return this.solution;
    }
    return null;
  }

  // Solve one puzzle: line solving, then probing, then DFS.
  // Always returns a grid (solved, or the best partial grid found).
  solve() {
    const grid = new Int8Array(this.W * this.H);
    const st = this.propagate(grid);
    if (st === 'solved') return grid;
    if (st === 'contradiction') return grid;
    // Probing only pays on small/medium puzzles; on large random puzzles it
    // settles almost nothing and would eat the set's wall budget.
    if (this.W * this.H <= PROBE_MAX_AREA) {
      const ps = this.probe(grid, this.lineSolves + PROBE_LINE_BUDGET);
      if (ps === 'solved') return grid;
      if (ps === 'contradiction') return grid;
    }
    const solved = this.dfs(grid, DFS_NODE_BUDGET, this.lineSolves + PUZZLE_LINE_BUDGET);
    if (solved) return solved;
    return grid;
  }
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle);
  const grid = solver.solve();
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
