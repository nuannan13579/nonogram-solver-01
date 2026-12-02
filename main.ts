// Nonogram solver for make.fun bounty nonogram-solver-01-run-20261202.
//
// Approach, written from scratch in this session:
//   1. Exact line solving with a *counting* forward/backward DP: for every
//      row/column the DP counts (capped at 64) how many placements of the
//      clue blocks fit the current partial line. A cell is forced when it is
//      filled in every counted placement or empty in every one. The same
//      tables give the placement count of a line for free.
//   2. Propagation to a fixed point, re-solving only dirty lines.
//   3. Probing at every search node: each unknown cell is tried both ways;
//      a value that contradicts is ruled out and the other trial's whole
//      propagated grid is adopted; cells both trials agree on are set too.
//      Small grids get full probing (every cell, until a pass moves
//      nothing); big grids probe only the most constrained line, because a
//      70x70 grid cannot afford a trial per cell per node.
//   4. Placement branching: the search branches on the whole line with the
//      fewest placements (2..16). Each branch fixes an entire row/column,
//      which prunes far harder than guessing one cell. When no line has few
//      placements, it falls back to branching on a single cell of the
//      fewest-unknown line.
//   5. Deterministic work budget: the budget is counted in line solves,
//      never wall time. The program reads no clock and no randomness, so two
//      runs on the same input produce the same bytes. Puzzles are solved
//      smallest first so the easy points are banked before the big grids
//      spend the shared budget. A puzzle whose budget runs out still gets a
//      valid-format partial grid, so the entry stays "passed".
//
// Usage: MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
// main.ts is plain JavaScript (no TypeScript-only syntax) and runs on Node 22
// as `node /bot/main.ts`. It reads puzzle.txt files under the input dir and
// writes solution.txt ('#' filled, '.' empty) under the output dir.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// A cap on placement counts: anything above it is just "many".
const MANY = 64;

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Counting line DP.
//
// line: Int8Array-like of length L, values UNKNOWN/FILLED/EMPTY.
// clue: array of block lengths, k = clue.length, W = L + 1.
// Returns null when no placement fits, otherwise { count, canEmpty, canFill }:
//   count    -- number of consistent placements (capped at MANY)
//   canEmpty[c] -- some placement leaves cell c empty
//   canFill[c]  -- some placement fills cell c
// ---------------------------------------------------------------------------

// Scratch buffers for lineTables, reused across calls (the solver is
// single-threaded and lineTables is never called reentrantly). Lines are at
// most 70 cells in this competition; 128 leaves headroom, and a line of
// length L holds at most ceil(L/2) blocks.
const _MAXL = 128;
const _MAXK = 64;
const _emptyBefore = new Int32Array(_MAXL + 1);
const _filledBefore = new Int32Array(_MAXL + 1);
const _fwd = new Int32Array((_MAXK + 1) * (_MAXL + 1));
const _bwd = new Int32Array((_MAXK + 1) * (_MAXL + 1));
const _canEmpty = new Uint8Array(_MAXL);
const _fillMark = new Int32Array(_MAXL + 1);

function lineTables(line, clue) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  // Prefix counts of forced cells, for O(1) segment tests.
  const eb = _emptyBefore;
  const fb = _filledBefore;
  for (let i = 0; i < L; i++) {
    eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i] + (line[i] === FILLED ? 1 : 0);
  }

  // fwd[j * W + i]: placements of the first j blocks inside prefix [0, i).
  const fw = _fwd;
  const bw = _bwd;
  fw.fill(0, 0, (k + 1) * W);
  bw.fill(0, 0, (k + 1) * W);
  for (let i = 0; i <= L; i++) fw[i] = fb[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let n = 0;
      // Cell i-1 empty: first j blocks already fit in [0, i-1).
      if (line[i - 1] !== FILLED) n += fw[base + i - 1];
      // Block j-1 ends exactly at i.
      const s = i - len;
      if (s >= 0 && eb[i] - eb[s] === 0) {
        if (j === 1) {
          if (fw[s] > 0) n += fw[s];
        } else if (s >= 1 && line[s - 1] !== FILLED && fw[prev + s - 1] > 0) {
          n += fw[prev + s - 1];
        }
      }
      fw[base + i] = n > MANY ? MANY : n;
    }
  }
  if (fw[k * W + L] === 0) return null;

  // bwd[j * W + i]: placements of blocks j..k-1 inside suffix [i, L).
  const totalFilled = fb[L];
  for (let i = 0; i <= L; i++) bw[k * W + i] = totalFilled - fb[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let n = 0;
      // Cell i empty: blocks j.. fit in [i+1, L).
      if (line[i] !== FILLED) n += bw[base + i + 1];
      // Block j starts exactly at i.
      const e = i + len;
      if (e <= L && eb[e] - eb[i] === 0) {
        if (j === k - 1) {
          if (bw[k * W + e] > 0) n += bw[k * W + e];
        } else if (e < L && line[e] !== FILLED && bw[next + e + 1] > 0) {
          n += bw[next + e + 1];
        }
      }
      bw[base + i] = n > MANY ? MANY : n;
    }
  }

  // canEmpty[c]: some j with first j blocks before c and the rest after c.
  const canEmpty = _canEmpty;
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) { canEmpty[c] = 0; continue; }
    canEmpty[c] = 0;
    for (let j = 0; j <= k; j++) {
      if (fw[j * W + c] > 0 && bw[j * W + c + 1] > 0) { canEmpty[c] = 1; break; }
    }
  }
  // canFill[c]: some block covers c. Difference array over consistent starts.
  const fillMark = _fillMark;
  for (let c = 0; c <= L; c++) fillMark[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (eb[s + len] - eb[s] !== 0) continue;
      const left = j === 0
        ? fw[s] > 0
        : (s >= 1 && line[s - 1] !== FILLED && fw[j * W + s - 1] > 0);
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1
        ? bw[k * W + e] > 0
        : (e < L && line[e] !== FILLED && bw[(j + 1) * W + e + 1] > 0);
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  const canFill = new Uint8Array(L);
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    canFill[c] = run > 0 ? 1 : 0;
  }
  // Copy canEmpty out: the scratch is reused by the next call.
  return { count: fw[k * W + L], canEmpty: canEmpty.slice(0, L), canFill };
}

// Forward-only placement count: number of consistent placements (capped at
// MANY), or 0. About a quarter of lineTables' work: no backward DP, no
// canEmpty/canFill. Used by branchLine, which counts every line per node.
function countFwd(line, clue) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  const eb = _emptyBefore;
  const fb = _filledBefore;
  for (let i = 0; i < L; i++) {
    eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i] + (line[i] === FILLED ? 1 : 0);
  }
  const fw = _fwd;
  fw.fill(0, 0, (k + 1) * W);
  for (let i = 0; i <= L; i++) fw[i] = fb[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let n = 0;
      if (line[i - 1] !== FILLED) n += fw[base + i - 1];
      const s = i - len;
      if (s >= 0 && eb[i] - eb[s] === 0) {
        if (j === 1) {
          if (fw[s] > 0) n += fw[s];
        } else if (s >= 1 && line[s - 1] !== FILLED && fw[prev + s - 1] > 0) {
          n += fw[prev + s - 1];
        }
      }
      fw[base + i] = n > MANY ? MANY : n;
    }
  }
  return fw[k * W + L];
}

// Exact line solve: cells forced by every consistent placement.
// Returns null on contradiction, otherwise an Int8Array of length L.
function solveLine(line, clue) {
  const t = lineTables(line, clue);
  if (t === null) return null;
  const out = new Int8Array(line.length);
  for (let c = 0; c < line.length; c++) {
    if (line[c] !== UNKNOWN) { out[c] = line[c]; continue; }
    const f = t.canFill[c] === 1;
    const e = t.canEmpty[c] === 1;
    if (!f && !e) return null;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return out;
}

// Number of consistent placements of a line (capped at MANY), or 0.
function placementCount(line, clue) {
  return countFwd(line, clue);
}

// Enumerate every consistent placement of a line as full Int8Array lines.
// Call only when placementCount(line, clue) is small (<= 16): the recursion
// prunes on known cells, so the search stays tiny.
function enumeratePlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  // nextFilled[i]: first FILLED cell at or after i, or -1.
  const nextFilled = new Int32Array(L + 1);
  nextFilled[L] = -1;
  for (let i = L - 1; i >= 0; i--) {
    nextFilled[i] = line[i] === FILLED ? i : nextFilled[i + 1];
  }
  const emptyBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  // suffixLen[j]: cells the blocks j..k-1 need at minimum (blocks + gaps).
  const suffixLen = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) suffixLen[j] = suffixLen[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);

  const out = [];
  const cur = new Int8Array(L).fill(EMPTY); // all EMPTY; blocks are written in as placed
  const place = (j, pos, lastEnd) => {
    if (out.length >= cap) return;
    if (j === k) {
      // The separator cell right after the last block must not be filled,
      // and no FILLED cell may remain uncovered after the last block.
      if (lastEnd >= 0 && lastEnd < L && line[lastEnd] === FILLED) return;
      if (pos <= L && nextFilled[pos] !== -1) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    const maxStart = L - suffixLen[j];
    for (let s = pos; s <= maxStart; s++) {
      const e = s + len;
      // The separator cell before this block must not be filled.
      if (s > 0 && line[s - 1] === FILLED) {
        // A filled cell before s can never be covered by this or a later
        // block (later blocks start even further right), so stop the scan.
        if (nextFilled[pos] !== -1 && nextFilled[pos] < s) return;
        continue;
      }
      // Any filled cell in [pos, s) is left uncovered: this start is dead,
      // and every later start leaves it uncovered too.
      const f = nextFilled[pos];
      if (f !== -1 && f < s) return;
      // The cell right after this block is its separator and must be empty:
      // a filled cell there can be covered by no later block.
      if (e < L && line[e] === FILLED) continue;
      // The block must not swallow the separator: a filled cell exactly at
      // e belongs to a later block, but then this block's separator is
      // filled, so this start is dead (later starts are still possible).
      if (f === e) continue;
      if (!noEmpty(s, e)) continue;
      for (let c = s; c < e; c++) cur[c] = FILLED;
      place(j + 1, Math.min(e + 1, L), e);
      for (let c = s; c < e; c++) cur[c] = EMPTY;
      if (out.length >= cap) return;
    }
  };
  place(0, 0, -1);
  return out;
}

// The block lengths of one line of cells (FILLED runs).
function lineClue(cells) {
  const out = [];
  let n = 0;
  for (const c of cells) {
    if (c === FILLED) n++;
    else if (n > 0) { out.push(n); n = 0; }
  }
  if (n > 0) out.push(n);
  return out;
}

function sameClue(a, b) {
  return a.length === b.length && a.every((v, i) => v === b[i]);
}

// Whether a complete grid satisfies every clue.
function verifyGrid(puzzle, grid) {
  const { width, height, rows, cols } = puzzle;
  for (let y = 0; y < height; y++) {
    if (!sameClue(lineClue(grid.subarray(y * width, (y + 1) * width)), rows[y])) return false;
  }
  const col = new Int8Array(height);
  for (let x = 0; x < width; x++) {
    for (let y = 0; y < height; y++) col[y] = grid[y * width + x];
    if (!sameClue(lineClue(col), cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation to a fixed point over dirty lines only.
// budget is { units } (line solves); hitting zero returns 'stuck'.
// ---------------------------------------------------------------------------

function propagate(puzzle, grid, budget, dirtyRows, dirtyCols, changedOut) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);
  let work = 0;
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget.units) return { status: 'stuck', work };
      const solved = solveLine(rowBuf, rows[y]);
      if (solved === null) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) {
        if (solved[x] !== rowBuf[x]) {
          grid[y * W + x] = solved[x];
          if (changedOut) changedOut.push(y * W + x);
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget.units) return { status: 'stuck', work };
      const solved = solveLine(colBuf, cols[x]);
      if (solved === null) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) {
        if (solved[y] !== colBuf[y]) {
          grid[y * W + x] = solved[y];
          if (changedOut) changedOut.push(y * W + x);
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return { status: 'stuck', work };
  return { status: verifyGrid(puzzle, grid) ? 'solved' : 'contradiction', work };
}

// One trial: set one cell on a copy and propagate from its row/column.
function trial(puzzle, grid, cell, value, budget) {
  const g = grid.slice();
  g[cell] = value;
  const { width: W, height: H } = puzzle;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const changed = [cell];
  const r = propagate(puzzle, g, budget, dr, dc, changed);
  return { grid: g, status: r.status, work: r.work, changed };
}

// The most constrained line: fewest unknown cells (> 0). Returns
// { isRow, index, cells } with cells the unknown cell positions.
function mostConstrainedLine(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  let best = null;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    const cells = [];
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { n++; cells.push(y * W + x); }
    if (n > 0 && n < bestCount) { bestCount = n; best = { isRow: true, index: y, cells }; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    const cells = [];
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) { n++; cells.push(y * W + x); }
    if (n > 0 && n < bestCount) { bestCount = n; best = { isRow: false, index: x, cells }; }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Probing: try both values for unknown cells. A value that contradicts is
// ruled out (the other trial's whole propagated grid is adopted); cells
// both trials agree on are set too.
//
// Small grids get full probing: every unknown cell, repeated until a full
// pass moves nothing. That is the deduction that cracks the 40-50 grids.
// Big grids cannot afford it (a 70x70 grid holds ~4900 cells), so they
// probe only the unknown cells of the most constrained line (at most 16),
// up to two passes.
// ---------------------------------------------------------------------------

const PROBE_CELLS = 16;
const FULL_PROBE_AREA = 2500;

function probe(puzzle, grid, budget) {
  let work = 0;
  let r = propagate(puzzle, grid, budget);
  work += r.work;
  if (r.status !== 'stuck' || work > budget.units) return { status: r.status, work };
  const full = puzzle.width * puzzle.height <= FULL_PROBE_AREA;
  const maxPasses = full ? 3 : 2;
  for (let pass = 0; pass < maxPasses; pass++) {
    let moved = false;
    let cells;
    if (full) {
      cells = null; // scan the whole grid in order
    } else {
      const line = mostConstrainedLine(puzzle, grid);
      if (line === null) return { status: verifyGrid(puzzle, grid) ? 'solved' : 'contradiction', work };
      cells = line.cells.slice(0, PROBE_CELLS);
    }
    const scan = cells ?? null;
    const total = scan === null ? grid.length : scan.length;
    for (let ci = 0; ci < total; ci++) {
      const cell = scan === null ? ci : scan[ci];
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(puzzle, grid, cell, FILLED, { units: budget.units - work });
      work += a.work;
      if (a.status === 'solved') {
        grid.set(a.grid);
        return { status: 'solved', work };
      }
      const b = trial(puzzle, grid, cell, EMPTY, { units: budget.units - work });
      work += b.work;
      if (work > budget.units) return { status: 'stuck', work };
      if (a.status === 'contradiction' && b.status === 'contradiction') {
        return { status: 'contradiction', work };
      }
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return { status: 'solved', work };
      }
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        // Cells both trials agree on: only cells either trial changed can
        // possibly agree, so scan the changed sets, not the whole grid.
        for (const i of a.changed) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        for (const i of b.changed) {
          if (grid[i] === UNKNOWN && b.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = b.grid[i];
            changed = true;
          }
        }
        if (changed) {
          r = propagate(puzzle, grid, { units: budget.units - work });
          work += r.work;
          if (r.status !== 'stuck') return { status: r.status, work };
        }
      }
      if (changed) moved = true;
    }
    if (!moved) break;
  }
  return { status: 'stuck', work };
}

// ---------------------------------------------------------------------------
// Branching. Prefer a whole line with few placements; fall back to one cell.
// ---------------------------------------------------------------------------

const MAX_BRANCH_PLACEMENTS = 16;
const COUNT_UNKNOWN_LIMIT = 24;

// Find the row/column with the fewest placements in [2, MAX_BRANCH_PLACEMENTS].
// Lines with more than COUNT_UNKNOWN_LIMIT unknown cells are skipped: their
// placement counts are rarely small and counting them all costs too much.
// Returns { isRow, index, placements } or null.
function branchLine(puzzle, grid, budget) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);
  let best = null;
  let bestCount = Infinity;
  const scan = (isRow, index, buf, clue) => {
    let unknown = 0;
    for (let i = 0; i < buf.length; i++) if (buf[i] === UNKNOWN) unknown++;
    if (unknown === 0 || unknown > COUNT_UNKNOWN_LIMIT) return;
    if (budget.units <= 0) return;
    budget.units--;
    const count = placementCount(buf, clue);
    if (count >= 2 && count <= MAX_BRANCH_PLACEMENTS && count < bestCount) {
      bestCount = count;
      best = { isRow, index, count };
    }
  };
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
    scan(true, y, rowBuf, rows[y]);
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
    scan(false, x, colBuf, cols[x]);
  }
  if (best === null) return null;
  // Enumerate that line's placements (count already known small).
  const buf = best.isRow ? rowBuf : colBuf;
  if (best.isRow) {
    for (let x = 0; x < W; x++) buf[x] = grid[best.index * W + x];
  } else {
    for (let y = 0; y < H; y++) buf[y] = grid[y * W + best.index];
  }
  const clue = best.isRow ? rows[best.index] : cols[best.index];
  const placements = enumeratePlacements(buf, clue, MAX_BRANCH_PLACEMENTS + 1);
  if (placements.length < 2 || placements.length > MAX_BRANCH_PLACEMENTS) return null;
  return { isRow: best.isRow, index: best.index, placements };
}

// Apply one placement (a full solved line) to a grid copy.
function applyPlacement(puzzle, grid, branch, placement) {
  const g = grid.slice();
  const { width: W, height: H } = puzzle;
  if (branch.isRow) {
    for (let x = 0; x < W; x++) g[branch.index * W + x] = placement[x];
  } else {
    for (let y = 0; y < H; y++) g[y * W + branch.index] = placement[y];
  }
  return g;
}

// ---------------------------------------------------------------------------
// Depth-first search with limited probing at every node and placement
// branching. budget is { units } shared across the whole set; the search
// stops (returns null) when it runs out.
// ---------------------------------------------------------------------------

function search(puzzle, grid, budget) {
  const frames = [{ grid, options: null, next: 0, state: 0 }];
  while (frames.length > 0) {
    const frame = frames[frames.length - 1];
    if (frame.state === 0) {
      // First visit: probe this node.
      const r = probe(puzzle, frame.grid, { units: budget.units });
      budget.units -= r.work;
      if (r.status === 'solved') return frame.grid;
      if (r.status === 'contradiction' || budget.units <= 0) {
        frames.pop();
        continue;
      }
      const branch = branchLine(puzzle, frame.grid, budget);
      if (branch !== null) {
        frame.options = branch.placements.map((p) => ({ kind: 'line', branch, placement: p }));
      } else {
        const line = mostConstrainedLine(puzzle, frame.grid);
        if (line === null) {
          frames.pop();
          continue;
        }
        const cell = line.cells[0];
        frame.options = [
          { kind: 'cell', cell, value: FILLED },
          { kind: 'cell', cell, value: EMPTY },
        ];
      }
      frame.state = 1;
      frame.next = 0;
    }
    if (frame.next >= frame.options.length) {
      frames.pop();
      continue;
    }
    const opt = frame.options[frame.next++];
    let next;
    if (opt.kind === 'line') {
      next = applyPlacement(puzzle, frame.grid, opt.branch, opt.placement);
    } else {
      next = frame.grid.slice();
      next[opt.cell] = opt.value;
    }
    frames.push({ grid: next, options: null, next: 0, state: 0 });
  }
  return null;
}

// ---------------------------------------------------------------------------
// Solve one puzzle within a unit cap. Returns the grid, whether it was
// solved, and the units spent.
// ---------------------------------------------------------------------------

function solvePuzzle(puzzle, cap) {
  const budget = { units: cap };
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const solved = search(puzzle, grid, budget);
  return { grid: solved !== null ? solved : grid, solved: solved !== null, used: cap - budget.units };
}

function gridText(puzzle, grid) {
  const { width, height } = puzzle;
  const lines = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Main: one run over the whole set, deterministic work budget shared.
// Puzzles are solved smallest first so easy points are banked before the
// big grids spend the shared budget.
// ---------------------------------------------------------------------------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Total deterministic budget for the set (counts line solves, never wall
// time). Per-puzzle caps by size keep one hard puzzle from eating the whole
// budget and the run from passing the 60 s wall: small puzzles need only a
// few thousand units, a 40-50 puzzle about 76k on the practice set, and the
// 60-70 puzzles are capped at 75k each because placement branching still
// cannot finish the hardest ones within any budget that fits the wall, and
// the scored set is a new draw on a possibly slower sandbox, so the run
// keeps about half the wall in reserve. Whole-set cost on the practice set
// is about 390k units / ~24 s. Unsolved puzzles still get a valid-format
// partial grid, so the entry stays "passed".
const TOTAL_BUDGET = 450000;
let remaining = TOTAL_BUDGET;
const tierCap = (p) => {
  const area = p.width * p.height;
  if (area <= 900) return 25000;
  if (area <= 2500) return 180000;
  return 75000;
};

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({
  id,
  puzzle: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
}));
puzzles.sort((a, b) => (a.puzzle.width * a.puzzle.height) - (b.puzzle.width * b.puzzle.height));

for (const { id, puzzle } of puzzles) {
  const cap = Math.min(tierCap(puzzle), Math.max(remaining, 0));
  const { grid, used } = solvePuzzle(puzzle, cap);
  remaining -= used;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
