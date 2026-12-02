// Nonogram solver: exact DP line solving to a fixed point, placement probing
// on the sparsest line (every consistent placement tried, survivors
// intersected), then depth-first search branching over the surviving
// placements. Work is budgeted in line solves, never the wall clock, so two
// runs write identical bytes.
//
// Input: /input/<id>/puzzle.txt  ("W H", H row clues, W column clues; "0" = empty)
// Output: /output/<id>/solution.txt  ('#' filled, '.' empty, one line a row)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
const DEBUG = process.env.MAKEFUN_DEBUG === '1';

// ---------------------------------------------------------------- line solver
// Scratch buffers reused across solveLine calls (single-threaded, sequential).
const MAXL = 80;
const MAXK = 48;
const scratch = {
  emptyBefore: new Int32Array(MAXL + 1),
  filledBefore: new Int32Array(MAXL + 1),
  fwd: new Uint8Array((MAXK + 1) * (MAXL + 1)),
  bwd: new Uint8Array((MAXK + 1) * (MAXL + 2)),
  canEmpty: new Uint8Array(MAXL),
  fillMark: new Int32Array(MAXL + 1),
  rowBuf: new Int8Array(MAXL),
  rowOut: new Int8Array(MAXL),
  colBuf: new Int8Array(MAXL),
  colOut: new Int8Array(MAXL),
};

// solveLine(line, clue, out): every placement of the blocks consistent with
// the known cells is weighed; cells all placements agree on are written to
// out. Returns false when no placement fits (contradiction).
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const { emptyBefore, filledBefore, fwd, bwd, canEmpty, fillMark } = scratch;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  // Prefix sums are read inline below (no closure calls in the hot loops).
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;

  // fwd[j*(L+1)+i]: blocks 0..j-1 fit inside [0, i).
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) fwd[i] = filledBefore[i] === 0 ? 1 : 0;
  // Sentinel slots the DP reads but never writes (shared scratch keeps stale
  // values): j blocks cannot fit in 0 cells.
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;

  // bwd[j*(L+2)+i]: blocks j..k-1 fit inside [i, L).
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = filledBefore[L] - filledBefore[i] === 0 ? 1 : 0;
  // Sentinels: blocks j..k-1 cannot fit in the empty ranges [L, L) / [L+1, L).
  for (let j = 0; j < k; j++) { bwd[j * W2 + L] = 0; bwd[j * W2 + L + 1] = 0; }
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  for (let c = 0; c < L; c++) {
    canEmpty[c] = 0;
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canEmpty[c] = 1; break; }
    }
  }
  for (let c = 0; c <= L; c++) fillMark[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1
        : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1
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

// ---------------------------------------------------------------- propagation
// Propagate line solving to a fixed point. grid is changed in place.
// dirtyRows/dirtyCols are consumed (cleared as lines are solved).
// Returns 'solved' | 'stuck' | 'contradiction' | 'over' (work budget spent).
function propagate(p, grid, ctx, dirtyRows, dirtyCols) {
  const { width: W, height: H, rows, cols } = p;
  const { rowBuf, rowOut, colBuf, colOut } = scratch;
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!dirtyRows[y]) continue;
      dirtyRows[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++ctx.work > ctx.limit) return 'over';
      if (!solveLine(rowBuf.subarray(0, W), rows[y], rowOut.subarray(0, W))) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          dirtyCols[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!dirtyCols[x]) continue;
      dirtyCols[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++ctx.work > ctx.limit) return 'over';
      if (!solveLine(colBuf.subarray(0, H), cols[x], colOut.subarray(0, H))) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          dirtyRows[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(p, grid) ? 'solved' : 'contradiction';
}

function allDirty(p) {
  return [new Uint8Array(p.height).fill(1), new Uint8Array(p.width).fill(1)];
}

// Dirty flags for "line was just set": the line itself plus every line
// crossing it. `line` is {isRow, index}.
function dirtyForLine(p, line) {
  const dr = new Uint8Array(p.height);
  const dc = new Uint8Array(p.width);
  if (line.isRow) {
    dr[line.index] = 1;
    dc.fill(1);
  } else {
    dc[line.index] = 1;
    dr.fill(1);
  }
  return [dr, dc];
}

function verify(p, grid) {
  const { width: W, height: H, rows, cols } = p;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const lineClue = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

// ------------------------------------------------------------------- probing
// Trial: set one cell, propagate on a copy with only its row and column
// dirty, so the trial is incremental. Returns the status + the grid.
function trialCell(p, grid, cell, value, ctx) {
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(p.height);
  const dc = new Uint8Array(p.width);
  dr[(cell / p.width) | 0] = 1;
  dc[cell % p.width] = 1;
  const status = propagate(p, g, ctx, dr, dc);
  return { grid: g, status };
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Cell probing: try every unknown cell both ways; a value that contradicts
// is ruled out, cells both trials agree on are set. Passes repeat while
// they move a lot; a pass that barely moves anything stops the probing
// (some puzzles do not yield to it at all).
function probeCells(p, grid, ctx) {
  let status = propagate(p, grid, ctx, ...allDirty(p));
  if (status !== 'stuck') return status;
  // Passes repeat while they move cells; a pass that settles under 2% of
  // the unknowns is not paying for itself, so probing stops there.
  for (let pass = 0; ; pass++) {
    const before = countUnknown(grid);
    let moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (ctx.work > ctx.limit) return 'over';
      const a = trialCell(p, grid, cell, FILLED, ctx);
      if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
      const b = trialCell(p, grid, cell, EMPTY, ctx);
      if (ctx.work > ctx.limit) return 'over';
      if (b.status === 'solved' && a.status === 'contradiction') { grid.set(b.grid); return 'solved'; }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') { grid.set(b.grid); changed = true; }
      else if (b.status === 'contradiction') { grid.set(a.grid); changed = true; }
      else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
      }
      if (changed) {
        moved = true;
        status = propagate(p, grid, ctx, ...allDirty(p));
        if (status !== 'stuck') return status;
      }
    }
    const after = countUnknown(grid);
    if (!moved) break;
    // A pass that settles under 2% of the unknowns is not paying for itself.
    if (before - after < Math.max(4, before * 0.02)) break;
  }
  return 'stuck';
}

// ------------------------------------------------------------- line placements
// Enumerate placements of `clue` on `line` consistent with known cells,
// up to cap+1 of them. Each placement is an Int8Array of FILLED/EMPTY.
function placements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const out = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const suffixMin = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) {
    suffixMin[j] = clue[j] + (j === k - 1 ? 0 : 1 + suffixMin[j + 1]);
  }
  const rec = (j, pos) => {
    if (out.length > cap) return;
    if (j === k) {
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    const lastStart = L - suffixMin[j];
    for (let s = pos; s <= lastStart; s++) {
      if (s > pos && line[s - 1] === FILLED) break;
      let bad = false;
      for (let i = pos; i < s; i++) if (line[i] === FILLED) { bad = true; break; }
      if (bad) break;
      for (let i = s; i < s + len; i++) if (line[i] === EMPTY) { bad = true; break; }
      if (bad) continue;
      if (s + len < L && line[s + len] === FILLED) continue;
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      rec(j + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      if (out.length > cap) return;
      if (line[s] === FILLED) break; // a filled cell must be covered by this block
    }
  };
  rec(0, 0);
  return out;
}

function getLine(p, grid, line) {
  const { width: W } = p;
  if (line.isRow) return grid.subarray(line.index * W, (line.index + 1) * W);
  return Int8Array.from({ length: p.height }, (_, y) => grid[y * W + line.index]);
}

function setLine(grid, p, line, place) {
  const { width: W } = p;
  if (line.isRow) {
    for (let x = 0; x < W; x++) grid[line.index * W + x] = place[x];
  } else {
    for (let y = 0; y < p.height; y++) grid[y * W + line.index] = place[y];
  }
}

function unknownCount(p, grid, isRow, index) {
  const { width: W } = p;
  let n = 0;
  if (isRow) {
    for (let x = 0; x < W; x++) if (grid[index * W + x] === UNKNOWN) n++;
  } else {
    for (let y = 0; y < p.height; y++) if (grid[y * W + index] === UNKNOWN) n++;
  }
  return n;
}

// ---------------------------------------------------------------------- settle
// Propagate, then placement-probe the sparsest usable line until nothing
// moves. Returns {status} or, when stuck, {status:'stuck', branch:{line, grids}}
// where grids are the surviving propagated placements to branch over
// (null when no line had few enough placements: branch on one cell instead).
const PROBE_CAP = 24;

function settle(p, grid, ctx, dr, dc) {
  for (;;) {
    const st = propagate(p, grid, ctx, dr, dc);
    if (st !== 'stuck') return { status: st };
    // Candidate lines, fewest unknowns first.
    const cands = [];
    for (let y = 0; y < p.height; y++) {
      const n = unknownCount(p, grid, true, y);
      if (n > 0) cands.push({ isRow: true, index: y, n });
    }
    for (let x = 0; x < p.width; x++) {
      const n = unknownCount(p, grid, false, x);
      if (n > 0) cands.push({ isRow: false, index: x, n });
    }
    cands.sort((a, b) => a.n - b.n);
    let branchCell = -1;
    for (const line of cands.slice(0, 3)) {
      const clue = line.isRow ? p.rows[line.index] : p.cols[line.index];
      const opts = placements(getLine(p, grid, line), clue, PROBE_CAP);
      // A truncated list (more placements than the cap) is NOT the whole
      // list: probing on it would be unsound. Skip the line.
      if (opts.length > PROBE_CAP) continue;
      if (opts.length < 2) continue; // 0/1: propagation already settled it
      const survivors = [];
      let over = false;
      for (const place of opts) {
        const g = grid.slice();
        setLine(g, p, line, place);
        const [sdr, sdc] = dirtyForLine(p, line);
        const s = propagate(p, g, ctx, sdr, sdc);
        if (s === 'over') { over = true; break; }
        if (s === 'solved') { grid.set(g); return { status: 'solved' }; }
        if (s === 'stuck') survivors.push(g);
      }
      if (over) return { status: 'over' };
      if (survivors.length === 0) return { status: 'contradiction' };
      if (survivors.length === 1) {
        grid.set(survivors[0]);
        [dr, dc] = allDirty(p);
        branchCell = -2; // made progress; settle again
        break;
      }
      // Intersect survivors: cells they all agree on are forced.
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const v = survivors[0][i];
        if (v === UNKNOWN) continue;
        let all = true;
        for (let s2 = 1; s2 < survivors.length; s2++) {
          if (survivors[s2][i] !== v) { all = false; break; }
        }
        if (all) { grid[i] = v; changed = true; }
      }
      if (changed) {
        [dr, dc] = allDirty(p);
        branchCell = -2;
        break;
      }
      // No progress from this line: branch on its first unknown cell.
      const { width: W } = p;
      if (line.isRow) {
        for (let x = 0; x < W; x++) {
          if (grid[line.index * W + x] === UNKNOWN) { branchCell = line.index * W + x; break; }
        }
      } else {
        for (let y = 0; y < p.height; y++) {
          if (grid[y * W + line.index] === UNKNOWN) { branchCell = y * W + line.index; break; }
        }
      }
      break;
    }
    if (branchCell === -2) continue;
    if (branchCell >= 0) return { status: 'stuck', branch: { cell: branchCell } };
    // No line had 2..PROBE_CAP placements: branch on one cell of the
    // sparsest line.
    const line = cands[0];
    const { width: W } = p;
    if (line.isRow) {
      for (let x = 0; x < W; x++) {
        if (grid[line.index * W + x] === UNKNOWN) { branchCell = line.index * W + x; break; }
      }
    } else {
      for (let y = 0; y < p.height; y++) {
        if (grid[y * W + line.index] === UNKNOWN) { branchCell = y * W + line.index; break; }
      }
    }
    return { status: 'stuck', branch: { cell: branchCell } };
  }
}

// ---------------------------------------------------------------------- search
// Depth-first search: cell-probe at the root, then settle (propagate +
// placement-probe) at every node, then branch on a single cell of the
// sparsest line, filled first.
function search(p, grid, ctx, depth, dr, dc) {
  if (depth === 0) {
    const ps = probeCells(p, grid, ctx);
    if (ps === 'solved') return 'solved';
    if (ps !== 'stuck') return ps; // contradiction | over
    [dr, dc] = allDirty(p);
  }
  const r = settle(p, grid, ctx, dr, dc);
  if (r.status === 'solved') return 'solved';
  if (r.status !== 'stuck') return r.status;
  const { width: W } = p;
  const cell = r.branch.cell;
  for (const v of [FILLED, EMPTY]) {
    if (ctx.work > ctx.limit) return 'over';
    const g = grid.slice();
    g[cell] = v;
    const [sdr, sdc] = [new Uint8Array(p.height), new Uint8Array(p.width)];
    sdr[(cell / W) | 0] = 1;
    sdc[cell % W] = 1;
    const res = search(p, g, ctx, depth + 1, sdr, sdc);
    if (res === 'solved') { grid.set(g); return 'solved'; }
    if (res === 'over') return 'over';
  }
  return 'contradiction';
}

// ------------------------------------------------------------------------ main
function parsePuzzle(text) {
  const lines = text.split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clueOf = (s) => {
    const t = (s ?? '').trim();
    if (t === '0' || t === '') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clueOf(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clueOf(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let s = '';
    for (let x = 0; x < p.width; x++) s += grid[y * p.width + x] === FILLED ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work budget in line solves for the whole set. Shares are fixed per puzzle
// (proportional to cells, floored and capped) so a hard early puzzle cannot
// starve the later ones. Puzzles run in id order (small first).
const TOTAL_WORK = 1200000;
const TOTAL_CELLS = 22903; // sum of cells over a 10-instance set, approx.
let workLeft = TOTAL_WORK;

for (const id of readdirSync(I).sort()) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = new Int8Array(p.width * p.height); // all UNKNOWN
  const cells = p.width * p.height;
  const share = Math.min(
    workLeft,
    Math.min(120000, Math.max(20000, Math.floor(TOTAL_WORK * cells / TOTAL_CELLS))),
  );
  const ctx = { work: 0, limit: share };
  const status = search(p, grid, ctx, 0, ...allDirty(p));
  workLeft -= ctx.work;
  if (DEBUG) {
    process.stderr.write(`${id} ${p.width}x${p.height} ${status} work=${ctx.work}\n`);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, grid), 'utf8');
}
