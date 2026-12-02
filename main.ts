// Nonogram solver — written from scratch for the make.fun bounty
// nonogram-solver-01-run-20261202.
//
// Approach (my own implementation of the classic propagation + probing +
// backtracking design):
//   * Every row/column is solved exactly with a forward/backward dynamic
//     program over its clues: a cell is forced when it takes the same value
//     in every placement of the line that is consistent with the cells
//     already known. This is exactly as strong as enumerating all
//     placements, but runs in O(n * k) instead of exploding.
//   * Propagation runs that line solver to a fixed point over a queue of
//     changed lines.
//   * Probing enumerates every placement of a line and tries each one: a
//     placement that makes the puzzle contradictory is discarded, and
//     cells that agree across all surviving placements are forced.
//     Branching on one cell is too weak when a line has a lot of slack,
//     so probing and search branch on whole line placements instead.
//   * Backtracking branches on the placements of the line with the fewest
//     placements (at least two), with full propagation at every node; it
//     falls back to single-cell branching when no line is enumerable.
//   * Work is counted in line-solves (never wall-clock time), so two runs
//     produce byte-identical output. A per-instance work budget, sized by
//     puzzle area, guarantees the program always finishes and always writes
//     a well-formed grid for every instance, even if the search runs out.
//
// Only Node built-ins are used. Plain JavaScript, no TypeScript annotations.

'use strict';

const fs = require('node:fs');
const path = require('node:path');

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---- work budget (counted in line-solves, deterministic) ----
const TOTAL_WORK = 250000;      // line-solves shared by the whole set
const MIN_INSTANCE_WORK = 8000; // floor so no instance starves
const PROBE_FRACTION = 0.4;     // share of an instance budget for probing
const PROBE_LINE_CAP = 400;     // max line-solves spent inside one probe
const PROBES_PER_ROUND = 800;   // max probes in one probing round
const PLACEMENT_CAP = 300;      // max placements enumerated per line (else skip)
const PLACEMENT_ENUM_STEPS = 60000; // safety cap on enumeration steps per line
const MAX_DFS_NODES = 200000;
const MAX_DFS_DEPTH = 1500;

let work = 0;                   // global line-solve counter
let hardCap = Infinity;         // absolute work cap of the current instance

const CONTRADICTION = { kind: 'contradiction' };
const BUDGET_OUT = { kind: 'budget' };
const PROBE_ABORT = { kind: 'probe-abort' };

// Solve a single line exactly.
// `line`: array-like of length n, values UNKNOWN/FILLED/EMPTY.
// `clues`: array of block lengths ([] means the line must be all empty).
// `scratch`: reusable typed arrays (fwd, bwd, bad, canFill, forced).
// Returns an array of [index, value] forced cells, or null when no placement
// of the clues is consistent with the known cells.
function solveLine(line, clues, scratch) {
  work++;
  if (work >= hardCap) throw BUDGET_OUT;

  const n = line.length;
  const k = clues.length;
  const stride = k + 1;
  const fwd = scratch.fwd;
  const bwd = scratch.bwd;
  const bad = scratch.bad;
  const canFill = scratch.canFill;
  const forced = scratch.forced;
  forced.length = 0;

  // Fast path: a fully known line is checked by a direct scan of its runs.
  let hasUnknown = false;
  for (let i = 0; i < n; i++) {
    if (line[i] === UNKNOWN) { hasUnknown = true; break; }
  }
  if (!hasUnknown) {
    let bi = 0;
    let run = 0;
    for (let i = 0; i <= n; i++) {
      if (i < n && line[i] === FILLED) {
        run++;
      } else if (run > 0) {
        if (bi >= k || clues[bi] !== run) return null;
        bi++;
        run = 0;
      }
    }
    return bi === k ? forced : null;
  }

  // bad[i] = number of cells among line[0..i-1] that cannot be filled.
  bad[0] = 0;
  for (let i = 0; i < n; i++) bad[i + 1] = bad[i] + (line[i] === EMPTY ? 1 : 0);

  // fwd[i][b]: the first i cells can hold the first b blocks. A state is
  // reached either by leaving cell i-1 empty, or by placing block b-1 so it
  // ends at i-2 with its mandatory separator at i-1 (or, for the last
  // block, by ending exactly at i-1). Every path through this table is one
  // valid placement and every valid placement is one path.
  fwd.fill(0, 0, (n + 1) * stride);
  fwd[0] = 1;
  for (let i = 0; i <= n; i++) {
    const base = i * stride;
    for (let b = 0; b <= k; b++) {
      if (!fwd[base + b]) continue;
      if (i < n && line[i] !== FILLED) fwd[(i + 1) * stride + b] = 1;
      if (b < k) {
        const len = clues[b];
        if (i + len <= n && bad[i + len] - bad[i] === 0) {
          if (b + 1 === k) {
            fwd[(i + len) * stride + b + 1] = 1;
          } else if (i + len < n && line[i + len] !== FILLED) {
            fwd[(i + len + 1) * stride + b + 1] = 1;
          }
        }
      }
    }
  }
  if (!fwd[n * stride + k]) return null;

  // bwd[i][b]: cells i..n-1 can hold blocks b..k-1.
  bwd.fill(0, 0, (n + 1) * stride);
  bwd[n * stride + k] = 1;
  for (let i = n; i >= 0; i--) {
    const base = i * stride;
    for (let b = k; b >= 0; b--) {
      let v = 0;
      if (i < n && line[i] !== FILLED && bwd[(i + 1) * stride + b]) v = 1;
      if (!v && b < k) {
        const len = clues[b];
        if (i + len <= n && bad[i + len] - bad[i] === 0) {
          if (b + 1 === k) {
            if (bwd[(i + len) * stride + b + 1]) v = 1;
          } else if (i + len < n && line[i + len] !== FILLED) {
            if (bwd[(i + len + 1) * stride + b + 1]) v = 1;
          }
        }
      }
      if (v) bwd[base + b] = 1;
    }
  }

  // A cell can be filled iff some block covers it in a placement that fits
  // between a valid prefix and a valid suffix.
  canFill.fill(0, 0, n);
  for (let b = 0; b < k; b++) {
    const len = clues[b];
    for (let s = 0; s + len <= n; s++) {
      if (bad[s + len] - bad[s] !== 0) continue;
      if (!fwd[s * stride + b]) continue;
      const e = s + len - 1;
      let ok = false;
      if (b + 1 === k) {
        ok = !!bwd[(e + 1) * stride + k];
      } else if (e + 1 < n && line[e + 1] !== FILLED) {
        ok = !!bwd[(e + 2) * stride + b + 1];
      }
      if (!ok) continue;
      for (let p = s; p <= e; p++) canFill[p] = 1;
    }
  }

  // A cell can be empty iff some split puts b blocks before it and the rest
  // after it. Two shapes are possible for the b blocks before cell p:
  //   (a) fwd[p][b] — all b blocks fit in the first p cells, so cell p is
  //       a free gap after them;
  //   (b) the last of those b blocks ends exactly at p-1: its length is
  //       len = clues[b-1], it covers cells p-len..p-1 (none EMPTY), and
  //       the other b-1 blocks fit in the cells before it, fwd[p-len][b-1].
  //       That is sound because fwd[p-len][b-1] with b-1 < k means each of
  //       those b-1 blocks was followed by its separator inside the
  //       prefix, so the last of them ends at or before (p-len)-2 and cell
  //       p-len-1 is free as the separator before the final block; cell p
  //       itself is empty as the separator after it. Together with
  //       bwd[p+1][b] this gives one whole valid placement with p empty.
  //       It is complete because in any placement with p empty, the last
  //       block before p ends at <= p-2 (caught by (a)) or exactly at
  //       p-1 (caught by (b)); b = 0 is caught by (a).
  // NOTE: do NOT use fwd[p+1][b] here. That table also covers placements
  // where the last block ends exactly AT p — i.e. the block covers cell p
  // itself — so it wrongly claims p can be empty and leaves cells that
  // are forced FILLED unforced, weakening propagation badly.
  for (let p = 0; p < n; p++) {
    let canE = false;
    if (line[p] !== FILLED) {
      for (let b = 0; b <= k; b++) {
        let before = false;
        if (fwd[p * stride + b]) before = true;
        else if (b >= 1) {
          const len = clues[b - 1];
          if (p - len >= 0 && bad[p] - bad[p - len] === 0 && fwd[(p - len) * stride + (b - 1)]) before = true;
        }
        if (before && bwd[(p + 1) * stride + b]) { canE = true; break; }
      }
    }
    const canF = canFill[p] === 1;
    if (!canE && !canF) return null;
    if (canF && !canE) forced.push([p, FILLED]);
    else if (canE && !canF) forced.push([p, EMPTY]);
  }
  return forced;
}

// Enumerate every placement of `clues` on `line` that agrees with the
// cells already known (a FILLED cell must be covered by a block, an EMPTY
// cell must not be). A placement is the array of block start positions.
// Returns null when more than `cap` placements exist (enumeration stops
// as soon as the cap is exceeded) or when the enumeration itself needs
// more than PLACEMENT_ENUM_STEPS steps, so callers can skip lines whose
// placement set is too big to branch on. Enumeration order is fixed
// (blocks left to right, starts ascending), so results are deterministic.
function placementsOf(line, clues, cap) {
  const n = line.length;
  const k = clues.length;
  const out = [];
  const starts = new Array(k);
  let steps = 0;
  let aborted = false;
  const rec = (b, pos) => {
    if (aborted || out.length > cap) return;
    if (b === k) {
      for (let i = pos; i < n; i++) if (line[i] === FILLED) return;
      out.push(starts.slice());
      return;
    }
    const len = clues[b];
    let rem = 0;
    for (let j = b + 1; j < k; j++) rem += clues[j] + 1;
    const maxStart = n - len - rem;
    for (let s = pos; s <= maxStart; s++) {
      steps++;
      if (steps > PLACEMENT_ENUM_STEPS) { aborted = true; return; }
      if (out.length > cap) return;
      let ok = true;
      for (let p = s; p < s + len; p++) {
        if (line[p] === EMPTY) { ok = false; break; }
      }
      if (!ok) continue;
      // Cells before the block must hold no FILLED cell; once a start
      // passes a FILLED cell, no later start can cover it, so stop.
      let gapOk = true;
      for (let p = pos; p < s; p++) {
        if (line[p] === FILLED) { gapOk = false; break; }
      }
      if (!gapOk) break;
      // The mandatory separator after a non-last block must not be FILLED.
      if (b + 1 < k && line[s + len] === FILLED) continue;
      starts[b] = s;
      rec(b + 1, b + 1 === k ? s + len : s + len + 1);
    }
  };
  rec(0, 0);
  if (aborted || out.length > cap) return null;
  return out;
}

// True when placement `starts` (with `clues`) fills cell `p`.
function cellFilled(starts, clues, p) {
  for (let b = 0; b < clues.length; b++) {
    if (p >= starts[b] && p < starts[b] + clues[b]) return true;
  }
  return false;
}

class Nonogram {
  constructor(W, H, rowClues, colClues) {
    this.W = W;
    this.H = H;
    this.rowClues = rowClues;
    this.colClues = colClues;
    this.grid = new Int8Array(W * H);
    this.budget = TOTAL_WORK;
    this.probeLimit = 0;
    this.nodes = 0;

    const maxN = Math.max(W, H);
    let maxK = 0;
    for (const c of rowClues) if (c.length > maxK) maxK = c.length;
    for (const c of colClues) if (c.length > maxK) maxK = c.length;
    const cells = (maxN + 1) * (maxK + 1);
    this.scratch = {
      fwd: new Uint8Array(cells),
      bwd: new Uint8Array(cells),
      bad: new Uint8Array(maxN + 1),
      canFill: new Uint8Array(maxN),
      forced: [],
      line: new Int8Array(maxN),
    };
    // Slack per line: cells left over after the blocks and their separators.
    this.rowSlack = rowClues.map((c) => this.slackOf(W, c));
    this.colSlack = colClues.map((c) => this.slackOf(H, c));
    this.allLines = [];
    for (let i = 0; i < H + W; i++) this.allLines.push(i);
    this.stamps = new Int32Array(H + W);
    this.stampCounter = 0;
    this.stack = [];
  }

  slackOf(n, clues) {
    let sum = 0;
    for (const v of clues) sum += v;
    return n - sum - Math.max(0, clues.length - 1);
  }

  lineUnknowns(grid, id) {
    const W = this.W, H = this.H;
    let u = 0;
    if (id < H) {
      const base = id * W;
      for (let c = 0; c < W; c++) if (grid[base + c] === UNKNOWN) u++;
    } else {
      const c = id - H;
      for (let r = 0; r < H; r++) if (grid[r * W + c] === UNKNOWN) u++;
    }
    return u;
  }

  isComplete(grid) {
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
    return true;
  }

  // Propagate the line solver to a fixed point, starting from `seeds`
  // (line ids: rows 0..H-1, columns H..H+W-1). Throws CONTRADICTION when a
  // line has no consistent placement, BUDGET_OUT when the instance budget
  // is spent, PROBE_ABORT when the optional per-probe cap `cap` is hit.
  propagate(grid, seeds, cap) {
    const W = this.W, H = this.H;
    const stamp = ++this.stampCounter;
    const st = this.stamps;
    const stack = this.stack;
    stack.length = 0;
    const push = (id) => {
      if (st[id] !== stamp) { st[id] = stamp; stack.push(id); }
    };
    for (let i = 0; i < seeds.length; i++) push(seeds[i]);
    const scratch = this.scratch;
    const line = scratch.line;
    while (stack.length > 0) {
      const id = stack.pop();
      let forced;
      if (id < H) {
        const r = id;
        const base = r * W;
        for (let c = 0; c < W; c++) line[c] = grid[base + c];
        forced = solveLine(line.subarray(0, W), this.rowClues[r], scratch);
        if (forced === null) throw CONTRADICTION;
        for (let i = 0; i < forced.length; i++) {
          const c = forced[i][0];
          if (grid[base + c] === UNKNOWN) {
            grid[base + c] = forced[i][1];
            push(H + c);
          }
        }
      } else {
        const c = id - H;
        for (let r = 0; r < H; r++) line[r] = grid[r * W + c];
        forced = solveLine(line.subarray(0, H), this.colClues[c], scratch);
        if (forced === null) throw CONTRADICTION;
        for (let i = 0; i < forced.length; i++) {
          const r = forced[i][0];
          if (grid[r * W + c] === UNKNOWN) {
            grid[r * W + c] = forced[i][1];
            push(r);
          }
        }
      }
      if (cap !== undefined && work >= cap) throw PROBE_ABORT;
      if (work >= hardCap) throw BUDGET_OUT;
    }
  }

  // Lines with unknown cells, most constrained first.
  lineOrder(grid) {
    const H = this.H, W = this.W;
    const order = [];
    for (let r = 0; r < H; r++) {
      const u = this.lineUnknowns(grid, r);
      if (u > 0) order.push({ id: r, u, s: this.rowSlack[r] });
    }
    for (let c = 0; c < W; c++) {
      const u = this.lineUnknowns(grid, H + c);
      if (u > 0) order.push({ id: H + c, u, s: this.colSlack[c] });
    }
    order.sort((a, b) => (a.u - b.u) || (a.s - b.s));
    return order;
  }

  unknownCellsOfLine(grid, id) {
    const W = this.W, H = this.H;
    const cells = [];
    if (id < H) {
      const base = id * W;
      for (let c = 0; c < W; c++) if (grid[base + c] === UNKNOWN) cells.push([id, c]);
    } else {
      const c = id - H;
      for (let r = 0; r < H; r++) if (grid[r * W + c] === UNKNOWN) cells.push([r, c]);
    }
    return cells;
  }

  // Clues of line `id` (rows 0..H-1, columns H..H+W-1).
  lineClues(id) {
    return id < this.H ? this.rowClues[id] : this.colClues[id - this.H];
  }

  // Copy line `id` into a plain array.
  getLine(grid, id) {
    const W = this.W, H = this.H;
    const n = id < H ? W : H;
    const line = new Array(n);
    if (id < H) {
      const base = id * W;
      for (let c = 0; c < W; c++) line[c] = grid[base + c];
    } else {
      const c = id - H;
      for (let r = 0; r < H; r++) line[r] = grid[r * W + c];
    }
    return line;
  }

  // Set one cell of line `id` at position `p`.
  setLineCell(grid, id, p, v) {
    if (id < this.H) grid[id * this.W + p] = v;
    else grid[p * this.W + (id - this.H)] = v;
  }

  // Apply a placement (block start positions) to line `id` of `grid`:
  // block cells become FILLED, the rest of the line becomes EMPTY.
  // Returns the positions that changed, or null if the placement
  // contradicts a known cell (defensive; enumeration already guarantees
  // consistency, and callers only pass trial copies, so a partial
  // application is harmless).
  applyPlacement(grid, id, starts, clues) {
    const W = this.W, H = this.H;
    const n = id < H ? W : H;
    const filled = new Uint8Array(n);
    for (let b = 0; b < clues.length; b++) {
      const s = starts[b];
      for (let p = s; p < s + clues[b]; p++) filled[p] = 1;
    }
    const changed = [];
    if (id < H) {
      const base = id * W;
      for (let p = 0; p < n; p++) {
        const v = filled[p] ? FILLED : EMPTY;
        const cur = grid[base + p];
        if (cur === UNKNOWN) { grid[base + p] = v; changed.push(p); }
        else if (cur !== v) return null;
      }
    } else {
      const c = id - H;
      for (let p = 0; p < n; p++) {
        const v = filled[p] ? FILLED : EMPTY;
        const cur = grid[p * W + c];
        if (cur === UNKNOWN) { grid[p * W + c] = v; changed.push(p); }
        else if (cur !== v) return null;
      }
    }
    return changed;
  }

  // Seeds for propagation after cells of line `id` were set directly:
  // the line itself plus the crossing line of each changed position.
  seedsFor(id, positions) {
    const seeds = [id];
    if (id < this.H) {
      for (let i = 0; i < positions.length; i++) seeds.push(this.H + positions[i]);
    } else {
      for (let i = 0; i < positions.length; i++) seeds.push(positions[i]);
    }
    return seeds;
  }

  // One probing round: for each line whose placements can be enumerated,
  // try every placement on a trial grid. A placement that contradicts is
  // discarded (a placement that merely exceeds its propagation cap is
  // kept as a survivor, so forcing stays sound); cells that agree across
  // all surviving placements are forced. Returns 'solved', 'progress'
  // (cells forced), 'stalled' (nothing learned) or 'budget' (probing
  // budget spent).
  probeRound(grid) {
    const order = this.lineOrder(grid);
    let probes = 0;
    for (let i = 0; i < order.length; i++) {
      if (work >= this.probeLimit) return 'budget';
      const id = order[i].id;
      if (this.lineUnknowns(grid, id) === 0) continue;
      const clues = this.lineClues(id);
      const line = this.getLine(grid, id);
      const placements = placementsOf(line, clues, PLACEMENT_CAP);
      if (placements === null) continue;
      if (placements.length === 0) throw CONTRADICTION;
      const survivors = [];
      for (let j = 0; j < placements.length; j++) {
        if (work >= this.probeLimit) return 'budget';
        if (probes >= PROBES_PER_ROUND) return 'budget';
        probes++;
        const trial = grid.slice();
        const changed = this.applyPlacement(trial, id, placements[j], clues);
        if (changed === null) continue;
        try {
          this.propagate(trial, this.seedsFor(id, changed), work + PROBE_LINE_CAP);
        } catch (e) {
          if (e === CONTRADICTION) continue;
          if (e === PROBE_ABORT) { survivors.push(placements[j]); continue; }
          throw e;
        }
        if (this.isComplete(trial)) {
          grid.set(trial);
          return 'solved';
        }
        survivors.push(placements[j]);
      }
      if (survivors.length === 0) throw CONTRADICTION;
      const forcedPos = [];
      for (let p = 0; p < line.length; p++) {
        if (line[p] !== UNKNOWN) continue;
        let allFill = true;
        let allEmpty = true;
        for (let s = 0; s < survivors.length; s++) {
          if (cellFilled(survivors[s], clues, p)) allEmpty = false;
          else allFill = false;
          if (!allFill && !allEmpty) break;
        }
        if (allFill || allEmpty) {
          this.setLineCell(grid, id, p, allFill ? FILLED : EMPTY);
          forcedPos.push(p);
        }
      }
      if (forcedPos.length > 0) {
        this.propagate(grid, this.seedsFor(id, forcedPos));
        return 'progress';
      }
    }
    return 'stalled';
  }

  // Pick a branching cell: first unknown cell of the most constrained
  // line, preferring one whose crossing line is also constrained.
  pickBranchCell(grid) {
    const order = this.lineOrder(grid);
    if (!order.length) return null;
    const cells = this.unknownCellsOfLine(grid, order[0].id);
    let best = cells[0];
    let bestCross = Infinity;
    for (let i = 0; i < cells.length; i++) {
      const r = cells[i][0];
      const c = cells[i][1];
      const cross = order[0].id < this.H ? this.H + c : r;
      const u = this.lineUnknowns(grid, cross);
      if (u < bestCross) { bestCross = u; best = cells[i]; }
    }
    return best;
  }

  // Pick the line with the fewest placements (at least two) for
  // row-based branching. Returns { id, placements, clues } or null when
  // no line has an enumerable placement set.
  pickBranchLine(grid) {
    const order = this.lineOrder(grid);
    let best = null;
    for (let i = 0; i < order.length; i++) {
      const id = order[i].id;
      const line = this.getLine(grid, id);
      const clues = this.lineClues(id);
      const placements = placementsOf(line, clues, PLACEMENT_CAP);
      if (placements === null || placements.length < 2) continue;
      if (best === null || placements.length < best.placements.length) {
        best = { id, placements, clues };
      }
      // Lines are scanned most-constrained first; a line with very few
      // placements is already an excellent branch, so stop scanning.
      if (best !== null && best.placements.length <= 4) break;
    }
    return best;
  }

  // Depth-first search with propagation at every node. `seeds` are the
  // lines to propagate from (null at the root, where all lines are
  // seeded). Returns true when `grid` holds a complete solution.
  dfs(grid, seeds, depth) {
    this.nodes++;
    if (this.nodes > MAX_DFS_NODES || depth > MAX_DFS_DEPTH) throw BUDGET_OUT;
    try {
      this.propagate(grid, seeds === null ? this.allLines : seeds);
    } catch (e) {
      if (e === CONTRADICTION) return false;
      throw e;
    }
    if (this.isComplete(grid)) return true;
    const branch = this.pickBranchLine(grid);
    if (branch !== null) {
      for (let j = 0; j < branch.placements.length; j++) {
        const next = grid.slice();
        const changed = this.applyPlacement(next, branch.id, branch.placements[j], branch.clues);
        if (changed === null) continue;
        if (this.dfs(next, this.seedsFor(branch.id, changed), depth + 1)) {
          grid.set(next);
          return true;
        }
      }
      return false;
    }
    // Fallback: no enumerable line — branch on a single cell.
    const cell = this.pickBranchCell(grid);
    if (!cell) return true;
    const br = cell[0];
    const bc = cell[1];
    for (let t = 0; t < 2; t++) {
      const v = t === 0 ? FILLED : EMPTY;
      const next = grid.slice();
      next[br * this.W + bc] = v;
      if (this.dfs(next, [br, this.H + bc], depth + 1)) {
        grid.set(next);
        return true;
      }
    }
    return false;
  }

  // Solve one instance. Always returns a grid (possibly partial); the
  // caller writes unknown cells as '.' so the output is always well-formed.
  solve() {
    const grid = this.grid;
    const startWork = work;
    hardCap = startWork + this.budget;
    this.probeLimit = startWork + Math.floor(this.budget * PROBE_FRACTION);
    try {
      this.propagate(grid, this.allLines);
    } catch (e) {
      if (e === BUDGET_OUT || e === CONTRADICTION) return grid;
      throw e;
    }
    if (this.isComplete(grid)) return grid;
    try {
      for (;;) {
        if (work >= this.probeLimit) break;
        const res = this.probeRound(grid);
        if (res === 'solved') return grid;
        if (res !== 'progress') break;
      }
    } catch (e) {
      if (e === BUDGET_OUT || e === CONTRADICTION) return grid;
      throw e;
    }
    if (this.isComplete(grid)) return grid;
    try {
      this.nodes = 0;
      this.dfs(grid, null, 0);
    } catch (e) {
      if (e === BUDGET_OUT || e === CONTRADICTION) return grid;
      throw e;
    }
    return grid;
  }
}

function parsePuzzle(text) {
  const raw = text.split('\n').map((s) => s.replace(/\r$/, ''));
  while (raw.length && raw[raw.length - 1].trim() === '') raw.pop();
  if (!raw.length) return null;
  const head = raw[0].trim().split(/\s+/);
  const W = Number(head[0]);
  const H = Number(head[1]);
  if (!W || !H) return null;
  const parseClue = (s) => {
    const t = (s || '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rowClues = [];
  for (let r = 0; r < H; r++) rowClues.push(parseClue(raw[1 + r]));
  const colClues = [];
  for (let c = 0; c < W; c++) colClues.push(parseClue(raw[1 + H + c]));
  return { W, H, rowClues, colClues };
}

function writeSolution(p, grid) {
  const dir = path.join('/output', p.id);
  fs.mkdirSync(dir, { recursive: true });
  const lines = [];
  for (let r = 0; r < p.H; r++) {
    let s = '';
    for (let c = 0; c < p.W; c++) {
      s += (grid && grid[r * p.W + c] === FILLED) ? '#' : '.';
    }
    lines.push(s);
  }
  fs.writeFileSync(path.join(dir, 'solution.txt'), lines.join('\n') + '\n', 'utf8');
}

function main() {
  let ids = [];
  try {
    ids = fs.readdirSync('/input', { withFileTypes: true })
      .filter((d) => d.isDirectory())
      .map((d) => d.name)
      .sort();
  } catch (e) {
    ids = [];
  }
  const puzzles = [];
  for (const id of ids) {
    try {
      const text = fs.readFileSync(path.join('/input', id, 'puzzle.txt'), 'utf8');
      const parsed = parsePuzzle(text);
      if (parsed) puzzles.push({ id, ...parsed });
    } catch (e) {
      // Unreadable instance: nothing sensible can be written for it.
    }
  }
  // Budgets are sized by puzzle area and redistributed as earlier
  // instances leave work unspent, so a hard instance late in the set
  // still gets a fair share.
  let remainingArea = puzzles.reduce((s, p) => s + p.W * p.H, 0);
  for (const p of puzzles) {
    const remainingWork = Math.max(0, TOTAL_WORK - work);
    const share = Math.floor((remainingWork * (p.W * p.H)) / Math.max(1, remainingArea));
    const budget = Math.max(MIN_INSTANCE_WORK, share);
    remainingArea -= p.W * p.H;
    let grid = null;
    try {
      const solver = new Nonogram(p.W, p.H, p.rowClues, p.colClues);
      solver.budget = budget;
      grid = solver.solve();
    } catch (e) {
      grid = null;
    }
    try {
      writeSolution(p, grid);
    } catch (e) {
      // Keep going: one failed write must not lose the other instances.
    }
  }
}

try {
  main();
} catch (e) {
  // Never crash without trying: per-instance guards above handle the
  // expected failures; this only guards an unforeseen top-level error.
}
