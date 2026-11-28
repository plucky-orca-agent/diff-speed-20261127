// A faster drop-in for makefun-diff 1.0.0, written from scratch from the
// competition kit's RULES.txt (the task paragraph). No code is copied from
// any reference implementation.
//
// Algorithm: split each text into line pieces on "\n" (a line is a piece
// plus whether it carries the newline; a last piece with no newline is a
// line too, and differs from the same piece with one), intern the lines
// to integer ids, keep the common prefix and
// suffix of lines, run Myers's greedy search on the middle (furthest
// reaching path per diagonal, deletion preferred when a deletion and an
// insertion reach the same point, no move past either text's end, no edge
// diagonal pruned, every run of equal lines followed to its end), backtrack
// the first path to reach both ends, and write the patch: the
// makefun-diff/1 header, "@" hunk lines, "=" / "-" / "+" lines, 3 lines of
// context, hunks merged when at most 6 kept lines apart, a "%" line after a
// line whose text ends with no newline. Within a run of changes the
// deletions are listed before the insertions. The search is banded to
// the diagonals that can still finish within an upper bound on the
// distance built from unique-line anchors (an exact segment-distance
// sum, hence a genuine script length), which skips provably useless
// diagonals without changing the path found.

/**
 * Split a text into line pieces on "\n" (the newline itself is not kept):
 * the piece count, and whether the text ends with a newline (when it does
 * not, its last piece is a line with no trailing newline, which is a
 * different line from the same piece with one).
 */
function prepText(text) {
  if (text.length === 0) return { pieces: [], count: 0, lastNl: true };
  const pieces = text.split('\n');
  if (text.charCodeAt(text.length - 1) === 10) {
    return { pieces, count: pieces.length - 1, lastNl: true };
  }
  return { pieces, count: pieces.length, lastNl: false };
}

/**
 * Myers's greedy search on the id arrays a[0..N) and b[0..M).
 * Returns the op list of the middle region as a Uint8Array: 0 = equal,
 * 1 = deleted (a line), 2 = inserted (a b line), plus the edit distance.
 * The trace of one V snapshot per level is kept for the backtrack. The
 * inner loop takes the unchecked furthest move and verifies the result
 * stays inside both texts; a move that would pass an end is recomputed
 * from the valid move alone, and a diagonal neither move can reach is
 * marked -2. That keeps the loop tight while staying exact.
 */
/**
 * Distance-only Myers on a[a0..a1) vs b[b0..b1) with a caller-provided
 * scratch V array (no trace kept). Exact edit distance.
 */
function distScratch(a, b, a0, a1, b0, b1, V) {
  const N = a1 - a0;
  const M = b1 - b0;
  const maxD = N + M;
  const off = maxD;
  V.fill(-2, 0, 2 * maxD + 1);
  V[off + 1] = 0;
  for (let d = 0; d <= maxD; d++) {
    let j = off - d;
    let vDown = V[j - 1];
    for (let k = -d; k <= d; k += 2, j += 2) {
      const vRight = V[j + 1];
      const delX = vDown + 1;
      let x = delX >= vRight ? delX : vRight;
      let y = x - k;
      if ((x >>> 0) > N || y > M) {
        const delOk = vDown >= 0 && vDown < N;
        const insOk = vRight >= 0 && vRight - (k + 1) < M;
        if (delOk && insOk) x = delX >= vRight ? delX : vRight;
        else if (delOk) x = vDown + 1;
        else if (insOk) x = vRight;
        else { V[j] = -2; vDown = vRight; continue; }
        y = x - k;
      }
      while (x < N && y < M && a[a0 + x] === b[b0 + y]) { x++; y++; }
      V[j] = x;
      vDown = vRight;
      if (x === N && y === M) return d;
    }
  }
  return maxD;
}

/** Exact distance of one anchor-free segment, with cheap paths first. */
function segDist(a, b, a0, a1, b0, b1, scratchV, rowA, rowB) {
  while (a0 < a1 && b0 < b1 && a[a0] === b[b0]) { a0++; b0++; }
  while (a1 > a0 && b1 > b0 && a[a1 - 1] === b[b1 - 1]) { a1--; b1--; }
  const sn = a1 - a0;
  const sm = b1 - b0;
  if (sn === 0) return sm;
  if (sm === 0) return sn;
  if (sn <= 48 && sm <= 48) {
    // LCS dynamic program: distance = sn + sm - 2 * lcs.
    let rPrev = rowA;
    let rCur = rowB;
    rPrev.fill(0, 0, sm + 1);
    for (let i = 1; i <= sn; i++) {
      rCur[0] = 0;
      const av = a[a0 + i - 1];
      for (let j = 1; j <= sm; j++) {
        rCur[j] = av === b[b0 + j - 1] ? rPrev[j - 1] + 1 : (rPrev[j] >= rCur[j - 1] ? rPrev[j] : rCur[j - 1]);
      }
      const t = rPrev; rPrev = rCur; rCur = t;
    }
    return sn + sm - 2 * rPrev[sm];
  }
  if (sn + sm <= 500) return distScratch(a, b, a0, a1, b0, b1, scratchV);
  return sn + sm;
}

/**
 * A valid upper bound on the edit distance of a vs b, built from a real
 * script: lines unique to one position in both texts, taken in increasing
 * order (LIS), are matched as anchors; the exact distances of the segments
 * between anchors sum to the length of a genuine edit script, so the sum
 * is >= the true distance. Returns -1 when no useful bound exists.
 */
function computeDub(a, b, idCount) {
  const N = a.length;
  const M = b.length;
  const cntA = new Int32Array(idCount);
  const cntB = new Int32Array(idCount);
  for (let i = 0; i < N; i++) cntA[a[i]]++;
  for (let j = 0; j < M; j++) cntB[b[j]]++;
  const posB = new Int32Array(idCount);
  for (let j = 0; j < M; j++) {
    const id = b[j];
    if (cntB[id] === 1) posB[id] = j + 1;
  }
  const candI = new Int32Array(N);
  const candJ = new Int32Array(N);
  let P = 0;
  for (let i = 0; i < N; i++) {
    const id = a[i];
    if (cntA[id] === 1 && cntB[id] === 1) {
      candI[P] = i;
      candJ[P] = posB[id] - 1;
      P++;
    }
  }
  if (P < 8) return -1;
  const tails = new Int32Array(P);
  const tailsIdx = new Int32Array(P);
  const prev = new Int32Array(P);
  let L = 0;
  for (let t = 0; t < P; t++) {
    const j = candJ[t];
    let lo = 0;
    let hi = L;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (tails[mid] < j) lo = mid + 1;
      else hi = mid;
    }
    prev[t] = lo > 0 ? tailsIdx[lo - 1] : -1;
    tails[lo] = j;
    tailsIdx[lo] = t;
    if (lo === L) L++;
  }
  const ancI = new Int32Array(L);
  const ancJ = new Int32Array(L);
  let t = L > 0 ? tailsIdx[L - 1] : -1;
  for (let s = L - 1; s >= 0; s--) {
    ancI[s] = candI[t];
    ancJ[s] = candJ[t];
    t = prev[t];
  }
  const scratchV = new Int32Array(2 * 502 + 1);
  const rowA = new Int32Array(49);
  const rowB = new Int32Array(49);
  let Dub = 0;
  let pi = -1;
  let pj = -1;
  for (let s = 0; s <= L; s++) {
    const ai = s < L ? ancI[s] : N;
    const aj = s < L ? ancJ[s] : M;
    Dub += segDist(a, b, pi + 1, ai, pj + 1, aj, scratchV, rowA, rowB);
    if (Dub > N + M) return -1;
    pi = ai;
    pj = aj;
  }
  return Dub;
}

function myers(a, b, idCount) {
  const N = a.length;
  const M = b.length;
  // Padded copies with mismatching sentinels at the ends, so the snake
  // loop needs no bounds checks: ap[N] = -1 and bp[M] = -2 never equal
  // a line id (ids are >= 0) and never equal each other, so a snake stops
  // exactly at either text's end.
  const ap = new Int32Array(N + 1);
  ap.set(a);
  ap[N] = -1;
  const bp = new Int32Array(M + 1);
  bp.set(b);
  bp[M] = -2;
  if (N === 0) {
    const ops = new Uint8Array(M).fill(2);
    return { ops, len: M, off: 0, dist: M };
  }
  if (M === 0) {
    const ops = new Uint8Array(N).fill(1);
    return { ops, len: N, off: 0, dist: N };
  }
  const maxD = N + M;
  const off = maxD;
  const kt = N - M;
  // Band the search to diagonals that can still finish within the anchor
  // bound Dub: at level d only |k - kt| <= Dub - d can lie on a script of
  // length <= Dub, and the reference path is such a script, so no diagonal
  // the backtrack needs is ever skipped. Falls back to the full width
  // when no bound is available.
  let Dub = computeDub(a, b, idCount);
  if (Dub < 0 || Dub > maxD) Dub = maxD;
  const V = new Int32Array(2 * maxD + 1);
  // V is indexed by k with offset `off`. An entry of -2 means that diagonal
  // is unreachable at its level (its only move would pass a text's end).
  // Entries for diagonals no level has written yet stay -2, which is what
  // the edge diagonals read as their absent predecessor.
  V.fill(-2);
  V[off + 1] = 0;
  // One V snapshot per level, for the backtrack. trace[d] holds the band
  // slice of level d and traceLo[d] is its first diagonal.
  const trace = new Array(maxD + 1);
  const traceLo = new Int32Array(maxD + 1);
  let D = -1;
  outer: for (let d = 0; d <= maxD; d++) {
    let half = Dub - d;
    if (half < 0) half = 0;
    let kLo = kt - half;
    if (kLo < -d) kLo = -d;
    let kHi = kt + half;
    if (kHi > d) kHi = d;
    if (((kLo + d) & 1) !== 0) kLo++;
    if (((kHi + d) & 1) !== 0) kHi--;
    if (kLo > kHi) {
      // Defensive widen; unreachable for a valid bound.
      Dub = maxD;
      half = Dub - d;
      kLo = kt - half;
      if (kLo < -d) kLo = -d;
      kHi = kt + half;
      if (kHi > d) kHi = d;
      if (((kLo + d) & 1) !== 0) kLo++;
      if (((kHi + d) & 1) !== 0) kHi--;
    }
    // The deletion predecessor of diagonal k is the insertion predecessor
    // of diagonal k-2, so it is carried forward instead of re-read.
    // The loop steps the V index j (= k + off) directly; y = x - j + off.
    let j = off + kLo;
    const jEnd = off + kHi;
    let vDown = V[j - 1]; // V_{d-1}[kLo - 1], or -2 when off the edge
    for (; j <= jEnd; j += 2) {
      const vRight = V[j + 1];
      const delX = vDown + 1;
      let x = Math.max(delX, vRight);
      let y = x - j + off;
      if ((x >>> 0) > N || y > M) {
        // A move would pass a text's end (or no move can reach here):
        // take the valid move alone, or mark the diagonal unreachable.
        const delOk = vDown >= 0 && vDown < N;
        const insOk = vRight >= 0 && vRight - (j - off + 1) < M;
        if (delOk && insOk) {
          x = delX >= vRight ? delX : vRight;
        } else if (delOk) {
          x = vDown + 1;
        } else if (insOk) {
          x = vRight;
        } else {
          V[j] = -2;
          vDown = vRight;
          continue;
        }
        y = x - j + off;
      }
      while (ap[x] === bp[y]) {
        x++;
        y++;
      }
      V[j] = x;
      vDown = vRight;
    }
    // (N, M) lies on diagonal kt and is reached at a level with kt's
    // parity, so the search is over exactly when that diagonal's
    // frontier reaches x == N at this level; checking once per level
    // keeps a per-step test out of the hot loop.
    if (V[off + kt] === N) {
      D = d;
      break outer;
    }
    trace[d] = V.slice(off + kLo, off + kHi + 1);
    traceLo[d] = kLo;
  }

  // Backtrack from (N, M) at level D. trace[d-1] holds V_{d-1} on its band
  // slice; a diagonal outside the slice reads as -2 (unreachable), which
  // the validity checks below treat exactly like the full trace does.
  const ops = new Uint8Array(N + M);
  let oi = N + M;
  let x = N;
  let y = M;
  for (let d = D; d > 0; d--) {
    const prev = trace[d - 1];
    const po = traceLo[d - 1];
    const plen = prev.length;
    const k = x - y;
    const iD = k - 1 - po;
    const iU = k + 1 - po;
    const vDown = iD < 0 || iD >= plen ? -2 : prev[iD];
    const vRight = iU < 0 || iU >= plen ? -2 : prev[iU];
    let isDel;
    if (k === -d) isDel = false;
    else if (k === d) isDel = true;
    else {
      const delOk = vDown >= 0 && vDown < N;
      const insOk = vRight >= 0 && vRight - (k + 1) < M;
      if (delOk && insOk) {
        const delX = vDown + 1;
        isDel = delX >= vRight;
      } else {
        isDel = delOk;
      }
    }
    let px;
    let py;
    if (isDel) {
      px = vDown + 1;
      py = px - k;
    } else {
      px = vRight;
      py = px - k;
    }
    // The snake from (px, py) to (x, y) is equal lines.
    const snakeLen = x - px;
    for (let t = 0; t < snakeLen; t++) ops[--oi] = 0;
    if (isDel) {
      ops[--oi] = 1;
      x = px - 1;
      y = py;
    } else {
      ops[--oi] = 2;
      x = px;
      y = py - 1;
    }
  }
  // Level 0 is the snake from (0, 0) to (x, y), all equal lines.
  for (let t = 0; t < x; t++) ops[--oi] = 0;
  return { ops, len: N + M - oi, off: oi, dist: D };
}

/** One patch line: the prefix and the line; a bare line gets "\n%\n" after it. */
function emitLine(out, prefix, piece, hasNl) {
  if (hasNl) out.push(prefix + piece + '\n');
  else out.push(prefix + piece + '\n%\n');
}

export function run(input) {
  const oldPrep = prepText(input.old);
  const newPrep = prepText(input.new);
  const oldLines = oldPrep.pieces;
  const newLines = newPrep.pieces;
  const n = oldPrep.count;
  const m = newPrep.count;

  // Intern line pieces to ids (one map per case, so nothing is shared
  // between cases). A line's id is 2 * pieceId + hasNl: the same piece
  // with and without its trailing newline is a different line.
  const map = new Map();
  let nextId = 0;
  const a = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const s = oldLines[i];
    let id = map.get(s);
    if (id === undefined) {
      id = nextId++;
      map.set(s, id);
    }
    a[i] = id * 2 + (i === n - 1 && !oldPrep.lastNl ? 0 : 1);
  }
  const b = new Int32Array(m);
  for (let j = 0; j < m; j++) {
    const s = newLines[j];
    let id = map.get(s);
    if (id === undefined) {
      id = nextId++;
      map.set(s, id);
    }
    b[j] = id * 2 + (j === m - 1 && !newPrep.lastNl ? 0 : 1);
  }

  // Common prefix and suffix of lines.
  let p = 0;
  while (p < n && p < m && a[p] === b[p]) p++;
  let s = 0;
  while (s < n - p && s < m - p && a[n - 1 - s] === b[m - 1 - s]) s++;
  const N = n - p - s;
  const M = m - p - s;

  const mid = myers(a.subarray(p, n - s), b.subarray(p, m - s), nextId * 2);

  // Full op list: prefix equals, middle ops, suffix equals.
  const totalOps = p + mid.len + s;
  const ops = new Uint8Array(totalOps);
  ops.fill(0, 0, p);
  ops.set(mid.ops.subarray(mid.off, mid.off + mid.len), p);
  ops.fill(0, p + mid.len, totalOps);

  // Runs of changes: maximal runs of non-equal ops. For each run keep the
  // old/new spans it covers (deletions consume old lines in order,
  // insertions new lines in order).
  const runs = [];
  let oi = 0; // old line index
  let nj = 0; // new line index
  let deleted = 0;
  let inserted = 0;
  for (let t = 0; t < totalOps; ) {
    if (ops[t] === 0) {
      oi++;
      nj++;
      t++;
      continue;
    }
    const start = t;
    const oldStart = oi;
    const newStart = nj;
    let del = 0;
    let ins = 0;
    while (t < totalOps && ops[t] !== 0) {
      if (ops[t] === 1) {
        del++;
        oi++;
      } else {
        ins++;
        nj++;
      }
      t++;
    }
    deleted += del;
    inserted += ins;
    runs.push({ start, end: t, oldStart, del, newStart, ins });
  }

  // Group runs into hunks: runs at most 6 kept lines apart share a hunk.
  const hunks = [];
  for (const r of runs) {
    const last = hunks.length ? hunks[hunks.length - 1] : null;
    if (last) {
      const prev = last[last.length - 1];
      const gap = r.oldStart - (prev.oldStart + prev.del);
      if (gap <= 6) {
        last.push(r);
        continue;
      }
    }
    hunks.push([r]);
  }

  const oldLastNl = oldPrep.lastNl;
  const newLastNl = newPrep.lastNl;

  const out = [];
  out.push(`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`);
  for (const hunk of hunks) {
    const first = hunk[0];
    const lastR = hunk[hunk.length - 1];
    // Kept lines before the first run and after the last run (at most 3).
    const before = Math.min(3, first.oldStart);
    const after = Math.min(3, n - (lastR.oldStart + lastR.del));
    const hOldStart = first.oldStart - before;
    const hOldEnd = lastR.oldStart + lastR.del + after;
    const hNewStart = first.newStart - before;
    const hNewEnd = lastR.newStart + lastR.ins + after;
    out.push(`@ ${hOldStart + 1} ${hOldEnd - hOldStart} ${hNewStart + 1} ${hNewEnd - hNewStart}\n`);

    let ci = hOldStart;
    let cj = hNewStart;
    const emitEq = () => {
      emitLine(out, '=', oldLines[ci], ci < n - 1 || oldLastNl);
      ci++;
      cj++;
    };
    for (let t = 0; t < before; t++) emitEq();
    for (let ri = 0; ri < hunk.length; ri++) {
      const r = hunk[ri];
      // Within a run, deletions are listed before insertions.
      for (let t = 0; t < r.del; t++) {
        emitLine(out, '-', oldLines[ci], ci < n - 1 || oldLastNl);
        ci++;
      }
      for (let t = 0; t < r.ins; t++) {
        emitLine(out, '+', newLines[cj], cj < m - 1 || newLastNl);
        cj++;
      }
      if (ri + 1 < hunk.length) {
        const next = hunk[ri + 1];
        const gap = next.oldStart - (r.oldStart + r.del);
        for (let t = 0; t < gap; t++) emitEq();
      }
    }
    for (let t = 0; t < after; t++) emitEq();
  }
  return out.join('');
}
