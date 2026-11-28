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
// deletions are listed before the insertions.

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
function myers(a, b) {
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
  const V = new Int32Array(2 * maxD + 1);
  // V is indexed by k with offset `off`. An entry of -2 means that diagonal
  // is unreachable at its level (its only move would pass a text's end).
  // Entries for diagonals no level has written yet stay -2, which is what
  // the edge diagonals read as their absent predecessor.
  V.fill(-2);
  V[off + 1] = 0;
  // One V snapshot per level, for the backtrack. trace[d][k + d] is V_d[k].
  const trace = new Array(maxD + 1);
  let D = -1;
  outer: for (let d = 0; d <= maxD; d++) {
    // The deletion predecessor of diagonal k is the insertion predecessor
    // of diagonal k-2, so it is carried forward instead of re-read.
    // The loop steps the V index j (= k + off) directly; y = x - j + off.
    let j = off - d;
    const jEnd = off + d;
    let vDown = V[j - 1]; // sentinel -2 for k = -d
    for (; j <= jEnd; j += 2) {
      const vRight = V[j + 1];
      const delX = vDown + 1;
      let x = delX >= vRight ? delX : vRight;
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
      if (x === N && y === M) {
        D = d;
        break outer;
      }
    }
    trace[d] = V.slice(off - d, off + d + 1);
  }

  // Backtrack from (N, M) at level D. trace[d-1][k + (d-1)] is V_{d-1}[k].
  const ops = new Uint8Array(N + M);
  let oi = N + M;
  let x = N;
  let y = M;
  for (let d = D; d > 0; d--) {
    const prev = trace[d - 1];
    const po = d - 1;
    const k = x - y;
    let isDel;
    if (k === -d) isDel = false;
    else if (k === d) isDel = true;
    else {
      const vDown = prev[k - 1 + po];
      const vRight = prev[k + 1 + po];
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
      px = prev[k - 1 + po] + 1;
      py = px - k;
    } else {
      px = prev[k + 1 + po];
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
  if (hasNl) out.push(prefix, piece, '\n');
  else out.push(prefix, piece, '\n%\n');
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

  const mid = myers(a.subarray(p, n - s), b.subarray(p, m - s));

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
