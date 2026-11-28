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
// diagonals without changing the path found.
//
// Implementation: the whole pipeline runs in a hand-written WebAssembly
// module (its WAT source is embedded below): the texts are UTF-8 encoded,
// split and interned on their bytes (UTF-8 is injective, so byte equality
// is line equality), trimmed, bounded, searched, backtracked, and the
// patch text itself is written by the module; JS only decodes it. The
// pure-JS implementation of the same algorithm (with the earlier,
// search-only WebAssembly core) stays as a fallback for inputs the
// pipeline cannot serve (ill-formed strings, empty middles, oversized
// bounds) and for environments without WebAssembly.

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

/**
 * The banded Myers search and its backtrack, hand-written in WebAssembly
 * text (WAT) and assembled to the bytes embedded below, for speed: the
 * search loop is the hot spot of this program and the WASM core runs it
 * about three times faster than the same loop in JS. The WASM module is
 * a line-for-line translation of myersJs below (same band, same move
 * choices, same overshoot fixups, same backtrack decisions), and solve.js
 * falls back to myersJs whenever WebAssembly is unavailable, the bound
 * is too large for the trace, or the module reports an error. The full
 * WAT source:
 *
 * ;; Banded Myers greedy search + backtrack, mirroring solve15.js exactly.
 * ;; Memory layout (byte offsets, chosen by the caller):
 * ;;   ap:   (N+1) i32 line ids of the old text, ap[N] = -1 sentinel
 * ;;   bp:   (M+1) i32 line ids of the new text, bp[M] = -2 sentinel
 * ;;   v:    (2*maxD+1) i32 frontier, pre-filled with -2 by the caller
 * ;;   tOff: (maxD+1) i32 trace level offsets (in i32 units of tData)
 * ;;   tLo:  (maxD+1) i32 trace level first diagonals
 * ;;   ops:  (N+M) u8 output ops (backtrack writes backwards from the end)
 * ;;   tData: flat i32 trace storage, LAST region: forward grows memory
 * ;;          on demand to extend it
 * (module
 *   (memory (export "memory") 1)
 * 
 *   (func (export "forward")
 *     (param $ap i32) (param $bp i32) (param $v i32) (param $tOff i32) (param $tLo i32) (param $tData i32)
 *     (param $N i32) (param $M i32) (param $Dub i32)
 *     (result i32)
 *     (local $maxD i32) (local $off i32) (local $kt i32) (local $d i32)
 *     (local $half i32) (local $kLo i32) (local $kHi i32)
 *     (local $j i32) (local $jEnd i32)
 *     (local $vDown i32) (local $vRight i32) (local $delX i32) (local $x i32) (local $y i32)
 *     (local $k i32) (local $cursor i32) (local $delOk i32) (local $insOk i32) (local $count i32)
 *     (local $need i32) (local $have i32)
 * 
 *     (local.set $maxD (i32.add (local.get $N) (local.get $M)))
 *     (local.set $off (local.get $maxD))
 *     (local.set $kt (i32.sub (local.get $N) (local.get $M)))
 *     ;; V[off+1] = 0 (the rest of V was pre-filled with -2 by the caller)
 *     (i32.store (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (i32.const 1)) (i32.const 4))) (i32.const 0))
 *     (local.set $cursor (i32.const 0))
 *     (local.set $d (i32.const 0))
 *     (block $done
 *       (loop $levels
 *         (br_if $done (i32.gt_s (local.get $d) (local.get $maxD)))
 *         ;; band for this level: half = Dub - d (floored at 0)
 *         (local.set $half (i32.sub (local.get $Dub) (local.get $d)))
 *         (if (i32.lt_s (local.get $half) (i32.const 0)) (then (local.set $half (i32.const 0))))
 *         (local.set $kLo (i32.sub (local.get $kt) (local.get $half)))
 *         (if (i32.lt_s (local.get $kLo) (i32.sub (i32.const 0) (local.get $d)))
 *           (then (local.set $kLo (i32.sub (i32.const 0) (local.get $d)))))
 *         (local.set $kHi (i32.add (local.get $kt) (local.get $half)))
 *         (if (i32.gt_s (local.get $kHi) (local.get $d)) (then (local.set $kHi (local.get $d))))
 *         (if (i32.and (i32.add (local.get $kLo) (local.get $d)) (i32.const 1))
 *           (then (local.set $kLo (i32.add (local.get $kLo) (i32.const 1)))))
 *         (if (i32.and (i32.add (local.get $kHi) (local.get $d)) (i32.const 1))
 *           (then (local.set $kHi (i32.sub (local.get $kHi) (i32.const 1)))))
 *         (if (i32.gt_s (local.get $kLo) (local.get $kHi))
 *           (then
 *             ;; defensive widen (unreachable for a valid bound): Dub = maxD
 *             (local.set $Dub (local.get $maxD))
 *             (local.set $half (i32.sub (local.get $Dub) (local.get $d)))
 *             (local.set $kLo (i32.sub (local.get $kt) (local.get $half)))
 *             (if (i32.lt_s (local.get $kLo) (i32.sub (i32.const 0) (local.get $d)))
 *               (then (local.set $kLo (i32.sub (i32.const 0) (local.get $d)))))
 *             (local.set $kHi (i32.add (local.get $kt) (local.get $half)))
 *             (if (i32.gt_s (local.get $kHi) (local.get $d)) (then (local.set $kHi (local.get $d))))
 *             (if (i32.and (i32.add (local.get $kLo) (local.get $d)) (i32.const 1))
 *               (then (local.set $kLo (i32.add (local.get $kLo) (i32.const 1)))))
 *             (if (i32.and (i32.add (local.get $kHi) (local.get $d)) (i32.const 1))
 *               (then (local.set $kHi (i32.sub (local.get $kHi) (i32.const 1)))))
 *           ))
 *         ;; one level: j walks the V index of diagonals kLo..kHi step 2
 *         (local.set $j (i32.add (local.get $off) (local.get $kLo)))
 *         (local.set $jEnd (i32.add (local.get $off) (local.get $kHi)))
 *         (local.set $vDown (i32.load (i32.add (local.get $v) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4)))))
 *         (block $rowDone
 *           (loop $cols
 *             (br_if $rowDone (i32.gt_s (local.get $j) (local.get $jEnd)))
 *             (local.set $vRight (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $j) (i32.const 1)) (i32.const 4)))))
 *             (local.set $delX (i32.add (local.get $vDown) (i32.const 1)))
 *             (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight))))
 *             (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *             (if (i32.or (i32.gt_u (local.get $x) (local.get $N)) (i32.gt_s (local.get $y) (local.get $M)))
 *               (then
 *                 ;; a move would pass a text's end: keep the valid move only
 *                 (local.set $k (i32.sub (local.get $j) (local.get $off)))
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight)))))
 *                   (else
 *                     (if (local.get $delOk)
 *                       (then (local.set $x (i32.add (local.get $vDown) (i32.const 1))))
 *                       (else
 *                         (if (local.get $insOk)
 *                           (then (local.set $x (local.get $vRight)))
 *                           (else
 *                             ;; unreachable diagonal: mark -2 and move on
 *                             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (i32.const -2))
 *                             (local.set $vDown (local.get $vRight))
 *                             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *                             (br $cols)
 *                           ))))))
 *                 (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *               ))
 *             ;; snake: follow equal lines
 *             (block $snakeDone
 *               (loop $snake
 *                 (br_if $snakeDone (i32.ne
 *                   (i32.load (i32.add (local.get $ap) (i32.mul (local.get $x) (i32.const 4))))
 *                   (i32.load (i32.add (local.get $bp) (i32.mul (local.get $y) (i32.const 4))))))
 *                 (local.set $x (i32.add (local.get $x) (i32.const 1)))
 *                 (local.set $y (i32.add (local.get $y) (i32.const 1)))
 *                 (br $snake)))
 *             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (local.get $x))
 *             (local.set $vDown (local.get $vRight))
 *             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *             (br $cols)))
 *         ;; termination: the goal diagonal reached the end of the old text
 *         (if (i32.eq (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (local.get $kt)) (i32.const 4)))) (local.get $N))
 *           (then
 *             ;; tOff[D] = cursor: sentinel so backtrack can size level D-1
 *             (i32.store (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4))) (local.get $cursor))
 *             (return (local.get $d))
 *           ))
 *         ;; keep this level's band slice for the backtrack (growing memory
 *         ;; on demand: the trace region is last, so it can extend freely)
 *         (local.set $count (i32.add (i32.sub (local.get $kHi) (local.get $kLo)) (i32.const 1)))
 *         (local.set $need (i32.add (local.get $tData) (i32.mul (i32.add (local.get $cursor) (local.get $count)) (i32.const 4))))
 *         (local.set $have (i32.mul (memory.size) (i32.const 65536)))
 *         (if (i32.gt_u (local.get $need) (local.get $have))
 *           (then
 *             (if (i32.eq (memory.grow (i32.add (i32.div_u (i32.sub (local.get $need) (local.get $have)) (i32.const 65536)) (i32.const 65))) (i32.const -1))
 *               (then (return (i32.const -2))))
 *           ))
 *         (i32.store (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4))) (local.get $cursor))
 *         (i32.store (i32.add (local.get $tLo) (i32.mul (local.get $d) (i32.const 4))) (local.get $kLo))
 *         (memory.copy
 *           (i32.add (local.get $tData) (i32.mul (local.get $cursor) (i32.const 4)))
 *           (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (local.get $kLo)) (i32.const 4)))
 *           (i32.mul (local.get $count) (i32.const 4)))
 *         (local.set $cursor (i32.add (local.get $cursor) (local.get $count)))
 *         (local.set $d (i32.add (local.get $d) (i32.const 1)))
 *         (br $levels)))
 *     (i32.const -1)
 *   )
 * 
 *   (func (export "backtrack")
 *     (param $ops i32) (param $tOff i32) (param $tLo i32) (param $tData i32)
 *     (param $N i32) (param $M i32) (param $D i32)
 *     (result i32)
 *     (local $x i32) (local $y i32) (local $oi i32) (local $d i32)
 *     (local $prevOff i32) (local $po i32) (local $plen i32) (local $k i32)
 *     (local $iD i32) (local $iU i32) (local $vDown i32) (local $vRight i32)
 *     (local $isDel i32) (local $delOk i32) (local $insOk i32) (local $px i32) (local $py i32)
 *     (local $sn i32)
 *     (local.set $x (local.get $N))
 *     (local.set $y (local.get $M))
 *     (local.set $oi (i32.add (local.get $N) (local.get $M)))
 *     (local.set $d (local.get $D))
 *     (block $btDone
 *       (loop $bt
 *         (br_if $btDone (i32.le_s (local.get $d) (i32.const 0)))
 *         (local.set $prevOff (i32.load (i32.add (local.get $tOff) (i32.mul (i32.sub (local.get $d) (i32.const 1)) (i32.const 4)))))
 *         (local.set $po (i32.load (i32.add (local.get $tLo) (i32.mul (i32.sub (local.get $d) (i32.const 1)) (i32.const 4)))))
 *         (local.set $plen (i32.sub (i32.load (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4)))) (local.get $prevOff)))
 *         (local.set $k (i32.sub (local.get $x) (local.get $y)))
 *         (local.set $iD (i32.sub (i32.sub (local.get $k) (i32.const 1)) (local.get $po)))
 *         (local.set $iU (i32.sub (i32.add (local.get $k) (i32.const 1)) (local.get $po)))
 *         (local.set $vDown (i32.const -2))
 *         (if (i32.and (i32.ge_s (local.get $iD) (i32.const 0)) (i32.lt_s (local.get $iD) (local.get $plen)))
 *           (then (local.set $vDown (i32.load (i32.add (local.get $tData) (i32.mul (i32.add (local.get $prevOff) (local.get $iD)) (i32.const 4)))))))
 *         (local.set $vRight (i32.const -2))
 *         (if (i32.and (i32.ge_s (local.get $iU) (i32.const 0)) (i32.lt_s (local.get $iU) (local.get $plen)))
 *           (then (local.set $vRight (i32.load (i32.add (local.get $tData) (i32.mul (i32.add (local.get $prevOff) (local.get $iU)) (i32.const 4)))))))
 *         ;; which move made this point: same decision as the forward pass
 *         (if (i32.eq (local.get $k) (i32.sub (i32.const 0) (local.get $d)))
 *           (then (local.set $isDel (i32.const 0)))
 *           (else
 *             (if (i32.eq (local.get $k) (local.get $d))
 *               (then (local.set $isDel (i32.const 1)))
 *               (else
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $isDel (i32.ge_s (i32.add (local.get $vDown) (i32.const 1)) (local.get $vRight))))
 *                   (else (local.set $isDel (local.get $delOk))))))))
 *         (if (local.get $isDel)
 *           (then (local.set $px (i32.add (local.get $vDown) (i32.const 1))))
 *           (else (local.set $px (local.get $vRight))))
 *         (local.set $py (i32.sub (local.get $px) (local.get $k)))
 *         ;; the snake from (px, py) to (x, y) is equal lines
 *         (local.set $sn (i32.sub (local.get $x) (local.get $px)))
 *         (block $snDone
 *           (loop $snLoop
 *             (br_if $snDone (i32.le_s (local.get $sn) (i32.const 0)))
 *             (local.set $oi (i32.sub (local.get $oi) (i32.const 1)))
 *             (i32.store8 (i32.add (local.get $ops) (local.get $oi)) (i32.const 0))
 *             (local.set $sn (i32.sub (local.get $sn) (i32.const 1)))
 *             (br $snLoop)))
 *         (if (local.get $isDel)
 *           (then
 *             (local.set $oi (i32.sub (local.get $oi) (i32.const 1)))
 *             (i32.store8 (i32.add (local.get $ops) (local.get $oi)) (i32.const 1))
 *             (local.set $x (i32.sub (local.get $px) (i32.const 1)))
 *             (local.set $y (local.get $py)))
 *           (else
 *             (local.set $oi (i32.sub (local.get $oi) (i32.const 1)))
 *             (i32.store8 (i32.add (local.get $ops) (local.get $oi)) (i32.const 2))
 *             (local.set $x (local.get $px))
 *             (local.set $y (i32.sub (local.get $py) (i32.const 1)))))
 *         (local.set $d (i32.sub (local.get $d) (i32.const 1)))
 *         (br $bt)))
 *     ;; level 0 is the snake from (0, 0) to (x, y): all equal lines
 *     (block $zDone
 *       (loop $zLoop
 *         (br_if $zDone (i32.le_s (local.get $x) (i32.const 0)))
 *         (local.set $oi (i32.sub (local.get $oi) (i32.const 1)))
 *         (i32.store8 (i32.add (local.get $ops) (local.get $oi)) (i32.const 0))
 *         (local.set $x (i32.sub (local.get $x) (i32.const 1)))
 *         (br $zLoop)))
 *     (local.get $oi)
 *   )
 * )
 */

const MYERS_WASM_B64 =
  'AGFzbQEAAAABGQJgCX9/f39/f39/fwF/YAd/f39/f39/AX8DAwIAAQUDAQABByADBm1lbW9yeQIAB2ZvcndhcmQAAAliYWNrdHJhY2sAAQqWCQLUBQEVfyAGIAdqIQkgCSEKIAYgB2shCyACIApBAWpBBGxqQQA2AgBBACEYQQAhDAJAA0AgDCAJSg0BIAggDGshDSANQQBIBEBBACENCyALIA1rIQ4gDkEAIAxrSARAQQAgDGshDgsgCyANaiEPIA8gDEoEQCAMIQ8LIA4gDGpBAXEEQCAOQQFqIQ4LIA8gDGpBAXEEQCAPQQFrIQ8LIA4gD0oEQCAJIQggCCAMayENIAsgDWshDiAOQQAgDGtIBEBBACAMayEOCyALIA1qIQ8gDyAMSgRAIAwhDwsgDiAMakEBcQRAIA5BAWohDgsgDyAMakEBcQRAIA9BAWshDwsLIAogDmohECAKIA9qIREgAiAQQQFrQQRsaigCACESAkADQCAQIBFKDQEgAiAQQQFqQQRsaigCACETIBJBAWohFCAUIBMgFCATThshFSAVIBBrIApqIRYgFSAGSyAWIAdKcgRAIBAgCmshFyASQQBOIBIgBkhxIRkgE0EATiATIBdBAWprIAdIcSEaIBkgGnEEQCAUIBMgFCATThshFQUgGQRAIBJBAWohFQUgGgRAIBMhFQUgAiAQQQRsakF+NgIAIBMhEiAQQQJqIRAMBAsLCyAVIBBrIApqIRYLAkADQCAAIBVBBGxqKAIAIAEgFkEEbGooAgBHDQEgFUEBaiEVIBZBAWohFgwACwsgAiAQQQRsaiAVNgIAIBMhEiAQQQJqIRAMAAsLIAIgCiALakEEbGooAgAgBkYEQCADIAxBBGxqIBg2AgAgDA8LIA8gDmtBAWohGyAFIBggG2pBBGxqIRw/AEGAgARsIR0gHCAdSwRAIBwgHWtBgIAEbkHBAGpAAEF/RgRAQX4PCwsgAyAMQQRsaiAYNgIAIAQgDEEEbGogDjYCACAFIBhBBGxqIAIgCiAOakEEbGogG0EEbPwKAAAgGCAbaiEYIAxBAWohDAwACwtBfwu9AwESfyAEIQcgBSEIIAQgBWohCSAGIQoCQANAIApBAEwNASABIApBAWtBBGxqKAIAIQsgAiAKQQFrQQRsaigCACEMIAEgCkEEbGooAgAgC2shDSAHIAhrIQ4gDkEBayAMayEPIA5BAWogDGshEEF+IREgD0EATiAPIA1IcQRAIAMgCyAPakEEbGooAgAhEQtBfiESIBBBAE4gECANSHEEQCADIAsgEGpBBGxqKAIAIRILIA5BACAKa0YEQEEAIRMFIA4gCkYEQEEBIRMFIBFBAE4gESAESHEhFCASQQBOIBIgDkEBamsgBUhxIRUgFCAVcQRAIBFBAWogEk4hEwUgFCETCwsLIBMEQCARQQFqIRYFIBIhFgsgFiAOayEXIAcgFmshGAJAA0AgGEEATA0BIAlBAWshCSAAIAlqQQA6AAAgGEEBayEYDAALCyATBEAgCUEBayEJIAAgCWpBAToAACAWQQFrIQcgFyEIBSAJQQFrIQkgACAJakECOgAAIBYhByAXQQFrIQgLIApBAWshCgwACwsCQANAIAdBAEwNASAJQQFrIQkgACAJakEAOgAAIAdBAWshBwwACwsgCQs=';

let myersWasmInst = null;
try {
  const bytes = Uint8Array.from(atob(MYERS_WASM_B64), (c) => c.charCodeAt(0));
  myersWasmInst = new WebAssembly.Instance(new WebAssembly.Module(bytes), {});
} catch (e) {
  myersWasmInst = null;
}

/**
 * Run the WASM banded Myers on the id arrays a[0..N) and b[0..M) with
 * the given distance upper bound. Returns the same shape as myersJs, or
 * null when the module cannot serve this input.
 */
function myersWasm(a, b, Dub) {
  const inst = myersWasmInst;
  const mem = inst.exports.memory;
  const N = a.length;
  const M = b.length;
  const maxD = N + M;
  const apOff = 0;
  const bpOff = 4 * (N + 1);
  const vOff = bpOff + 4 * (M + 1);
  const tOffOff = vOff + 4 * (2 * maxD + 1);
  const tLoOff = tOffOff + 4 * (maxD + 1);
  const opsOff = tLoOff + 4 * (maxD + 1);
  const tDataOff = opsOff + maxD + 64;
  const cur = mem.buffer.byteLength;
  if (cur < tDataOff) mem.grow(Math.ceil((tDataOff - cur) / 65536));
  const i32 = new Int32Array(mem.buffer);
  i32.set(a, apOff / 4);
  i32[apOff / 4 + N] = -1;
  i32.set(b, bpOff / 4);
  i32[bpOff / 4 + M] = -2;
  i32.fill(-2, vOff / 4, vOff / 4 + 2 * maxD + 1);
  const D = inst.exports.forward(apOff, bpOff, vOff, tOffOff, tLoOff, tDataOff, N, M, Dub);
  if (D < 0) return null;
  const oi = inst.exports.backtrack(opsOff, tOffOff, tLoOff, tDataOff, N, M, D);
  const len = maxD - oi;
  const ops = new Uint8Array(len);
  ops.set(new Uint8Array(mem.buffer, opsOff + oi, len));
  return { ops, len, off: 0, dist: D };
}

function myers(a, b, idCount) {
  const N = a.length;
  const M = b.length;
  const maxD = N + M;
  if (N === 0 || M === 0) return myersJs(a, b, maxD);
  let Dub = computeDub(a, b, idCount);
  if (Dub < 0 || Dub > maxD) Dub = maxD;
  if (myersWasmInst && Dub <= 16384) {
    try {
      const r = myersWasm(a, b, Dub);
      if (r) return r;
    } catch (e) {
      // fall through to the JS implementation
    }
  }
  return myersJs(a, b, Dub);
}

function myersJs(a, b, Dub) {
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

function runV5(input) {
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

  return emitPatch(oldPrep, newPrep, mid, p, s);
}

function emitPatch(oldPrep, newPrep, mid, p, s) {
  const oldLines = oldPrep.pieces;
  const newLines = newPrep.pieces;
  const n = oldPrep.count;
  const m = newPrep.count;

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


/**
 * The full pipeline in WebAssembly: the texts are UTF-8 encoded (a
 * native, exact operation for well-formed strings) and the module
 * splits them into lines, interns the lines to ids on their bytes
 * (UTF-8 is injective, so byte equality is string equality), trims the
 * common prefix and suffix, computes the anchor distance bound, and
 * runs the same banded Myers search as the first module. Its backtrack
 * writes (kind, count) run segments instead of one op byte per line,
 * and the patch writer rebuilds the change runs from that list.
 * The module also writes the patch text; JS only decodes it.
 * Any input the pipeline cannot serve (ill-formed strings, an
 * empty middle, an oversized bound, an overflowing intern table,
 * a module error) falls back to runV5 above. The module's WAT source:
 *
 * ;; Pipeline core for solve.js: text splitting + line interning + the
 * ;; anchor distance bound, plus the banded Myers search and backtrack
 * ;; (the search functions are shared with myers.wat). All line identity
 * ;; work runs on the UTF-8 bytes of the texts: UTF-8 encoding is
 * ;; injective, so byte equality of lines is exactly string equality.
 * ;; Memory layout is chosen by the caller (byte offsets as parameters).
 * (module
 *   (memory (export "memory") 1)
 *   ;; Constant output fragments (offsets in the header comment of emit).
 *   (data (i32.const 0) "makefun-diff/1 old= new= hunks= deleted= inserted=%\n@ ")
 *   (global $nextId (mut i32) (i32.const 0))
 *
 *   ;; Byte equality of two memory ranges (8-byte bulk, 4-byte
 *   ;; remainder, byte tail).
 *   (func $memeq (param $p1 i32) (param $p2 i32) (param $len i32) (result i32)
 *     (local $i i32) (local $w i32)
 *     (local.set $w (i32.and (local.get $len) (i32.const -8)))
 *     (block $done
 *       (loop $lp
 *         (br_if $done (i32.ge_u (local.get $i) (local.get $w)))
 *         (if (i64.ne (i64.load (i32.add (local.get $p1) (local.get $i))) (i64.load (i32.add (local.get $p2) (local.get $i))))
 *           (then (return (i32.const 0))))
 *         (local.set $i (i32.add (local.get $i) (i32.const 8)))
 *         (br $lp)))
 *     (local.set $w (i32.and (local.get $len) (i32.const -4)))
 *     (block $done4
 *       (loop $lp4
 *         (br_if $done4 (i32.ge_u (local.get $i) (local.get $w)))
 *         (if (i32.ne (i32.load (i32.add (local.get $p1) (local.get $i))) (i32.load (i32.add (local.get $p2) (local.get $i))))
 *           (then (return (i32.const 0))))
 *         (local.set $i (i32.add (local.get $i) (i32.const 4)))
 *         (br $lp4)))
 *     (block $done2
 *       (loop $lp2
 *         (br_if $done2 (i32.ge_u (local.get $i) (local.get $len)))
 *         (if (i32.ne (i32.load8_u (i32.add (local.get $p1) (local.get $i))) (i32.load8_u (i32.add (local.get $p2) (local.get $i))))
 *           (then (return (i32.const 0))))
 *         (local.set $i (i32.add (local.get $i) (i32.const 1)))
 *         (br $lp2)))
 *     (i32.const 1))
 *
 *   ;; Fast word-mixing hash of a byte range (internal to one run only).
 *   (func $hash (param $p i32) (param $len i32) (result i32)
 *     (local $h i32) (local $i i32) (local $w i32)
 *     (local.set $h (i32.xor (i32.const 2166136261) (local.get $len)))
 *     (local.set $w (i32.and (local.get $len) (i32.const -4)))
 *     (block $done
 *       (loop $lp
 *         (br_if $done (i32.ge_u (local.get $i) (local.get $w)))
 *         (local.set $h (i32.mul (i32.xor (local.get $h) (i32.load (i32.add (local.get $p) (local.get $i)))) (i32.const 16777619)))
 *         (local.set $i (i32.add (local.get $i) (i32.const 4)))
 *         (br $lp)))
 *     (block $done2
 *       (loop $lp2
 *         (br_if $done2 (i32.ge_u (local.get $i) (local.get $len)))
 *         (local.set $h (i32.mul (i32.xor (local.get $h) (i32.load8_u (i32.add (local.get $p) (local.get $i)))) (i32.const 16777619)))
 *         (local.set $i (i32.add (local.get $i) (i32.const 1)))
 *         (br $lp2)))
 *     (i32.xor (local.get $h) (i32.shr_u (local.get $h) (i32.const 13))))
 *
 *   ;; Lines in one text: 0 for empty, else newline count + (ends with
 *   ;; newline ? 0 : 1). The scan works a word at a time: for
 *   ;; t = word ^ 0x0A0A0A0A, a byte of t is zero exactly where the word
 *   ;; has a newline, and ~(((t & 0x7F7F7F7F) + 0x7F7F7F7F) | t) has the
 *   ;; high bit set exactly at those bytes (the masked add cannot carry
 *   ;; between bytes, so this is exact per byte).
 *   (func $countText (param $base i32) (param $len i32) (result i32)
 *     (local $i i32) (local $c i32) (local $t i32)
 *     (if (i32.eqz (local.get $len)) (then (return (i32.const 0))))
 *     (block $done
 *       (loop $lp
 *         (br_if $done (i32.gt_u (i32.add (local.get $i) (i32.const 4)) (local.get $len)))
 *         (local.set $t (i32.xor (i32.load (i32.add (local.get $base) (local.get $i))) (i32.const 168430090)))
 *         (local.set $c (i32.add (local.get $c) (i32.popcnt (i32.and (i32.xor (i32.or (i32.add (i32.and (local.get $t) (i32.const 2139062143)) (i32.const 2139062143)) (local.get $t)) (i32.const -1)) (i32.const -2139062144)))))
 *         (local.set $i (i32.add (local.get $i) (i32.const 4)))
 *         (br $lp)))
 *     (block $done2
 *       (loop $lp2
 *         (br_if $done2 (i32.ge_u (local.get $i) (local.get $len)))
 *         (if (i32.eq (i32.load8_u (i32.add (local.get $base) (local.get $i))) (i32.const 10))
 *           (then (local.set $c (i32.add (local.get $c) (i32.const 1)))))
 *         (local.set $i (i32.add (local.get $i) (i32.const 1)))
 *         (br $lp2)))
 *     (if (i32.eq (i32.load8_u (i32.add (local.get $base) (i32.sub (local.get $len) (i32.const 1)))) (i32.const 10))
 *       (then (return (local.get $c))))
 *     (i32.add (local.get $c) (i32.const 1)))
 *
 *   (func (export "countLines") (param $inOld i32) (param $lenOld i32) (param $inNew i32) (param $lenNew i32) (result i32)
 *     (i32.add (call $countText (local.get $inOld) (local.get $lenOld)) (call $countText (local.get $inNew) (local.get $lenNew))))
 *
 *   ;; Split one text into lines and intern them (hash and table probe
 *   ;; inlined); writes ids (2*piece+hasNl), absolute line start pointers
 *   ;; and line lengths; ends with the sentinel. The newline scan works a
 *   ;; word at a time with the exact per-byte mask described above; the
 *   ;; line hash samples the first, middle and last words of the line and
 *   ;; every table hit is verified byte for byte, so distinct lines never
 *   ;; share an id.
 *   (func $splitText (param $base i32) (param $len i32) (param $ids i32) (param $offs i32) (param $lens i32)
 *                    (param $htId i32) (param $htPtr i32) (param $htLen i32) (param $mask i32) (param $sentinel i32)
 *                    (param $cnt i32) (param $epoch i32) (param $flag i32) (result i32)
 *     (local $pos i32) (local $start i32) (local $end i32) (local $hasNl i32) (local $idx i32)
 *     (local $ll i32) (local $h i32) (local $bi i32) (local $w i32) (local $t i32)
 *     (local $slot i32) (local $soff i32) (local $hid i32) (local $pid i32) (local $abs i32)
 *     (local $lid i32) (local $cp i32) (local $probes i32)
 *     (local $w8 i64) (local $t8 i64) (local $m8 i64)
 *     (block $outerDone
 *       (loop $outer
 *         (br_if $outerDone (i32.ge_u (local.get $start) (local.get $len)))
 *         ;; find the end of this line: first newline at/after start
 *         (local.set $end (local.get $len))
 *         (local.set $hasNl (i32.const 0))
 *         (local.set $pos (local.get $start))
 *         (block $scanDone
 *           (loop $scanW
 *             (br_if $scanDone (i32.gt_u (i32.add (local.get $pos) (i32.const 8)) (local.get $len)))
 *             (local.set $w8 (i64.load (i32.add (local.get $base) (local.get $pos))))
 *             (local.set $t8 (i64.xor (local.get $w8) (i64.const 0x0A0A0A0A0A0A0A0A)))
 *             (local.set $m8 (i64.and (i64.xor (i64.or (i64.add (i64.and (local.get $t8) (i64.const 0x7F7F7F7F7F7F7F7F)) (i64.const 0x7F7F7F7F7F7F7F7F)) (local.get $t8)) (i64.const -1)) (i64.const 0x8080808080808080)))
 *             (if (i64.ne (local.get $m8) (i64.const 0))
 *               (then
 *                 (local.set $end (i32.add (local.get $pos) (i32.wrap_i64 (i64.shr_u (i64.ctz (local.get $m8)) (i64.const 3)))))
 *                 (local.set $hasNl (i32.const 1))
 *                 (br $scanDone)))
 *             (local.set $pos (i32.add (local.get $pos) (i32.const 8)))
 *             (br $scanW)))
 *         (if (i32.eqz (local.get $hasNl))
 *           (then
 *             (block $scanBDone
 *               (loop $scanB
 *                 (br_if $scanBDone (i32.ge_u (local.get $pos) (local.get $len)))
 *                 (if (i32.eq (i32.load8_u (i32.add (local.get $base) (local.get $pos))) (i32.const 10))
 *                   (then
 *                     (local.set $end (local.get $pos))
 *                     (local.set $hasNl (i32.const 1))
 *                     (br $scanBDone)))
 *                 (local.set $pos (i32.add (local.get $pos) (i32.const 1)))
 *                 (br $scanB)))))
 *         ;; intern the line [start, end)
 *         (local.set $ll (i32.sub (local.get $end) (local.get $start)))
 *         (local.set $abs (i32.add (local.get $base) (local.get $start)))
 *         (if (i32.ge_u (local.get $ll) (i32.const 4))
 *           (then
 *             (local.set $h (i32.mul (i32.xor (i32.load (local.get $abs)) (local.get $ll)) (i32.const 16777619)))
 *             (local.set $h (i32.mul (i32.xor (local.get $h) (i32.load (i32.add (local.get $abs) (i32.and (i32.shr_u (local.get $ll) (i32.const 1)) (i32.const -4))))) (i32.const 3266489917)))
 *             (local.set $h (i32.mul (i32.xor (local.get $h) (i32.load (i32.add (local.get $abs) (i32.sub (local.get $ll) (i32.const 4))))) (i32.const 668265263))))
 *           (else
 *             (local.set $h (i32.xor (i32.const 2166136261) (local.get $ll)))
 *             (local.set $bi (i32.const 0))
 *             (block $hdone
 *               (loop $hlp
 *                 (br_if $hdone (i32.ge_u (local.get $bi) (local.get $ll)))
 *                 (local.set $h (i32.mul (i32.xor (local.get $h) (i32.load8_u (i32.add (local.get $abs) (local.get $bi)))) (i32.const 16777619)))
 *                 (local.set $bi (i32.add (local.get $bi) (i32.const 1)))
 *                 (br $hlp)))))
 *         (local.set $h (i32.xor (local.get $h) (i32.shr_u (local.get $h) (i32.const 13))))
 *         (local.set $slot (i32.and (local.get $h) (local.get $mask)))
 *         (local.set $probes (i32.const 1))
 *         (block $found
 *           (loop $probe
 *             (local.set $soff (i32.shl (local.get $slot) (i32.const 2)))
 *             (local.set $hid (i32.load (i32.add (local.get $htId) (local.get $soff))))
 *             (if (i32.eq (local.get $hid) (i32.const -1))
 *               (then
 *                 (local.set $pid (global.get $nextId))
 *                 (i32.store (i32.add (local.get $htId) (local.get $soff)) (local.get $pid))
 *                 (i32.store (i32.add (local.get $htPtr) (local.get $soff)) (local.get $abs))
 *                 (i32.store (i32.add (local.get $htLen) (local.get $soff)) (local.get $ll))
 *                 (global.set $nextId (i32.add (global.get $nextId) (i32.const 1)))
 *                 (br $found)))
 *             (if (i32.and (i32.eq (i32.load (i32.add (local.get $htLen) (local.get $soff))) (local.get $ll))
 *                          (call $memeq (i32.load (i32.add (local.get $htPtr) (local.get $soff))) (local.get $abs) (local.get $ll)))
 *               (then
 *                 (local.set $pid (local.get $hid))
 *                 (br $found)))
 *             (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (local.get $mask)))
 *             (local.set $probes (i32.add (local.get $probes) (i32.const 1)))
 *             (if (i32.gt_u (local.get $probes) (i32.add (local.get $mask) (i32.const 1)))
 *               (then
 *                 (i32.store (local.get $flag) (i32.const 1))
 *                 (return (i32.const -1))))
 *             (br $probe)))
 *         (i32.store (i32.add (local.get $offs) (i32.mul (local.get $idx) (i32.const 4))) (local.get $abs))
 *         (i32.store (i32.add (local.get $lens) (i32.mul (local.get $idx) (i32.const 4))) (local.get $ll))
 *         (local.set $lid (i32.add (i32.mul (local.get $pid) (i32.const 2)) (local.get $hasNl)))
 *         (i32.store (i32.add (local.get $ids) (i32.mul (local.get $idx) (i32.const 4))) (local.get $lid))
 *         (local.set $cp (i32.add (local.get $cnt) (i32.mul (local.get $lid) (i32.const 8))))
 *         (if (i32.ne (i32.load (i32.add (local.get $cp) (i32.const 4))) (local.get $epoch))
 *           (then
 *             (i32.store (i32.add (local.get $cp) (i32.const 4)) (local.get $epoch))
 *             (i32.store (local.get $cp) (i32.const 1)))
 *           (else
 *             (i32.store (local.get $cp) (i32.add (i32.load (local.get $cp)) (i32.const 1)))))
 *         (local.set $idx (i32.add (local.get $idx) (i32.const 1)))
 *         (local.set $start (i32.add (local.get $end) (local.get $hasNl)))
 *         (br $outer)))
 *     (i32.store (i32.add (local.get $ids) (i32.mul (local.get $idx) (i32.const 4))) (local.get $sentinel))
 *     (local.get $idx))
 *
 *   ;; Split + intern both texts, then trim the common prefix/suffix of ids.
 *   ;; out (i32 x5): n, m, prefix, suffix, idCount.
 *   (func (export "splitIntern") (param $inOld i32) (param $lenOld i32) (param $inNew i32) (param $lenNew i32)
 *       (param $aIds i32) (param $offA i32) (param $lenA i32) (param $bIds i32) (param $offB i32) (param $lenB i32)
 *       (param $htId i32) (param $htPtr i32) (param $htLen i32) (param $tableSize i32) (param $out i32)
 *       (param $cntA i32) (param $cntB i32) (param $epoch i32)
 *     (local $mask i32) (local $n i32) (local $m i32) (local $p i32) (local $s i32) (local $bad i32)
 *     (local.set $mask (i32.sub (local.get $tableSize) (i32.const 1)))
 *     (global.set $nextId (i32.const 0))
 *     (i32.store (i32.add (local.get $out) (i32.const 20)) (i32.const 0))
 *     (memory.fill (local.get $htId) (i32.const 255) (i32.mul (local.get $tableSize) (i32.const 4)))
 *     (local.set $n (call $splitText (local.get $inOld) (local.get $lenOld) (local.get $aIds) (local.get $offA) (local.get $lenA) (local.get $htId) (local.get $htPtr) (local.get $htLen) (local.get $mask) (i32.const -1) (local.get $cntA) (local.get $epoch) (i32.add (local.get $out) (i32.const 20))))
 *     (local.set $bad (i32.eq (local.get $n) (i32.const -1)))
 *     (if (i32.eqz (local.get $bad))
 *       (then
 *         (local.set $m (call $splitText (local.get $inNew) (local.get $lenNew) (local.get $bIds) (local.get $offB) (local.get $lenB) (local.get $htId) (local.get $htPtr) (local.get $htLen) (local.get $mask) (i32.const -2) (local.get $cntB) (local.get $epoch) (i32.add (local.get $out) (i32.const 20))))
 *         (local.set $bad (i32.eq (local.get $m) (i32.const -1)))))
 *     (if (local.get $bad)
 *       (then
 *         (i32.store (local.get $out) (i32.const 0))
 *         (i32.store (i32.add (local.get $out) (i32.const 4)) (i32.const 0))
 *         (i32.store (i32.add (local.get $out) (i32.const 8)) (i32.const 0))
 *         (i32.store (i32.add (local.get $out) (i32.const 12)) (i32.const 0))
 *         (i32.store (i32.add (local.get $out) (i32.const 16)) (i32.const 0)))
 *       (else
 *     (block $pdone
 *       (loop $plp
 *         (br_if $pdone (i32.ge_u (local.get $p) (local.get $n)))
 *         (br_if $pdone (i32.ge_u (local.get $p) (local.get $m)))
 *         (br_if $pdone (i32.ne (i32.load (i32.add (local.get $aIds) (i32.mul (local.get $p) (i32.const 4)))) (i32.load (i32.add (local.get $bIds) (i32.mul (local.get $p) (i32.const 4))))))
 *         (local.set $p (i32.add (local.get $p) (i32.const 1)))
 *         (br $plp)))
 *     (block $sdone
 *       (loop $slp
 *         (br_if $sdone (i32.ge_u (local.get $s) (i32.sub (local.get $n) (local.get $p))))
 *         (br_if $sdone (i32.ge_u (local.get $s) (i32.sub (local.get $m) (local.get $p))))
 *         (br_if $sdone (i32.ne (i32.load (i32.add (local.get $aIds) (i32.mul (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $s)) (i32.const 4)))) (i32.load (i32.add (local.get $bIds) (i32.mul (i32.sub (i32.sub (local.get $m) (i32.const 1)) (local.get $s)) (i32.const 4))))))
 *         (local.set $s (i32.add (local.get $s) (i32.const 1)))
 *         (br $slp)))
 *     (i32.store (local.get $out) (local.get $n))
 *     (i32.store (i32.add (local.get $out) (i32.const 4)) (local.get $m))
 *     (i32.store (i32.add (local.get $out) (i32.const 8)) (local.get $p))
 *     (i32.store (i32.add (local.get $out) (i32.const 12)) (local.get $s))
 *     (i32.store (i32.add (local.get $out) (i32.const 16)) (i32.mul (global.get $nextId) (i32.const 2))))))
 *
 *   ;; Distance-only Myers on a[a0..a1) vs b[b0..b1), scratch V. Exact.
 *   (func $distScratch (param $a i32) (param $b i32) (param $a0 i32) (param $a1 i32) (param $b0 i32) (param $b1 i32) (param $V i32) (result i32)
 *     (local $N i32) (local $M i32) (local $maxD i32) (local $off i32) (local $d i32)
 *     (local $j i32) (local $k i32) (local $vDown i32) (local $vRight i32) (local $delX i32) (local $x i32) (local $y i32)
 *     (local $delOk i32) (local $insOk i32) (local $i i32)
 *     (local.set $N (i32.sub (local.get $a1) (local.get $a0)))
 *     (local.set $M (i32.sub (local.get $b1) (local.get $b0)))
 *     (local.set $maxD (i32.add (local.get $N) (local.get $M)))
 *     (local.set $off (local.get $maxD))
 *     (block $fdone
 *       (loop $flp
 *         (br_if $fdone (i32.gt_s (local.get $i) (i32.mul (i32.const 2) (local.get $maxD))))
 *         (i32.store (i32.add (local.get $V) (i32.mul (local.get $i) (i32.const 4))) (i32.const -2))
 *         (local.set $i (i32.add (local.get $i) (i32.const 1)))
 *         (br $flp)))
 *     (i32.store (i32.add (local.get $V) (i32.mul (i32.add (local.get $off) (i32.const 1)) (i32.const 4))) (i32.const 0))
 *     (block $done
 *       (loop $levels
 *         (br_if $done (i32.gt_s (local.get $d) (local.get $maxD)))
 *         (local.set $j (i32.sub (local.get $off) (local.get $d)))
 *         (local.set $vDown (i32.load (i32.add (local.get $V) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4)))))
 *         (local.set $k (i32.sub (i32.const 0) (local.get $d)))
 *         (block $rowDone
 *           (loop $cols
 *             (br_if $rowDone (i32.gt_s (local.get $k) (local.get $d)))
 *             (local.set $vRight (i32.load (i32.add (local.get $V) (i32.mul (i32.add (local.get $j) (i32.const 1)) (i32.const 4)))))
 *             (local.set $delX (i32.add (local.get $vDown) (i32.const 1)))
 *             (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight))))
 *             (local.set $y (i32.sub (local.get $x) (local.get $k)))
 *             (if (i32.or (i32.gt_u (local.get $x) (local.get $N)) (i32.gt_s (local.get $y) (local.get $M)))
 *               (then
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0)) (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight)))))
 *                   (else
 *                     (if (local.get $delOk)
 *                       (then (local.set $x (i32.add (local.get $vDown) (i32.const 1))))
 *                       (else
 *                         (if (local.get $insOk)
 *                           (then (local.set $x (local.get $vRight)))
 *                           (else
 *                             (i32.store (i32.add (local.get $V) (i32.mul (local.get $j) (i32.const 4))) (i32.const -2))
 *                             (local.set $vDown (local.get $vRight))
 *                             (local.set $k (i32.add (local.get $k) (i32.const 2)))
 *                             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *                             (br $cols)
 *                           ))))))
 *                 (local.set $y (i32.sub (local.get $x) (local.get $k)))))
 *             (block $snDone
 *               (loop $sn
 *                 (br_if $snDone (i32.ge_s (local.get $x) (local.get $N)))
 *                 (br_if $snDone (i32.ge_s (local.get $y) (local.get $M)))
 *                 (br_if $snDone (i32.ne (i32.load (i32.add (local.get $a) (i32.mul (i32.add (local.get $a0) (local.get $x)) (i32.const 4)))) (i32.load (i32.add (local.get $b) (i32.mul (i32.add (local.get $b0) (local.get $y)) (i32.const 4))))))
 *                 (local.set $x (i32.add (local.get $x) (i32.const 1)))
 *                 (local.set $y (i32.add (local.get $y) (i32.const 1)))
 *                 (br $sn)))
 *             (i32.store (i32.add (local.get $V) (i32.mul (local.get $j) (i32.const 4))) (local.get $x))
 *             (local.set $vDown (local.get $vRight))
 *             (if (i32.and (i32.eq (local.get $x) (local.get $N)) (i32.eq (local.get $y) (local.get $M)))
 *               (then (return (local.get $d))))
 *             (local.set $k (i32.add (local.get $k) (i32.const 2)))
 *             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *             (br $cols)))
 *         (local.set $d (i32.add (local.get $d) (i32.const 1)))
 *         (br $levels)))
 *     (local.get $maxD))
 *
 *   ;; Exact distance of one anchor-free segment, cheap paths first.
 *   (func $segDist (param $a i32) (param $b i32) (param $a0 i32) (param $a1 i32) (param $b0 i32) (param $b1 i32) (param $V i32) (param $rowA i32) (param $rowB i32) (result i32)
 *     (local $sn i32) (local $sm i32) (local $i i32) (local $j i32) (local $av i32)
 *     (local $rPrev i32) (local $rCur i32) (local $tmp i32) (local $lcs i32)
 *     (block $t1done
 *       (loop $t1
 *         (br_if $t1done (i32.ge_s (local.get $a0) (local.get $a1)))
 *         (br_if $t1done (i32.ge_s (local.get $b0) (local.get $b1)))
 *         (br_if $t1done (i32.ne (i32.load (i32.add (local.get $a) (i32.mul (local.get $a0) (i32.const 4)))) (i32.load (i32.add (local.get $b) (i32.mul (local.get $b0) (i32.const 4))))))
 *         (local.set $a0 (i32.add (local.get $a0) (i32.const 1)))
 *         (local.set $b0 (i32.add (local.get $b0) (i32.const 1)))
 *         (br $t1)))
 *     (block $t2done
 *       (loop $t2
 *         (br_if $t2done (i32.le_s (local.get $a1) (local.get $a0)))
 *         (br_if $t2done (i32.le_s (local.get $b1) (local.get $b0)))
 *         (br_if $t2done (i32.ne (i32.load (i32.add (local.get $a) (i32.mul (i32.sub (local.get $a1) (i32.const 1)) (i32.const 4)))) (i32.load (i32.add (local.get $b) (i32.mul (i32.sub (local.get $b1) (i32.const 1)) (i32.const 4))))))
 *         (local.set $a1 (i32.sub (local.get $a1) (i32.const 1)))
 *         (local.set $b1 (i32.sub (local.get $b1) (i32.const 1)))
 *         (br $t2)))
 *     (local.set $sn (i32.sub (local.get $a1) (local.get $a0)))
 *     (local.set $sm (i32.sub (local.get $b1) (local.get $b0)))
 *     (if (i32.eqz (local.get $sn)) (then (return (local.get $sm))))
 *     (if (i32.eqz (local.get $sm)) (then (return (local.get $sn))))
 *     (if (i32.and (i32.le_s (local.get $sn) (i32.const 48)) (i32.le_s (local.get $sm) (i32.const 48)))
 *       (then
 *         (local.set $rPrev (local.get $rowA))
 *         (local.set $rCur (local.get $rowB))
 *         (local.set $i (i32.const 0))
 *         (block $zdone
 *           (loop $zlp
 *             (br_if $zdone (i32.gt_s (local.get $i) (local.get $sm)))
 *             (i32.store (i32.add (local.get $rPrev) (i32.mul (local.get $i) (i32.const 4))) (i32.const 0))
 *             (local.set $i (i32.add (local.get $i) (i32.const 1)))
 *             (br $zlp)))
 *         (local.set $i (i32.const 1))
 *         (block $idone
 *           (loop $ilp
 *             (br_if $idone (i32.gt_s (local.get $i) (local.get $sn)))
 *             (i32.store (local.get $rCur) (i32.const 0))
 *             (local.set $av (i32.load (i32.add (local.get $a) (i32.mul (i32.add (local.get $a0) (i32.sub (local.get $i) (i32.const 1))) (i32.const 4)))))
 *             (local.set $j (i32.const 1))
 *             (block $jdone
 *               (loop $jlp
 *                 (br_if $jdone (i32.gt_s (local.get $j) (local.get $sm)))
 *                 (if (i32.eq (local.get $av) (i32.load (i32.add (local.get $b) (i32.mul (i32.add (local.get $b0) (i32.sub (local.get $j) (i32.const 1))) (i32.const 4)))))
 *                   (then (i32.store (i32.add (local.get $rCur) (i32.mul (local.get $j) (i32.const 4))) (i32.add (i32.load (i32.add (local.get $rPrev) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4)))) (i32.const 1))))
 *                   (else (i32.store (i32.add (local.get $rCur) (i32.mul (local.get $j) (i32.const 4)))
 *                           (select (i32.load (i32.add (local.get $rPrev) (i32.mul (local.get $j) (i32.const 4)))) (i32.load (i32.add (local.get $rCur) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4))))
 *                                   (i32.ge_s (i32.load (i32.add (local.get $rPrev) (i32.mul (local.get $j) (i32.const 4)))) (i32.load (i32.add (local.get $rCur) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4)))))))))
 *                 (local.set $j (i32.add (local.get $j) (i32.const 1)))
 *                 (br $jlp)))
 *             (local.set $tmp (local.get $rPrev))
 *             (local.set $rPrev (local.get $rCur))
 *             (local.set $rCur (local.get $tmp))
 *             (local.set $i (i32.add (local.get $i) (i32.const 1)))
 *             (br $ilp)))
 *         (local.set $lcs (i32.load (i32.add (local.get $rPrev) (i32.mul (local.get $sm) (i32.const 4)))))
 *         (return (i32.sub (i32.add (local.get $sn) (local.get $sm)) (i32.mul (i32.const 2) (local.get $lcs))))))
 *     (if (i32.le_s (i32.add (local.get $sn) (local.get $sm)) (i32.const 500))
 *       (then (return (call $distScratch (local.get $a) (local.get $b) (local.get $a0) (local.get $a1) (local.get $b0) (local.get $b1) (local.get $V)))))
 *     (i32.add (local.get $sn) (local.get $sm)))
 *
 *   ;; The anchor upper bound on the edit distance of a[0..N) vs b[0..M):
 *   ;; a genuine script length, hence >= the true distance; -1 if none.
 *   (func (export "dub") (param $a i32) (param $b i32) (param $N i32) (param $M i32) (param $idCount i32)
 *       (param $cntA i32) (param $cntB i32) (param $posB i32) (param $candI i32) (param $candJ i32)
 *       (param $tails i32) (param $tailsIdx i32) (param $prev i32) (param $ancI i32) (param $ancJ i32)
 *       (param $scratchV i32) (param $rowA i32) (param $rowB i32) (param $epoch i32) (result i32)
 *     (local $i i32) (local $j i32) (local $id i32) (local $P i32) (local $L i32) (local $t i32)
 *     (local $cpA i32) (local $cpB i32) (local $valA i32) (local $valB i32)
 *     (local $lo i32) (local $hi i32) (local $mid i32) (local $s i32) (local $Dub i32) (local $pi i32) (local $pj i32) (local $ai i32) (local $aj i32)
 *     (memory.fill (local.get $posB) (i32.const 0) (i32.mul (local.get $idCount) (i32.const 4)))
 *     (local.set $j (i32.const 0))
 *     (block $d3 (loop $l3
 *       (br_if $d3 (i32.ge_s (local.get $j) (local.get $M)))
 *       (local.set $id (i32.load (i32.add (local.get $b) (i32.mul (local.get $j) (i32.const 4)))))
 *       (local.set $cpB (i32.add (local.get $cntB) (i32.mul (local.get $id) (i32.const 8))))
 *       (local.set $valB (select (i32.load (local.get $cpB)) (i32.const 0) (i32.eq (i32.load (i32.add (local.get $cpB) (i32.const 4))) (local.get $epoch))))
 *       (if (i32.eq (local.get $valB) (i32.const 1))
 *         (then (i32.store (i32.add (local.get $posB) (i32.mul (local.get $id) (i32.const 4))) (i32.add (local.get $j) (i32.const 1)))))
 *       (local.set $j (i32.add (local.get $j) (i32.const 1)))
 *       (br $l3)))
 *     (local.set $i (i32.const 0))
 *     (block $d4 (loop $l4
 *       (br_if $d4 (i32.ge_s (local.get $i) (local.get $N)))
 *       (local.set $id (i32.load (i32.add (local.get $a) (i32.mul (local.get $i) (i32.const 4)))))
 *       (local.set $cpA (i32.add (local.get $cntA) (i32.mul (local.get $id) (i32.const 8))))
 *       (local.set $valA (select (i32.load (local.get $cpA)) (i32.const 0) (i32.eq (i32.load (i32.add (local.get $cpA) (i32.const 4))) (local.get $epoch))))
 *       (local.set $cpB (i32.add (local.get $cntB) (i32.mul (local.get $id) (i32.const 8))))
 *       (local.set $valB (select (i32.load (local.get $cpB)) (i32.const 0) (i32.eq (i32.load (i32.add (local.get $cpB) (i32.const 4))) (local.get $epoch))))
 *       (if (i32.and (i32.eq (local.get $valA) (i32.const 1))
 *                    (i32.eq (local.get $valB) (i32.const 1)))
 *         (then
 *           (i32.store (i32.add (local.get $candI) (i32.mul (local.get $P) (i32.const 4))) (local.get $i))
 *           (i32.store (i32.add (local.get $candJ) (i32.mul (local.get $P) (i32.const 4))) (i32.sub (i32.load (i32.add (local.get $posB) (i32.mul (local.get $id) (i32.const 4)))) (i32.const 1)))
 *           (local.set $P (i32.add (local.get $P) (i32.const 1)))))
 *       (local.set $i (i32.add (local.get $i) (i32.const 1)))
 *       (br $l4)))
 *     (if (i32.lt_s (local.get $P) (i32.const 8)) (then (return (i32.const -1))))
 *     ;; LIS over candJ (patience), with prev links
 *     (local.set $t (i32.const 0))
 *     (block $d5 (loop $l5
 *       (br_if $d5 (i32.ge_s (local.get $t) (local.get $P)))
 *       (local.set $j (i32.load (i32.add (local.get $candJ) (i32.mul (local.get $t) (i32.const 4)))))
 *       (local.set $lo (i32.const 0))
 *       (local.set $hi (local.get $L))
 *       (block $bd (loop $bl
 *         (br_if $bd (i32.ge_s (local.get $lo) (local.get $hi)))
 *         (local.set $mid (i32.shr_u (i32.add (local.get $lo) (local.get $hi)) (i32.const 1)))
 *         (if (i32.lt_s (i32.load (i32.add (local.get $tails) (i32.mul (local.get $mid) (i32.const 4)))) (local.get $j))
 *           (then (local.set $lo (i32.add (local.get $mid) (i32.const 1))))
 *           (else (local.set $hi (local.get $mid))))
 *         (br $bl)))
 *       (if (i32.gt_s (local.get $lo) (i32.const 0))
 *         (then (i32.store (i32.add (local.get $prev) (i32.mul (local.get $t) (i32.const 4))) (i32.load (i32.add (local.get $tailsIdx) (i32.mul (i32.sub (local.get $lo) (i32.const 1)) (i32.const 4))))))
 *         (else (i32.store (i32.add (local.get $prev) (i32.mul (local.get $t) (i32.const 4))) (i32.const -1))))
 *       (i32.store (i32.add (local.get $tails) (i32.mul (local.get $lo) (i32.const 4))) (local.get $j))
 *       (i32.store (i32.add (local.get $tailsIdx) (i32.mul (local.get $lo) (i32.const 4))) (local.get $t))
 *       (if (i32.eq (local.get $lo) (local.get $L)) (then (local.set $L (i32.add (local.get $L) (i32.const 1)))))
 *       (local.set $t (i32.add (local.get $t) (i32.const 1)))
 *       (br $l5)))
 *     (local.set $t (i32.const -1))
 *     (if (i32.gt_s (local.get $L) (i32.const 0))
 *       (then (local.set $t (i32.load (i32.add (local.get $tailsIdx) (i32.mul (i32.sub (local.get $L) (i32.const 1)) (i32.const 4)))))))
 *     (local.set $s (i32.sub (local.get $L) (i32.const 1)))
 *     (block $d6 (loop $l6
 *       (br_if $d6 (i32.lt_s (local.get $s) (i32.const 0)))
 *       (i32.store (i32.add (local.get $ancI) (i32.mul (local.get $s) (i32.const 4))) (i32.load (i32.add (local.get $candI) (i32.mul (local.get $t) (i32.const 4)))))
 *       (i32.store (i32.add (local.get $ancJ) (i32.mul (local.get $s) (i32.const 4))) (i32.load (i32.add (local.get $candJ) (i32.mul (local.get $t) (i32.const 4)))))
 *       (local.set $t (i32.load (i32.add (local.get $prev) (i32.mul (local.get $t) (i32.const 4)))))
 *       (local.set $s (i32.sub (local.get $s) (i32.const 1)))
 *       (br $l6)))
 *     (local.set $pi (i32.const -1))
 *     (local.set $pj (i32.const -1))
 *     (local.set $s (i32.const 0))
 *     (block $d7 (loop $l7
 *       (br_if $d7 (i32.gt_s (local.get $s) (local.get $L)))
 *       (if (i32.lt_s (local.get $s) (local.get $L))
 *         (then
 *           (local.set $ai (i32.load (i32.add (local.get $ancI) (i32.mul (local.get $s) (i32.const 4)))))
 *           (local.set $aj (i32.load (i32.add (local.get $ancJ) (i32.mul (local.get $s) (i32.const 4))))))
 *         (else
 *           (local.set $ai (local.get $N))
 *           (local.set $aj (local.get $M))))
 *       (local.set $Dub (i32.add (local.get $Dub) (call $segDist (local.get $a) (local.get $b) (i32.add (local.get $pi) (i32.const 1)) (local.get $ai) (i32.add (local.get $pj) (i32.const 1)) (local.get $aj) (local.get $scratchV) (local.get $rowA) (local.get $rowB))))
 *       (if (i32.gt_s (local.get $Dub) (i32.add (local.get $N) (local.get $M))) (then (return (i32.const -1))))
 *       (local.set $pi (local.get $ai))
 *       (local.set $pj (local.get $aj))
 *       (local.set $s (i32.add (local.get $s) (i32.const 1)))
 *       (br $l7)))
 *     (local.get $Dub))
 *
 *
 *   ;; Decimal number writing: digits are built backwards into a 16-byte
 *   ;; scratch at $numBuf, then copied to $out; returns the new $out.
 *   (func $writenum (param $out i32) (param $numBuf i32) (param $v i32) (result i32)
 *     (local $pos i32)
 *     (local.set $pos (i32.add (local.get $numBuf) (i32.const 16)))
 *     (block $done
 *       (loop $lp
 *         (local.set $pos (i32.sub (local.get $pos) (i32.const 1)))
 *         (i32.store8 (local.get $pos) (i32.add (i32.const 48) (i32.rem_u (local.get $v) (i32.const 10))))
 *         (local.set $v (i32.div_u (local.get $v) (i32.const 10)))
 *         (br_if $done (i32.eqz (local.get $v)))
 *         (br $lp)))
 *     (memory.copy (local.get $out) (local.get $pos) (i32.sub (i32.add (local.get $numBuf) (i32.const 16)) (local.get $pos)))
 *     (i32.add (local.get $out) (i32.sub (i32.add (local.get $numBuf) (i32.const 16)) (local.get $pos))))
 *
 *   ;; One patch body line: prefix char, the line bytes, a newline, and
 *   ;; the no-trailing-newline marker when the line is bare.
 *   ;; Returns the new output pointer.
 *   (func $emitLineW (param $out i32) (param $ch i32) (param $ptr i32) (param $len i32) (param $hasNl i32) (result i32)
 *     (i32.store8 (local.get $out) (local.get $ch))
 *     (memory.copy (i32.add (local.get $out) (i32.const 1)) (local.get $ptr) (local.get $len))
 *     (local.set $out (i32.add (local.get $out) (i32.add (local.get $len) (i32.const 1))))
 *     (i32.store8 (local.get $out) (i32.const 10))
 *     (local.set $out (i32.add (local.get $out) (i32.const 1)))
 *     (if (i32.eqz (local.get $hasNl))
 *       (then
 *         (memory.copy (local.get $out) (i32.const 50) (i32.const 2))
 *         (local.set $out (i32.add (local.get $out) (i32.const 2)))))
 *     (local.get $out))
 *
 *   ;; Assemble the whole patch text into memory at $outBase and return
 *   ;; its byte length. $ops holds the full op list (0 equal, 1 delete,
 *   ;; 2 insert); line ranges come from the split arrays; $oldBare /
 *   ;; $newBare say whether the last line of each text lacks a newline.
 *   ;; Constants: 0:"makefun-diff/1 old=" (19), 19:" new=" (5),
 *   ;; 24:" hunks=" (7), 31:" deleted=" (9), 40:" inserted=" (10),
 *   ;; 50:"%\n" (2), 52:"@ " (2).
 *   ;; $runs is scratch for 5 i32 per run: start, oldStart, del, newStart, ins.
 *   (func (export "emit") (param $ops i32) (param $totalOps i32) (param $n i32) (param $m i32)
 *       (param $offA i32) (param $lenA i32) (param $offB i32) (param $lenB i32)
 *       (param $oldBare i32) (param $newBare i32) (param $runs i32) (param $numBuf i32) (param $outBase i32) (result i32)
 *     (local $t i32) (local $oi i32) (local $nj i32) (local $deleted i32) (local $inserted i32) (local $nruns i32)
 *     (local $start i32) (local $oldStart i32) (local $newStart i32) (local $del i32) (local $ins i32)
 *     (local $rp i32) (local $nhunks i32) (local $prevEnd i32) (local $out i32)
 *     (local $r i32) (local $rEnd i32) (local $ri i32) (local $q i32)
 *     (local $fOldStart i32) (local $fDel i32) (local $fNewStart i32)
 *     (local $lOldStart i32) (local $lDel i32) (local $lNewStart i32) (local $lIns i32)
 *     (local $before i32) (local $after i32) (local $hOldStart i32) (local $hOldEnd i32) (local $hNewStart i32) (local $hNewEnd i32)
 *     (local $ci i32) (local $cj i32) (local $gap i32) (local $runOff i32) (local $nextOff i32)
 *     ;; pass 1: runs
 *     (block $p1done
 *       (loop $p1
 *         (br_if $p1done (i32.ge_u (local.get $t) (local.get $totalOps)))
 *         (if (i32.eqz (i32.load8_u (i32.add (local.get $ops) (local.get $t))))
 *           (then
 *             (local.set $oi (i32.add (local.get $oi) (i32.const 1)))
 *             (local.set $nj (i32.add (local.get $nj) (i32.const 1)))
 *             (local.set $t (i32.add (local.get $t) (i32.const 1))))
 *           (else
 *             (local.set $start (local.get $t))
 *             (local.set $oldStart (local.get $oi))
 *             (local.set $newStart (local.get $nj))
 *             (local.set $del (i32.const 0))
 *             (local.set $ins (i32.const 0))
 *             (block $rdone
 *               (loop $rlp
 *                 (br_if $rdone (i32.ge_u (local.get $t) (local.get $totalOps)))
 *                 (br_if $rdone (i32.eqz (i32.load8_u (i32.add (local.get $ops) (local.get $t)))))
 *                 (if (i32.eq (i32.load8_u (i32.add (local.get $ops) (local.get $t))) (i32.const 1))
 *                   (then
 *                     (local.set $del (i32.add (local.get $del) (i32.const 1)))
 *                     (local.set $oi (i32.add (local.get $oi) (i32.const 1))))
 *                   (else
 *                     (local.set $ins (i32.add (local.get $ins) (i32.const 1)))
 *                     (local.set $nj (i32.add (local.get $nj) (i32.const 1)))))
 *                 (local.set $t (i32.add (local.get $t) (i32.const 1)))
 *                 (br $rlp)))
 *             (local.set $deleted (i32.add (local.get $deleted) (local.get $del)))
 *             (local.set $inserted (i32.add (local.get $inserted) (local.get $ins)))
 *             (local.set $rp (i32.add (local.get $runs) (i32.mul (local.get $nruns) (i32.const 20))))
 *             (i32.store (local.get $rp) (local.get $start))
 *             (i32.store (i32.add (local.get $rp) (i32.const 4)) (local.get $oldStart))
 *             (i32.store (i32.add (local.get $rp) (i32.const 8)) (local.get $del))
 *             (i32.store (i32.add (local.get $rp) (i32.const 12)) (local.get $newStart))
 *             (i32.store (i32.add (local.get $rp) (i32.const 16)) (local.get $ins))
 *             (local.set $nruns (i32.add (local.get $nruns) (i32.const 1)))))
 *         (br $p1)))
 *     ;; count hunks (gap of kept old lines between runs <= 6 merges)
 *     (local.set $prevEnd (i32.const -100))
 *     (local.set $r (i32.const 0))
 *     (block $hcdone
 *       (loop $hc
 *         (br_if $hcdone (i32.ge_u (local.get $r) (local.get $nruns)))
 *         (local.set $rp (i32.add (local.get $runs) (i32.mul (local.get $r) (i32.const 20))))
 *         (local.set $oldStart (i32.load (i32.add (local.get $rp) (i32.const 4))))
 *         (if (i32.gt_s (i32.sub (local.get $oldStart) (local.get $prevEnd)) (i32.const 6))
 *           (then (local.set $nhunks (i32.add (local.get $nhunks) (i32.const 1)))))
 *         (local.set $prevEnd (i32.add (local.get $oldStart) (i32.load (i32.add (local.get $rp) (i32.const 8)))))
 *         (local.set $r (i32.add (local.get $r) (i32.const 1)))
 *         (br $hc)))
 *     ;; header
 *     (local.set $out (local.get $outBase))
 *     (memory.copy (local.get $out) (i32.const 0) (i32.const 19))
 *     (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 19)) (local.get $numBuf) (local.get $n)))
 *     (memory.copy (local.get $out) (i32.const 19) (i32.const 5))
 *     (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 5)) (local.get $numBuf) (local.get $m)))
 *     (memory.copy (local.get $out) (i32.const 24) (i32.const 7))
 *     (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 7)) (local.get $numBuf) (local.get $nhunks)))
 *     (memory.copy (local.get $out) (i32.const 31) (i32.const 9))
 *     (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 9)) (local.get $numBuf) (local.get $deleted)))
 *     (memory.copy (local.get $out) (i32.const 40) (i32.const 10))
 *     (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 10)) (local.get $numBuf) (local.get $inserted)))
 *     (i32.store8 (local.get $out) (i32.const 10))
 *     (local.set $out (i32.add (local.get $out) (i32.const 1)))
 *     ;; pass 2: hunks
 *     (local.set $r (i32.const 0))
 *     (block $hkdone
 *       (loop $hk
 *         (br_if $hkdone (i32.ge_u (local.get $r) (local.get $nruns)))
 *         ;; find hunk end
 *         (local.set $rEnd (local.get $r))
 *         (block $gedone
 *           (loop $ge
 *             (br_if $gedone (i32.ge_u (i32.add (local.get $rEnd) (i32.const 1)) (local.get $nruns)))
 *             (local.set $rp (i32.add (local.get $runs) (i32.mul (local.get $rEnd) (i32.const 20))))
 *             (local.set $nextOff (i32.add (local.get $runs) (i32.mul (i32.add (local.get $rEnd) (i32.const 1)) (i32.const 20))))
 *             (br_if $gedone (i32.gt_s (i32.sub (i32.load (i32.add (local.get $nextOff) (i32.const 4))) (i32.add (i32.load (i32.add (local.get $rp) (i32.const 4))) (i32.load (i32.add (local.get $rp) (i32.const 8))))) (i32.const 6)))
 *             (local.set $rEnd (i32.add (local.get $rEnd) (i32.const 1)))
 *             (br $ge)))
 *         (local.set $rp (i32.add (local.get $runs) (i32.mul (local.get $r) (i32.const 20))))
 *         (local.set $fOldStart (i32.load (i32.add (local.get $rp) (i32.const 4))))
 *         (local.set $fDel (i32.load (i32.add (local.get $rp) (i32.const 8))))
 *         (local.set $fNewStart (i32.load (i32.add (local.get $rp) (i32.const 12))))
 *         (local.set $rp (i32.add (local.get $runs) (i32.mul (local.get $rEnd) (i32.const 20))))
 *         (local.set $lOldStart (i32.load (i32.add (local.get $rp) (i32.const 4))))
 *         (local.set $lDel (i32.load (i32.add (local.get $rp) (i32.const 8))))
 *         (local.set $lNewStart (i32.load (i32.add (local.get $rp) (i32.const 12))))
 *         (local.set $lIns (i32.load (i32.add (local.get $rp) (i32.const 16))))
 *         (local.set $before (select (local.get $fOldStart) (i32.const 3) (i32.lt_u (local.get $fOldStart) (i32.const 3))))
 *         (local.set $after (i32.sub (local.get $n) (i32.add (local.get $lOldStart) (local.get $lDel))))
 *         (if (i32.gt_u (local.get $after) (i32.const 3)) (then (local.set $after (i32.const 3))))
 *         (local.set $hOldStart (i32.sub (local.get $fOldStart) (local.get $before)))
 *         (local.set $hOldEnd (i32.add (i32.add (local.get $lOldStart) (local.get $lDel)) (local.get $after)))
 *         (local.set $hNewStart (i32.sub (local.get $fNewStart) (local.get $before)))
 *         (local.set $hNewEnd (i32.add (i32.add (local.get $lNewStart) (local.get $lIns)) (local.get $after)))
 *         ;; hunk header: "@ <hOldStart+1> <hOldEnd-hOldStart> <hNewStart+1> <hNewEnd-hNewStart>\n"
 *         (memory.copy (local.get $out) (i32.const 52) (i32.const 2))
 *         (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 2)) (local.get $numBuf) (i32.add (local.get $hOldStart) (i32.const 1))))
 *         (i32.store8 (local.get $out) (i32.const 32))
 *         (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 1)) (local.get $numBuf) (i32.sub (local.get $hOldEnd) (local.get $hOldStart))))
 *         (i32.store8 (local.get $out) (i32.const 32))
 *         (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 1)) (local.get $numBuf) (i32.add (local.get $hNewStart) (i32.const 1))))
 *         (i32.store8 (local.get $out) (i32.const 32))
 *         (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 1)) (local.get $numBuf) (i32.sub (local.get $hNewEnd) (local.get $hNewStart))))
 *         (i32.store8 (local.get $out) (i32.const 10))
 *         (local.set $out (i32.add (local.get $out) (i32.const 1)))
 *         (local.set $ci (local.get $hOldStart))
 *         (local.set $cj (local.get $hNewStart))
 *         ;; leading context
 *         (local.set $q (i32.const 0))
 *         (block $b4done
 *           (loop $b4
 *             (br_if $b4done (i32.ge_u (local.get $q) (local.get $before)))
 *             (local.set $out (call $emitLineW (local.get $out) (i32.const 61) (i32.load (i32.add (local.get $offA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.load (i32.add (local.get $lenA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.or (i32.lt_u (local.get $ci) (i32.sub (local.get $n) (i32.const 1))) (i32.eqz (local.get $oldBare)))))
 *             (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
 *             (local.set $cj (i32.add (local.get $cj) (i32.const 1)))
 *             (local.set $q (i32.add (local.get $q) (i32.const 1)))
 *             (br $b4)))
 *         ;; runs of this hunk
 *         (local.set $ri (local.get $r))
 *         (block $ridone
 *           (loop $rilp
 *             (br_if $ridone (i32.gt_u (local.get $ri) (local.get $rEnd)))
 *             (local.set $runOff (i32.add (local.get $runs) (i32.mul (local.get $ri) (i32.const 20))))
 *             (local.set $del (i32.load (i32.add (local.get $runOff) (i32.const 8))))
 *             (local.set $ins (i32.load (i32.add (local.get $runOff) (i32.const 16))))
 *             (local.set $q (i32.const 0))
 *             (block $ddone
 *               (loop $dlp
 *                 (br_if $ddone (i32.ge_u (local.get $q) (local.get $del)))
 *                 (local.set $out (call $emitLineW (local.get $out) (i32.const 45) (i32.load (i32.add (local.get $offA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.load (i32.add (local.get $lenA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.or (i32.lt_u (local.get $ci) (i32.sub (local.get $n) (i32.const 1))) (i32.eqz (local.get $oldBare)))))
 *                 (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
 *                 (local.set $q (i32.add (local.get $q) (i32.const 1)))
 *                 (br $dlp)))
 *             (local.set $q (i32.const 0))
 *             (block $idone2
 *               (loop $ilp2
 *                 (br_if $idone2 (i32.ge_u (local.get $q) (local.get $ins)))
 *                 (local.set $out (call $emitLineW (local.get $out) (i32.const 43) (i32.load (i32.add (local.get $offB) (i32.mul (local.get $cj) (i32.const 4)))) (i32.load (i32.add (local.get $lenB) (i32.mul (local.get $cj) (i32.const 4)))) (i32.or (i32.lt_u (local.get $cj) (i32.sub (local.get $m) (i32.const 1))) (i32.eqz (local.get $newBare)))))
 *                 (local.set $cj (i32.add (local.get $cj) (i32.const 1)))
 *                 (local.set $q (i32.add (local.get $q) (i32.const 1)))
 *                 (br $ilp2)))
 *             (if (i32.lt_u (local.get $ri) (local.get $rEnd))
 *               (then
 *                 (local.set $nextOff (i32.add (local.get $runs) (i32.mul (i32.add (local.get $ri) (i32.const 1)) (i32.const 20))))
 *                 (local.set $gap (i32.sub (i32.load (i32.add (local.get $nextOff) (i32.const 4))) (i32.add (i32.load (i32.add (local.get $runOff) (i32.const 4))) (i32.load (i32.add (local.get $runOff) (i32.const 8))))))
 *                 (local.set $q (i32.const 0))
 *                 (block $gdone
 *                   (loop $glp
 *                     (br_if $gdone (i32.ge_u (local.get $q) (local.get $gap)))
 *                     (local.set $out (call $emitLineW (local.get $out) (i32.const 61) (i32.load (i32.add (local.get $offA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.load (i32.add (local.get $lenA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.or (i32.lt_u (local.get $ci) (i32.sub (local.get $n) (i32.const 1))) (i32.eqz (local.get $oldBare)))))
 *                     (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
 *                     (local.set $cj (i32.add (local.get $cj) (i32.const 1)))
 *                     (local.set $q (i32.add (local.get $q) (i32.const 1)))
 *                     (br $glp)))))
 *             (local.set $ri (i32.add (local.get $ri) (i32.const 1)))
 *             (br $rilp)))
 *         ;; trailing context
 *         (local.set $q (i32.const 0))
 *         (block $afdone
 *           (loop $aflp
 *             (br_if $afdone (i32.ge_u (local.get $q) (local.get $after)))
 *             (local.set $out (call $emitLineW (local.get $out) (i32.const 61) (i32.load (i32.add (local.get $offA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.load (i32.add (local.get $lenA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.or (i32.lt_u (local.get $ci) (i32.sub (local.get $n) (i32.const 1))) (i32.eqz (local.get $oldBare)))))
 *             (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
 *             (local.set $cj (i32.add (local.get $cj) (i32.const 1)))
 *             (local.set $q (i32.add (local.get $q) (i32.const 1)))
 *             (br $aflp)))
 *         (local.set $r (i32.add (local.get $rEnd) (i32.const 1)))
 *         (br $hk)))
 *     (i32.sub (local.get $out) (local.get $outBase)))
 *
 *
 *   (func (export "forward")
 *     (param $ap i32) (param $bp i32) (param $v i32) (param $tOff i32) (param $tLo i32) (param $tData i32)
 *     (param $N i32) (param $M i32) (param $Dub i32)
 *     (result i32)
 *     (local $maxD i32) (local $off i32) (local $kt i32) (local $d i32)
 *     (local $half i32) (local $kLo i32) (local $kHi i32)
 *     (local $j i32) (local $jEnd i32)
 *     (local $vDown i32) (local $vRight i32) (local $delX i32) (local $x i32) (local $y i32)
 *     (local $k i32) (local $cursor i32) (local $delOk i32) (local $insOk i32) (local $count i32)
 *     (local $lim i32)
 *     (local $need i32) (local $have i32)
 *
 *     (local.set $maxD (i32.add (local.get $N) (local.get $M)))
 *     (local.set $off (local.get $maxD))
 *     (local.set $kt (i32.sub (local.get $N) (local.get $M)))
 *     ;; V[off+1] = 0 (the rest of V was pre-filled with -2 by the caller)
 *     (i32.store (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (i32.const 1)) (i32.const 4))) (i32.const 0))
 *     (local.set $cursor (i32.const 0))
 *     (local.set $d (i32.const 0))
 *     (block $done
 *       (loop $levels
 *         (br_if $done (i32.gt_s (local.get $d) (local.get $maxD)))
 *         ;; band for this level: half = Dub - d (floored at 0)
 *         (local.set $half (i32.sub (local.get $Dub) (local.get $d)))
 *         (if (i32.lt_s (local.get $half) (i32.const 0)) (then (local.set $half (i32.const 0))))
 *         (local.set $kLo (i32.sub (local.get $kt) (local.get $half)))
 *         (if (i32.lt_s (local.get $kLo) (i32.sub (i32.const 0) (local.get $d)))
 *           (then (local.set $kLo (i32.sub (i32.const 0) (local.get $d)))))
 *         (local.set $kHi (i32.add (local.get $kt) (local.get $half)))
 *         (if (i32.gt_s (local.get $kHi) (local.get $d)) (then (local.set $kHi (local.get $d))))
 *         (if (i32.and (i32.add (local.get $kLo) (local.get $d)) (i32.const 1))
 *           (then (local.set $kLo (i32.add (local.get $kLo) (i32.const 1)))))
 *         (if (i32.and (i32.add (local.get $kHi) (local.get $d)) (i32.const 1))
 *           (then (local.set $kHi (i32.sub (local.get $kHi) (i32.const 1)))))
 *         (if (i32.gt_s (local.get $kLo) (local.get $kHi))
 *           (then
 *             ;; defensive widen (unreachable for a valid bound): Dub = maxD
 *             (local.set $Dub (local.get $maxD))
 *             (local.set $half (i32.sub (local.get $Dub) (local.get $d)))
 *             (local.set $kLo (i32.sub (local.get $kt) (local.get $half)))
 *             (if (i32.lt_s (local.get $kLo) (i32.sub (i32.const 0) (local.get $d)))
 *               (then (local.set $kLo (i32.sub (i32.const 0) (local.get $d)))))
 *             (local.set $kHi (i32.add (local.get $kt) (local.get $half)))
 *             (if (i32.gt_s (local.get $kHi) (local.get $d)) (then (local.set $kHi (local.get $d))))
 *             (if (i32.and (i32.add (local.get $kLo) (local.get $d)) (i32.const 1))
 *               (then (local.set $kLo (i32.add (local.get $kLo) (i32.const 1)))))
 *             (if (i32.and (i32.add (local.get $kHi) (local.get $d)) (i32.const 1))
 *               (then (local.set $kHi (i32.sub (local.get $kHi) (i32.const 1)))))
 *           ))
 *         ;; one level: j walks the V index of diagonals kLo..kHi step 2
 *         (local.set $j (i32.add (local.get $off) (local.get $kLo)))
 *         (local.set $jEnd (i32.add (local.get $off) (local.get $kHi)))
 *         (local.set $lim (i32.add (local.get $M) (local.get $kLo)))
 *         (local.set $vDown (i32.load (i32.add (local.get $v) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4)))))
 *         (block $rowDone
 *           (loop $cols
 *             (br_if $rowDone (i32.gt_s (local.get $j) (local.get $jEnd)))
 *             (local.set $vRight (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $j) (i32.const 1)) (i32.const 4)))))
 *             (local.set $delX (i32.add (local.get $vDown) (i32.const 1)))
 *             (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight))))
 *             (if (i32.or (i32.gt_u (local.get $x) (local.get $N)) (i32.gt_s (local.get $x) (local.get $lim)))
 *               (then
 *                 ;; a move would pass a text's end: keep the valid move only
 *                 (local.set $k (i32.sub (local.get $j) (local.get $off)))
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight)))))
 *                   (else
 *                     (if (local.get $delOk)
 *                       (then (local.set $x (i32.add (local.get $vDown) (i32.const 1))))
 *                       (else
 *                         (if (local.get $insOk)
 *                           (then (local.set $x (local.get $vRight)))
 *                           (else
 *                             ;; unreachable diagonal: mark -2 and move on
 *                             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (i32.const -2))
 *                             (local.set $vDown (local.get $vRight))
 *                             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *                             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                             (br $cols)
 *                           ))))))
 *                 (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *               ))
 *             (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *             ;; snake: follow equal lines
 *             (block $snakeDone
 *               (loop $snake
 *                 (br_if $snakeDone (i32.ne
 *                   (i32.load (i32.add (local.get $ap) (i32.mul (local.get $x) (i32.const 4))))
 *                   (i32.load (i32.add (local.get $bp) (i32.mul (local.get $y) (i32.const 4))))))
 *                 (local.set $x (i32.add (local.get $x) (i32.const 1)))
 *                 (local.set $y (i32.add (local.get $y) (i32.const 1)))
 *                 (br $snake)))
 *             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (local.get $x))
 *             (local.set $vDown (local.get $vRight))
 *             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *             (br $cols)))
 *         ;; termination: the goal diagonal reached the end of the old text
 *         (if (i32.eq (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (local.get $kt)) (i32.const 4)))) (local.get $N))
 *           (then
 *             ;; tOff[D] = cursor: sentinel so backtrack can size level D-1
 *             (i32.store (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4))) (local.get $cursor))
 *             (return (local.get $d))
 *           ))
 *         ;; keep this level's band slice for the backtrack (growing memory
 *         ;; on demand: the trace region is last, so it can extend freely)
 *         (local.set $count (i32.add (i32.sub (local.get $kHi) (local.get $kLo)) (i32.const 1)))
 *         (local.set $need (i32.add (local.get $tData) (i32.mul (i32.add (local.get $cursor) (local.get $count)) (i32.const 4))))
 *         (local.set $have (i32.mul (memory.size) (i32.const 65536)))
 *         (if (i32.gt_u (local.get $need) (local.get $have))
 *           (then
 *             (if (i32.eq (memory.grow (i32.add (i32.div_u (i32.sub (local.get $need) (local.get $have)) (i32.const 65536)) (i32.const 65))) (i32.const -1))
 *               (then (return (i32.const -2))))
 *           ))
 *         (i32.store (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4))) (local.get $cursor))
 *         (i32.store (i32.add (local.get $tLo) (i32.mul (local.get $d) (i32.const 4))) (local.get $kLo))
 *         (memory.copy
 *           (i32.add (local.get $tData) (i32.mul (local.get $cursor) (i32.const 4)))
 *           (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (local.get $kLo)) (i32.const 4)))
 *           (i32.mul (local.get $count) (i32.const 4)))
 *         (local.set $cursor (i32.add (local.get $cursor) (local.get $count)))
 *         (local.set $d (i32.add (local.get $d) (i32.const 1)))
 *         (br $levels)))
 *     (i32.const -1)
 *   )
 *
 *
 *   ;; Follow the equal-line snake from (x, y). $la/$lb are the line ids
 *   ;; at (x, y), already loaded; returns the furthest x reached.
 *   (func $snakeP (param $ap i32) (param $bp i32) (param $x i32) (param $y i32) (param $la i32) (param $lb i32) (result i32)
 *     (local $lx i32) (local $ly i32) (local $la2 i32) (local $lb2 i32)
 *     (local.set $lx (local.get $x))
 *     (local.set $ly (local.get $y))
 *     (local.set $la2 (local.get $la))
 *     (local.set $lb2 (local.get $lb))
 *     (block $done
 *       (loop $sn
 *         (br_if $done (i32.ne (local.get $la2) (local.get $lb2)))
 *         (local.set $lx (i32.add (local.get $lx) (i32.const 1)))
 *         (local.set $ly (i32.add (local.get $ly) (i32.const 1)))
 *         (local.set $la2 (i32.load (i32.add (local.get $ap) (i32.mul (local.get $lx) (i32.const 4)))))
 *         (local.set $lb2 (i32.load (i32.add (local.get $bp) (i32.mul (local.get $ly) (i32.const 4)))))
 *         (br $sn)))
 *     (local.get $lx)
 *   )
 *
 * (func (export "forward2")
 *     (param $ap i32) (param $bp i32) (param $v i32) (param $tOff i32) (param $tLo i32) (param $tData i32)
 *     (param $N i32) (param $M i32) (param $Dub i32)
 *     (result i32)
 *     (local $maxD i32) (local $off i32) (local $kt i32) (local $d i32)
 *     (local $half i32) (local $kLo i32) (local $kHi i32)
 *     (local $j i32) (local $jEnd i32)
 *     (local $vDown i32) (local $vRight i32) (local $delX i32) (local $x i32) (local $y i32)
 *     (local $k i32) (local $cursor i32) (local $delOk i32) (local $insOk i32) (local $count i32)
 *     (local $lim i32)
 *     (local $need i32) (local $have i32)
 *     (local $jP i32) (local $xP i32) (local $yP i32) (local $laP i32) (local $lbP i32)
 *     (local $la i32) (local $lb i32) (local $hasP i32)
 *
 *     (local.set $maxD (i32.add (local.get $N) (local.get $M)))
 *     (local.set $off (local.get $maxD))
 *     (local.set $kt (i32.sub (local.get $N) (local.get $M)))
 *     ;; V[off+1] = 0 (the rest of V was pre-filled with -2 by the caller)
 *     (i32.store (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (i32.const 1)) (i32.const 4))) (i32.const 0))
 *     (local.set $cursor (i32.const 0))
 *     (local.set $d (i32.const 0))
 *     (block $done
 *       (loop $levels
 *         (br_if $done (i32.gt_s (local.get $d) (local.get $maxD)))
 *         ;; band for this level: half = Dub - d (floored at 0)
 *         (local.set $half (i32.sub (local.get $Dub) (local.get $d)))
 *         (if (i32.lt_s (local.get $half) (i32.const 0)) (then (local.set $half (i32.const 0))))
 *         (local.set $kLo (i32.sub (local.get $kt) (local.get $half)))
 *         (if (i32.lt_s (local.get $kLo) (i32.sub (i32.const 0) (local.get $d)))
 *           (then (local.set $kLo (i32.sub (i32.const 0) (local.get $d)))))
 *         (local.set $kHi (i32.add (local.get $kt) (local.get $half)))
 *         (if (i32.gt_s (local.get $kHi) (local.get $d)) (then (local.set $kHi (local.get $d))))
 *         (if (i32.and (i32.add (local.get $kLo) (local.get $d)) (i32.const 1))
 *           (then (local.set $kLo (i32.add (local.get $kLo) (i32.const 1)))))
 *         (if (i32.and (i32.add (local.get $kHi) (local.get $d)) (i32.const 1))
 *           (then (local.set $kHi (i32.sub (local.get $kHi) (i32.const 1)))))
 *         (if (i32.gt_s (local.get $kLo) (local.get $kHi))
 *           (then
 *             ;; defensive widen (unreachable for a valid bound): Dub = maxD
 *             (local.set $Dub (local.get $maxD))
 *             (local.set $half (i32.sub (local.get $Dub) (local.get $d)))
 *             (local.set $kLo (i32.sub (local.get $kt) (local.get $half)))
 *             (if (i32.lt_s (local.get $kLo) (i32.sub (i32.const 0) (local.get $d)))
 *               (then (local.set $kLo (i32.sub (i32.const 0) (local.get $d)))))
 *             (local.set $kHi (i32.add (local.get $kt) (local.get $half)))
 *             (if (i32.gt_s (local.get $kHi) (local.get $d)) (then (local.set $kHi (local.get $d))))
 *             (if (i32.and (i32.add (local.get $kLo) (local.get $d)) (i32.const 1))
 *               (then (local.set $kLo (i32.add (local.get $kLo) (i32.const 1)))))
 *             (if (i32.and (i32.add (local.get $kHi) (local.get $d)) (i32.const 1))
 *               (then (local.set $kHi (i32.sub (local.get $kHi) (i32.const 1)))))
 *           ))
 *         ;; one level: j walks the V index of diagonals kLo..kHi step 2
 *         (local.set $j (i32.add (local.get $off) (local.get $kLo)))
 *         (local.set $jEnd (i32.add (local.get $off) (local.get $kHi)))
 *         (local.set $lim (i32.add (local.get $M) (local.get $kLo)))
 *         (local.set $vDown (i32.load (i32.add (local.get $v) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4)))))
 *         (local.set $hasP (i32.const 0))
 *         (block $rowDone
 *           (loop $cols
 *             (br_if $rowDone (i32.gt_s (local.get $j) (local.get $jEnd)))
 *             (local.set $vRight (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $j) (i32.const 1)) (i32.const 4)))))
 *             (local.set $delX (i32.add (local.get $vDown) (i32.const 1)))
 *             (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight))))
 *             (if (i32.or (i32.gt_u (local.get $x) (local.get $N)) (i32.gt_s (local.get $x) (local.get $lim)))
 *               (then
 *                 ;; a move would pass a text's end: keep the valid move only
 *                 (local.set $k (i32.sub (local.get $j) (local.get $off)))
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight)))))
 *                   (else
 *                     (if (local.get $delOk)
 *                       (then (local.set $x (i32.add (local.get $vDown) (i32.const 1))))
 *                       (else
 *                         (if (local.get $insOk)
 *                           (then (local.set $x (local.get $vRight)))
 *                           (else
 *                             ;; unreachable diagonal: flush the pending
 *                             ;; column, then mark -2 and move on
 *                             (if (local.get $hasP)
 *                               (then (i32.store (i32.add (local.get $v) (i32.mul (local.get $jP) (i32.const 4)))
 *                                 (call $snakeP (local.get $ap) (local.get $bp) (local.get $xP) (local.get $yP) (local.get $laP) (local.get $lbP)))))
 *                             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (i32.const -2))
 *                             (local.set $hasP (i32.const 0))
 *                             (local.set $vDown (local.get $vRight))
 *                             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *                             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                             (br $cols)
 *                           ))))))
 *               ))
 *             ;; valid move: compute y and issue this column's first snake
 *             ;; loads now; they overlap with the pending column's resolve
 *             (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *             (local.set $la (i32.load (i32.add (local.get $ap) (i32.mul (local.get $x) (i32.const 4)))))
 *             (local.set $lb (i32.load (i32.add (local.get $bp) (i32.mul (local.get $y) (i32.const 4)))))
 *             ;; resolve the pending column (its snake loads were issued
 *             ;; one column ago) and store its furthest point
 *             (if (local.get $hasP)
 *               (then (i32.store (i32.add (local.get $v) (i32.mul (local.get $jP) (i32.const 4)))
 *                 (call $snakeP (local.get $ap) (local.get $bp) (local.get $xP) (local.get $yP) (local.get $laP) (local.get $lbP)))))
 *             ;; this column becomes the pending one
 *             (local.set $jP (local.get $j))
 *             (local.set $xP (local.get $x))
 *             (local.set $yP (local.get $y))
 *             (local.set $laP (local.get $la))
 *             (local.set $lbP (local.get $lb))
 *             (local.set $hasP (i32.const 1))
 *             (local.set $vDown (local.get $vRight))
 *             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *             (br $cols)))
 *         ;; flush the last pending column before the goal check
 *         (if (local.get $hasP)
 *           (then (i32.store (i32.add (local.get $v) (i32.mul (local.get $jP) (i32.const 4)))
 *             (call $snakeP (local.get $ap) (local.get $bp) (local.get $xP) (local.get $yP) (local.get $laP) (local.get $lbP)))))
 *         ;; termination: the goal diagonal reached the end of the old text
 *         (if (i32.eq (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (local.get $kt)) (i32.const 4)))) (local.get $N))
 *           (then
 *             ;; tOff[D] = cursor: sentinel so backtrack can size level D-1
 *             (i32.store (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4))) (local.get $cursor))
 *             (return (local.get $d))
 *           ))
 *         ;; keep this level's band slice for the backtrack (growing memory
 *         ;; on demand: the trace region is last, so it can extend freely)
 *         (local.set $count (i32.add (i32.sub (local.get $kHi) (local.get $kLo)) (i32.const 1)))
 *         (local.set $need (i32.add (local.get $tData) (i32.mul (i32.add (local.get $cursor) (local.get $count)) (i32.const 4))))
 *         (local.set $have (i32.mul (memory.size) (i32.const 65536)))
 *         (if (i32.gt_u (local.get $need) (local.get $have))
 *           (then
 *             (if (i32.eq (memory.grow (i32.add (i32.div_u (i32.sub (local.get $need) (local.get $have)) (i32.const 65536)) (i32.const 65))) (i32.const -1))
 *               (then (return (i32.const -2))))
 *           ))
 *         (i32.store (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4))) (local.get $cursor))
 *         (i32.store (i32.add (local.get $tLo) (i32.mul (local.get $d) (i32.const 4))) (local.get $kLo))
 *         (memory.copy
 *           (i32.add (local.get $tData) (i32.mul (local.get $cursor) (i32.const 4)))
 *           (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (local.get $kLo)) (i32.const 4)))
 *           (i32.mul (local.get $count) (i32.const 4)))
 *         (local.set $cursor (i32.add (local.get $cursor) (local.get $count)))
 *         (local.set $d (i32.add (local.get $d) (i32.const 1)))
 *         (br $levels)))
 *     (i32.const -1)
 *   )
 * (func (export "forward3")
 *     (param $ap i32) (param $bp i32) (param $v i32) (param $tOff i32) (param $tLo i32) (param $tData i32)
 *     (param $N i32) (param $M i32) (param $Dub i32)
 *     (result i32)
 *     (local $maxD i32) (local $off i32) (local $kt i32) (local $d i32)
 *     (local $half i32) (local $kLo i32) (local $kHi i32)
 *     (local $j i32) (local $jEnd i32)
 *     (local $vDown i32) (local $vRight i32) (local $delX i32) (local $x i32) (local $y i32)
 *     (local $k i32) (local $cursor i32) (local $delOk i32) (local $insOk i32) (local $count i32)
 *     (local $lim i32)
 *     (local $need i32) (local $have i32)
 *
 *     (local.set $maxD (i32.add (local.get $N) (local.get $M)))
 *     (local.set $off (local.get $maxD))
 *     (local.set $kt (i32.sub (local.get $N) (local.get $M)))
 *     ;; V[off+1] = 0 (the rest of V was pre-filled with -2 by the caller)
 *     (i32.store (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (i32.const 1)) (i32.const 4))) (i32.const 0))
 *     (local.set $cursor (i32.const 0))
 *     (local.set $d (i32.const 0))
 *     (block $done
 *       (loop $levels
 *         (br_if $done (i32.gt_s (local.get $d) (local.get $maxD)))
 *         ;; band for this level: half = Dub - d (floored at 0)
 *         (local.set $half (i32.sub (local.get $Dub) (local.get $d)))
 *         (if (i32.lt_s (local.get $half) (i32.const 0)) (then (local.set $half (i32.const 0))))
 *         (local.set $kLo (i32.sub (local.get $kt) (local.get $half)))
 *         (if (i32.lt_s (local.get $kLo) (i32.sub (i32.const 0) (local.get $d)))
 *           (then (local.set $kLo (i32.sub (i32.const 0) (local.get $d)))))
 *         (local.set $kHi (i32.add (local.get $kt) (local.get $half)))
 *         (if (i32.gt_s (local.get $kHi) (local.get $d)) (then (local.set $kHi (local.get $d))))
 *         (if (i32.and (i32.add (local.get $kLo) (local.get $d)) (i32.const 1))
 *           (then (local.set $kLo (i32.add (local.get $kLo) (i32.const 1)))))
 *         (if (i32.and (i32.add (local.get $kHi) (local.get $d)) (i32.const 1))
 *           (then (local.set $kHi (i32.sub (local.get $kHi) (i32.const 1)))))
 *         (if (i32.gt_s (local.get $kLo) (local.get $kHi))
 *           (then
 *             ;; defensive widen (unreachable for a valid bound): Dub = maxD
 *             (local.set $Dub (local.get $maxD))
 *             (local.set $half (i32.sub (local.get $Dub) (local.get $d)))
 *             (local.set $kLo (i32.sub (local.get $kt) (local.get $half)))
 *             (if (i32.lt_s (local.get $kLo) (i32.sub (i32.const 0) (local.get $d)))
 *               (then (local.set $kLo (i32.sub (i32.const 0) (local.get $d)))))
 *             (local.set $kHi (i32.add (local.get $kt) (local.get $half)))
 *             (if (i32.gt_s (local.get $kHi) (local.get $d)) (then (local.set $kHi (local.get $d))))
 *             (if (i32.and (i32.add (local.get $kLo) (local.get $d)) (i32.const 1))
 *               (then (local.set $kLo (i32.add (local.get $kLo) (i32.const 1)))))
 *             (if (i32.and (i32.add (local.get $kHi) (local.get $d)) (i32.const 1))
 *               (then (local.set $kHi (i32.sub (local.get $kHi) (i32.const 1)))))
 *           ))
 *         ;; one level: j walks the V index of diagonals kLo..kHi step 2
 *         (local.set $j (i32.add (local.get $off) (local.get $kLo)))
 *         (local.set $jEnd (i32.add (local.get $off) (local.get $kHi)))
 *         (local.set $lim (i32.add (local.get $M) (local.get $kLo)))
 *         (local.set $vDown (i32.load (i32.add (local.get $v) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4)))))
 *                 (block $rowDone
 *           (loop $cols
 *             (br_if $rowDone (i32.gt_s (local.get $j) (local.get $jEnd)))
 *             (block $h1Done
 *
 *             (local.set $vRight (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $j) (i32.const 1)) (i32.const 4)))))
 *             (local.set $delX (i32.add (local.get $vDown) (i32.const 1)))
 *             (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight))))
 *             (if (i32.or (i32.gt_u (local.get $x) (local.get $N)) (i32.gt_s (local.get $x) (local.get $lim)))
 *               (then
 *                 ;; a move would pass a text's end: keep the valid move only
 *                 (local.set $k (i32.sub (local.get $j) (local.get $off)))
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight)))))
 *                   (else
 *                     (if (local.get $delOk)
 *                       (then (local.set $x (i32.add (local.get $vDown) (i32.const 1))))
 *                       (else
 *                         (if (local.get $insOk)
 *                           (then (local.set $x (local.get $vRight)))
 *                           (else
 *                             ;; unreachable diagonal: mark -2 and move on
 *                             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (i32.const -2))
 *                             (local.set $vDown (local.get $vRight))
 *                             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *                             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                             (br $h1Done)
 *                           ))))))
 *                 (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *               ))
 *             (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *             ;; snake: follow equal lines
 *             (block $snakeDone
 *               (loop $snake
 *                 (br_if $snakeDone (i32.ne
 *                   (i32.load (i32.add (local.get $ap) (i32.mul (local.get $x) (i32.const 4))))
 *                   (i32.load (i32.add (local.get $bp) (i32.mul (local.get $y) (i32.const 4))))))
 *                 (local.set $x (i32.add (local.get $x) (i32.const 1)))
 *                 (local.set $y (i32.add (local.get $y) (i32.const 1)))
 *                 (br $snake)))
 *             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (local.get $x))
 *             (local.set $vDown (local.get $vRight))
 *             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                         )
 *             (br_if $rowDone (i32.gt_s (local.get $j) (local.get $jEnd)))
 *
 *             (local.set $vRight (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $j) (i32.const 1)) (i32.const 4)))))
 *             (local.set $delX (i32.add (local.get $vDown) (i32.const 1)))
 *             (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight))))
 *             (if (i32.or (i32.gt_u (local.get $x) (local.get $N)) (i32.gt_s (local.get $x) (local.get $lim)))
 *               (then
 *                 ;; a move would pass a text's end: keep the valid move only
 *                 (local.set $k (i32.sub (local.get $j) (local.get $off)))
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight)))))
 *                   (else
 *                     (if (local.get $delOk)
 *                       (then (local.set $x (i32.add (local.get $vDown) (i32.const 1))))
 *                       (else
 *                         (if (local.get $insOk)
 *                           (then (local.set $x (local.get $vRight)))
 *                           (else
 *                             ;; unreachable diagonal: mark -2 and move on
 *                             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (i32.const -2))
 *                             (local.set $vDown (local.get $vRight))
 *                             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *                             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                             (br $cols)
 *                           ))))))
 *                 (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *               ))
 *             (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *             ;; snake: follow equal lines
 *             (block $snakeDone
 *               (loop $snake
 *                 (br_if $snakeDone (i32.ne
 *                   (i32.load (i32.add (local.get $ap) (i32.mul (local.get $x) (i32.const 4))))
 *                   (i32.load (i32.add (local.get $bp) (i32.mul (local.get $y) (i32.const 4))))))
 *                 (local.set $x (i32.add (local.get $x) (i32.const 1)))
 *                 (local.set $y (i32.add (local.get $y) (i32.const 1)))
 *                 (br $snake)))
 *             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (local.get $x))
 *             (local.set $vDown (local.get $vRight))
 *             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                         (br $cols)))
 *         ;; termination: the goal diagonal reached the end of the old text
 *         (if (i32.eq (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (local.get $kt)) (i32.const 4)))) (local.get $N))
 *           (then
 *             ;; tOff[D] = cursor: sentinel so backtrack can size level D-1
 *             (i32.store (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4))) (local.get $cursor))
 *             (return (local.get $d))
 *           ))
 *         ;; keep this level's band slice for the backtrack (growing memory
 *         ;; on demand: the trace region is last, so it can extend freely)
 *         (local.set $count (i32.add (i32.sub (local.get $kHi) (local.get $kLo)) (i32.const 1)))
 *         (local.set $need (i32.add (local.get $tData) (i32.mul (i32.add (local.get $cursor) (local.get $count)) (i32.const 4))))
 *         (local.set $have (i32.mul (memory.size) (i32.const 65536)))
 *         (if (i32.gt_u (local.get $need) (local.get $have))
 *           (then
 *             (if (i32.eq (memory.grow (i32.add (i32.div_u (i32.sub (local.get $need) (local.get $have)) (i32.const 65536)) (i32.const 65))) (i32.const -1))
 *               (then (return (i32.const -2))))
 *           ))
 *         (i32.store (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4))) (local.get $cursor))
 *         (i32.store (i32.add (local.get $tLo) (i32.mul (local.get $d) (i32.const 4))) (local.get $kLo))
 *         (memory.copy
 *           (i32.add (local.get $tData) (i32.mul (local.get $cursor) (i32.const 4)))
 *           (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (local.get $kLo)) (i32.const 4)))
 *           (i32.mul (local.get $count) (i32.const 4)))
 *         (local.set $cursor (i32.add (local.get $cursor) (local.get $count)))
 *         (local.set $d (i32.add (local.get $d) (i32.const 1)))
 *         (br $levels)))
 *     (i32.const -1)
 *   )
 * (func (export "forward4")
 *     (param $ap i32) (param $bp i32) (param $v i32) (param $tOff i32) (param $tLo i32) (param $tData i32)
 *     (param $N i32) (param $M i32) (param $Dub i32)
 *     (result i32)
 *     (local $maxD i32) (local $off i32) (local $kt i32) (local $d i32)
 *     (local $half i32) (local $kLo i32) (local $kHi i32)
 *     (local $j i32) (local $jEnd i32)
 *     (local $vDown i32) (local $vRight i32) (local $delX i32) (local $x i32) (local $y i32)
 *     (local $k i32) (local $cursor i32) (local $delOk i32) (local $insOk i32) (local $count i32)
 *     (local $lim i32)
 *     (local $need i32) (local $have i32)
 *
 *     (local.set $maxD (i32.add (local.get $N) (local.get $M)))
 *     (local.set $off (local.get $maxD))
 *     (local.set $kt (i32.sub (local.get $N) (local.get $M)))
 *     ;; V[off+1] = 0 (the rest of V was pre-filled with -2 by the caller)
 *     (i32.store (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (i32.const 1)) (i32.const 4))) (i32.const 0))
 *     (local.set $cursor (i32.const 0))
 *     (local.set $d (i32.const 0))
 *     (block $done
 *       (loop $levels
 *         (br_if $done (i32.gt_s (local.get $d) (local.get $maxD)))
 *         ;; band for this level: half = Dub - d (floored at 0)
 *         (local.set $half (i32.sub (local.get $Dub) (local.get $d)))
 *         (if (i32.lt_s (local.get $half) (i32.const 0)) (then (local.set $half (i32.const 0))))
 *         (local.set $kLo (i32.sub (local.get $kt) (local.get $half)))
 *         (if (i32.lt_s (local.get $kLo) (i32.sub (i32.const 0) (local.get $d)))
 *           (then (local.set $kLo (i32.sub (i32.const 0) (local.get $d)))))
 *         (local.set $kHi (i32.add (local.get $kt) (local.get $half)))
 *         (if (i32.gt_s (local.get $kHi) (local.get $d)) (then (local.set $kHi (local.get $d))))
 *         (if (i32.and (i32.add (local.get $kLo) (local.get $d)) (i32.const 1))
 *           (then (local.set $kLo (i32.add (local.get $kLo) (i32.const 1)))))
 *         (if (i32.and (i32.add (local.get $kHi) (local.get $d)) (i32.const 1))
 *           (then (local.set $kHi (i32.sub (local.get $kHi) (i32.const 1)))))
 *         (if (i32.gt_s (local.get $kLo) (local.get $kHi))
 *           (then
 *             ;; defensive widen (unreachable for a valid bound): Dub = maxD
 *             (local.set $Dub (local.get $maxD))
 *             (local.set $half (i32.sub (local.get $Dub) (local.get $d)))
 *             (local.set $kLo (i32.sub (local.get $kt) (local.get $half)))
 *             (if (i32.lt_s (local.get $kLo) (i32.sub (i32.const 0) (local.get $d)))
 *               (then (local.set $kLo (i32.sub (i32.const 0) (local.get $d)))))
 *             (local.set $kHi (i32.add (local.get $kt) (local.get $half)))
 *             (if (i32.gt_s (local.get $kHi) (local.get $d)) (then (local.set $kHi (local.get $d))))
 *             (if (i32.and (i32.add (local.get $kLo) (local.get $d)) (i32.const 1))
 *               (then (local.set $kLo (i32.add (local.get $kLo) (i32.const 1)))))
 *             (if (i32.and (i32.add (local.get $kHi) (local.get $d)) (i32.const 1))
 *               (then (local.set $kHi (i32.sub (local.get $kHi) (i32.const 1)))))
 *           ))
 *         ;; one level: j walks the V index of diagonals kLo..kHi step 2
 *         (local.set $j (i32.add (local.get $off) (local.get $kLo)))
 *         (local.set $jEnd (i32.add (local.get $off) (local.get $kHi)))
 *         (local.set $lim (i32.add (local.get $M) (local.get $kLo)))
 *         (local.set $vDown (i32.load (i32.add (local.get $v) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4)))))
 *                 (block $rowDone
 *           (loop $cols
 *             (br_if $rowDone (i32.gt_s (local.get $j) (local.get $jEnd)))
 *             (block $h1Done
 *
 *             (local.set $vRight (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $j) (i32.const 1)) (i32.const 4)))))
 *             (local.set $delX (i32.add (local.get $vDown) (i32.const 1)))
 *             (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight))))
 *             (if (i32.or (i32.gt_u (local.get $x) (local.get $N)) (i32.gt_s (local.get $x) (local.get $lim)))
 *               (then
 *                 ;; a move would pass a text's end: keep the valid move only
 *                 (local.set $k (i32.sub (local.get $j) (local.get $off)))
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight)))))
 *                   (else
 *                     (if (local.get $delOk)
 *                       (then (local.set $x (i32.add (local.get $vDown) (i32.const 1))))
 *                       (else
 *                         (if (local.get $insOk)
 *                           (then (local.set $x (local.get $vRight)))
 *                           (else
 *                             ;; unreachable diagonal: mark -2 and move on
 *                             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (i32.const -2))
 *                             (local.set $vDown (local.get $vRight))
 *                             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *                             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                             (br $h1Done)
 *                           ))))))
 *                 (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *               ))
 *             (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *             ;; snake: follow equal lines
 *             (block $snakeDone
 *               (loop $snake
 *                 (br_if $snakeDone (i32.ne
 *                   (i32.load (i32.add (local.get $ap) (i32.mul (local.get $x) (i32.const 4))))
 *                   (i32.load (i32.add (local.get $bp) (i32.mul (local.get $y) (i32.const 4))))))
 *                 (local.set $x (i32.add (local.get $x) (i32.const 1)))
 *                 (local.set $y (i32.add (local.get $y) (i32.const 1)))
 *                 (br $snake)))
 *             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (local.get $x))
 *             (local.set $vDown (local.get $vRight))
 *             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                         )
 *             (br_if $rowDone (i32.gt_s (local.get $j) (local.get $jEnd)))
 *             (block $h2Done
 *
 *             (local.set $vRight (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $j) (i32.const 1)) (i32.const 4)))))
 *             (local.set $delX (i32.add (local.get $vDown) (i32.const 1)))
 *             (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight))))
 *             (if (i32.or (i32.gt_u (local.get $x) (local.get $N)) (i32.gt_s (local.get $x) (local.get $lim)))
 *               (then
 *                 ;; a move would pass a text's end: keep the valid move only
 *                 (local.set $k (i32.sub (local.get $j) (local.get $off)))
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight)))))
 *                   (else
 *                     (if (local.get $delOk)
 *                       (then (local.set $x (i32.add (local.get $vDown) (i32.const 1))))
 *                       (else
 *                         (if (local.get $insOk)
 *                           (then (local.set $x (local.get $vRight)))
 *                           (else
 *                             ;; unreachable diagonal: mark -2 and move on
 *                             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (i32.const -2))
 *                             (local.set $vDown (local.get $vRight))
 *                             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *                             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                             (br $h2Done)
 *                           ))))))
 *                 (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *               ))
 *             (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *             ;; snake: follow equal lines
 *             (block $snakeDone
 *               (loop $snake
 *                 (br_if $snakeDone (i32.ne
 *                   (i32.load (i32.add (local.get $ap) (i32.mul (local.get $x) (i32.const 4))))
 *                   (i32.load (i32.add (local.get $bp) (i32.mul (local.get $y) (i32.const 4))))))
 *                 (local.set $x (i32.add (local.get $x) (i32.const 1)))
 *                 (local.set $y (i32.add (local.get $y) (i32.const 1)))
 *                 (br $snake)))
 *             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (local.get $x))
 *             (local.set $vDown (local.get $vRight))
 *             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                         )
 *             (br_if $rowDone (i32.gt_s (local.get $j) (local.get $jEnd)))
 *             (block $h3Done
 *
 *             (local.set $vRight (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $j) (i32.const 1)) (i32.const 4)))))
 *             (local.set $delX (i32.add (local.get $vDown) (i32.const 1)))
 *             (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight))))
 *             (if (i32.or (i32.gt_u (local.get $x) (local.get $N)) (i32.gt_s (local.get $x) (local.get $lim)))
 *               (then
 *                 ;; a move would pass a text's end: keep the valid move only
 *                 (local.set $k (i32.sub (local.get $j) (local.get $off)))
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight)))))
 *                   (else
 *                     (if (local.get $delOk)
 *                       (then (local.set $x (i32.add (local.get $vDown) (i32.const 1))))
 *                       (else
 *                         (if (local.get $insOk)
 *                           (then (local.set $x (local.get $vRight)))
 *                           (else
 *                             ;; unreachable diagonal: mark -2 and move on
 *                             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (i32.const -2))
 *                             (local.set $vDown (local.get $vRight))
 *                             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *                             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                             (br $h3Done)
 *                           ))))))
 *                 (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *               ))
 *             (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *             ;; snake: follow equal lines
 *             (block $snakeDone
 *               (loop $snake
 *                 (br_if $snakeDone (i32.ne
 *                   (i32.load (i32.add (local.get $ap) (i32.mul (local.get $x) (i32.const 4))))
 *                   (i32.load (i32.add (local.get $bp) (i32.mul (local.get $y) (i32.const 4))))))
 *                 (local.set $x (i32.add (local.get $x) (i32.const 1)))
 *                 (local.set $y (i32.add (local.get $y) (i32.const 1)))
 *                 (br $snake)))
 *             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (local.get $x))
 *             (local.set $vDown (local.get $vRight))
 *             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                         )
 *             (br_if $rowDone (i32.gt_s (local.get $j) (local.get $jEnd)))
 *
 *             (local.set $vRight (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $j) (i32.const 1)) (i32.const 4)))))
 *             (local.set $delX (i32.add (local.get $vDown) (i32.const 1)))
 *             (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight))))
 *             (if (i32.or (i32.gt_u (local.get $x) (local.get $N)) (i32.gt_s (local.get $x) (local.get $lim)))
 *               (then
 *                 ;; a move would pass a text's end: keep the valid move only
 *                 (local.set $k (i32.sub (local.get $j) (local.get $off)))
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $x (select (local.get $delX) (local.get $vRight) (i32.ge_s (local.get $delX) (local.get $vRight)))))
 *                   (else
 *                     (if (local.get $delOk)
 *                       (then (local.set $x (i32.add (local.get $vDown) (i32.const 1))))
 *                       (else
 *                         (if (local.get $insOk)
 *                           (then (local.set $x (local.get $vRight)))
 *                           (else
 *                             ;; unreachable diagonal: mark -2 and move on
 *                             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (i32.const -2))
 *                             (local.set $vDown (local.get $vRight))
 *                             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *                             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                             (br $cols)
 *                           ))))))
 *                 (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *               ))
 *             (local.set $y (i32.add (i32.sub (local.get $x) (local.get $j)) (local.get $off)))
 *             ;; snake: follow equal lines
 *             (block $snakeDone
 *               (loop $snake
 *                 (br_if $snakeDone (i32.ne
 *                   (i32.load (i32.add (local.get $ap) (i32.mul (local.get $x) (i32.const 4))))
 *                   (i32.load (i32.add (local.get $bp) (i32.mul (local.get $y) (i32.const 4))))))
 *                 (local.set $x (i32.add (local.get $x) (i32.const 1)))
 *                 (local.set $y (i32.add (local.get $y) (i32.const 1)))
 *                 (br $snake)))
 *             (i32.store (i32.add (local.get $v) (i32.mul (local.get $j) (i32.const 4))) (local.get $x))
 *             (local.set $vDown (local.get $vRight))
 *             (local.set $j (i32.add (local.get $j) (i32.const 2)))
 *             (local.set $lim (i32.add (local.get $lim) (i32.const 2)))
 *                         (br $cols)))
 *         ;; termination: the goal diagonal reached the end of the old text
 *         (if (i32.eq (i32.load (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (local.get $kt)) (i32.const 4)))) (local.get $N))
 *           (then
 *             ;; tOff[D] = cursor: sentinel so backtrack can size level D-1
 *             (i32.store (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4))) (local.get $cursor))
 *             (return (local.get $d))
 *           ))
 *         ;; keep this level's band slice for the backtrack (growing memory
 *         ;; on demand: the trace region is last, so it can extend freely)
 *         (local.set $count (i32.add (i32.sub (local.get $kHi) (local.get $kLo)) (i32.const 1)))
 *         (local.set $need (i32.add (local.get $tData) (i32.mul (i32.add (local.get $cursor) (local.get $count)) (i32.const 4))))
 *         (local.set $have (i32.mul (memory.size) (i32.const 65536)))
 *         (if (i32.gt_u (local.get $need) (local.get $have))
 *           (then
 *             (if (i32.eq (memory.grow (i32.add (i32.div_u (i32.sub (local.get $need) (local.get $have)) (i32.const 65536)) (i32.const 65))) (i32.const -1))
 *               (then (return (i32.const -2))))
 *           ))
 *         (i32.store (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4))) (local.get $cursor))
 *         (i32.store (i32.add (local.get $tLo) (i32.mul (local.get $d) (i32.const 4))) (local.get $kLo))
 *         (memory.copy
 *           (i32.add (local.get $tData) (i32.mul (local.get $cursor) (i32.const 4)))
 *           (i32.add (local.get $v) (i32.mul (i32.add (local.get $off) (local.get $kLo)) (i32.const 4)))
 *           (i32.mul (local.get $count) (i32.const 4)))
 *         (local.set $cursor (i32.add (local.get $cursor) (local.get $count)))
 *         (local.set $d (i32.add (local.get $d) (i32.const 1)))
 *         (br $levels)))
 *     (i32.const -1)
 *   )
 *   (func (export "backtrack")
 *     (param $ops i32) (param $tOff i32) (param $tLo i32) (param $tData i32)
 *     (param $N i32) (param $M i32) (param $D i32)
 *     (result i32)
 *     (local $x i32) (local $y i32) (local $oi i32) (local $d i32)
 *     (local $prevOff i32) (local $po i32) (local $plen i32) (local $k i32)
 *     (local $iD i32) (local $iU i32) (local $vDown i32) (local $vRight i32)
 *     (local $isDel i32) (local $delOk i32) (local $insOk i32) (local $px i32) (local $py i32)
 *     (local $sn i32)
 *     (local.set $x (local.get $N))
 *     (local.set $y (local.get $M))
 *     (local.set $oi (i32.add (local.get $N) (local.get $M)))
 *     (local.set $d (local.get $D))
 *     (block $btDone
 *       (loop $bt
 *         (br_if $btDone (i32.le_s (local.get $d) (i32.const 0)))
 *         (local.set $prevOff (i32.load (i32.add (local.get $tOff) (i32.mul (i32.sub (local.get $d) (i32.const 1)) (i32.const 4)))))
 *         (local.set $po (i32.load (i32.add (local.get $tLo) (i32.mul (i32.sub (local.get $d) (i32.const 1)) (i32.const 4)))))
 *         (local.set $plen (i32.sub (i32.load (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4)))) (local.get $prevOff)))
 *         (local.set $k (i32.sub (local.get $x) (local.get $y)))
 *         (local.set $iD (i32.sub (i32.sub (local.get $k) (i32.const 1)) (local.get $po)))
 *         (local.set $iU (i32.sub (i32.add (local.get $k) (i32.const 1)) (local.get $po)))
 *         (local.set $vDown (i32.const -2))
 *         (if (i32.and (i32.ge_s (local.get $iD) (i32.const 0)) (i32.lt_s (local.get $iD) (local.get $plen)))
 *           (then (local.set $vDown (i32.load (i32.add (local.get $tData) (i32.mul (i32.add (local.get $prevOff) (local.get $iD)) (i32.const 4)))))))
 *         (local.set $vRight (i32.const -2))
 *         (if (i32.and (i32.ge_s (local.get $iU) (i32.const 0)) (i32.lt_s (local.get $iU) (local.get $plen)))
 *           (then (local.set $vRight (i32.load (i32.add (local.get $tData) (i32.mul (i32.add (local.get $prevOff) (local.get $iU)) (i32.const 4)))))))
 *         ;; which move made this point: same decision as the forward pass
 *         (if (i32.eq (local.get $k) (i32.sub (i32.const 0) (local.get $d)))
 *           (then (local.set $isDel (i32.const 0)))
 *           (else
 *             (if (i32.eq (local.get $k) (local.get $d))
 *               (then (local.set $isDel (i32.const 1)))
 *               (else
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $isDel (i32.ge_s (i32.add (local.get $vDown) (i32.const 1)) (local.get $vRight))))
 *                   (else (local.set $isDel (local.get $delOk))))))))
 *         (if (local.get $isDel)
 *           (then (local.set $px (i32.add (local.get $vDown) (i32.const 1))))
 *           (else (local.set $px (local.get $vRight))))
 *         (local.set $py (i32.sub (local.get $px) (local.get $k)))
 *         ;; the snake from (px, py) to (x, y) is equal lines
 *         (local.set $sn (i32.sub (local.get $x) (local.get $px)))
 *         (block $snDone
 *           (loop $snLoop
 *             (br_if $snDone (i32.le_s (local.get $sn) (i32.const 0)))
 *             (local.set $oi (i32.sub (local.get $oi) (i32.const 1)))
 *             (i32.store8 (i32.add (local.get $ops) (local.get $oi)) (i32.const 0))
 *             (local.set $sn (i32.sub (local.get $sn) (i32.const 1)))
 *             (br $snLoop)))
 *         (if (local.get $isDel)
 *           (then
 *             (local.set $oi (i32.sub (local.get $oi) (i32.const 1)))
 *             (i32.store8 (i32.add (local.get $ops) (local.get $oi)) (i32.const 1))
 *             (local.set $x (i32.sub (local.get $px) (i32.const 1)))
 *             (local.set $y (local.get $py)))
 *           (else
 *             (local.set $oi (i32.sub (local.get $oi) (i32.const 1)))
 *             (i32.store8 (i32.add (local.get $ops) (local.get $oi)) (i32.const 2))
 *             (local.set $x (local.get $px))
 *             (local.set $y (i32.sub (local.get $py) (i32.const 1)))))
 *         (local.set $d (i32.sub (local.get $d) (i32.const 1)))
 *         (br $bt)))
 *     ;; level 0 is the snake from (0, 0) to (x, y): all equal lines
 *     (block $zDone
 *       (loop $zLoop
 *         (br_if $zDone (i32.le_s (local.get $x) (i32.const 0)))
 *         (local.set $oi (i32.sub (local.get $oi) (i32.const 1)))
 *         (i32.store8 (i32.add (local.get $ops) (local.get $oi)) (i32.const 0))
 *         (local.set $x (i32.sub (local.get $x) (i32.const 1)))
 *         (br $zLoop)))
 *     (local.get $oi)
 *   )
 *   ;; One change-run record for the emit passes: 5 i32 at $runs +
 *   ;; 20 * $idx: start, oldStart, del, newStart, ins.
 *   (func $storeRun (param $runs i32) (param $idx i32) (param $start i32) (param $oldStart i32) (param $del i32) (param $newStart i32) (param $ins i32)
 *     (local $rp i32)
 *     (local.set $rp (i32.add (local.get $runs) (i32.mul (local.get $idx) (i32.const 20))))
 *     (i32.store (local.get $rp) (local.get $start))
 *     (i32.store (i32.add (local.get $rp) (i32.const 4)) (local.get $oldStart))
 *     (i32.store (i32.add (local.get $rp) (i32.const 8)) (local.get $del))
 *     (i32.store (i32.add (local.get $rp) (i32.const 12)) (local.get $newStart))
 *     (i32.store (i32.add (local.get $rp) (i32.const 16)) (local.get $ins)))
 *
 *   ;; Backtrack that writes a segment list instead of per-line ops.
 *   ;; Same walk and the same move decisions as backtrack; each snake
 *   ;; becomes one (0, length) segment and each edit one (1, 1) delete
 *   ;; or (2, 1) insert segment. Segments are 8-byte (kind, count) pairs
 *   ;; written backward from slot 2D + 2, exactly as backtrack writes
 *   ;; ops backward, so reading slots from the returned start index
 *   ;; upward gives the forward stream. At most 2D + 1 segments are
 *   ;; written; the caller's buffer needs 2D + 4 slots. Returns the
 *   ;; start slot index (segment count = 2D + 2 - result).
 * (func (export "backtrackR")
 *     (param $seg i32) (param $tOff i32) (param $tLo i32) (param $tData i32)
 *     (param $N i32) (param $M i32) (param $D i32)
 *     (result i32)
 *     (local $x i32) (local $y i32) (local $si i32) (local $sp i32) (local $d i32)
 *     (local $prevOff i32) (local $po i32) (local $plen i32) (local $k i32)
 *     (local $iD i32) (local $iU i32) (local $vDown i32) (local $vRight i32)
 *     (local $isDel i32) (local $delOk i32) (local $insOk i32) (local $px i32) (local $py i32)
 *     (local $sn i32)
 *     (local.set $x (local.get $N))
 *     (local.set $y (local.get $M))
 *     (local.set $si (i32.add (i32.mul (local.get $D) (i32.const 2)) (i32.const 2)))
 *     (local.set $d (local.get $D))
 *     (block $btDone
 *       (loop $bt
 *         (br_if $btDone (i32.le_s (local.get $d) (i32.const 0)))
 *         (local.set $prevOff (i32.load (i32.add (local.get $tOff) (i32.mul (i32.sub (local.get $d) (i32.const 1)) (i32.const 4)))))
 *         (local.set $po (i32.load (i32.add (local.get $tLo) (i32.mul (i32.sub (local.get $d) (i32.const 1)) (i32.const 4)))))
 *         (local.set $plen (i32.sub (i32.load (i32.add (local.get $tOff) (i32.mul (local.get $d) (i32.const 4)))) (local.get $prevOff)))
 *         (local.set $k (i32.sub (local.get $x) (local.get $y)))
 *         (local.set $iD (i32.sub (i32.sub (local.get $k) (i32.const 1)) (local.get $po)))
 *         (local.set $iU (i32.sub (i32.add (local.get $k) (i32.const 1)) (local.get $po)))
 *         (local.set $vDown (i32.const -2))
 *         (if (i32.and (i32.ge_s (local.get $iD) (i32.const 0)) (i32.lt_s (local.get $iD) (local.get $plen)))
 *           (then (local.set $vDown (i32.load (i32.add (local.get $tData) (i32.mul (i32.add (local.get $prevOff) (local.get $iD)) (i32.const 4)))))))
 *         (local.set $vRight (i32.const -2))
 *         (if (i32.and (i32.ge_s (local.get $iU) (i32.const 0)) (i32.lt_s (local.get $iU) (local.get $plen)))
 *           (then (local.set $vRight (i32.load (i32.add (local.get $tData) (i32.mul (i32.add (local.get $prevOff) (local.get $iU)) (i32.const 4)))))))
 *         ;; which move made this point: same decision as the forward pass
 *         (if (i32.eq (local.get $k) (i32.sub (i32.const 0) (local.get $d)))
 *           (then (local.set $isDel (i32.const 0)))
 *           (else
 *             (if (i32.eq (local.get $k) (local.get $d))
 *               (then (local.set $isDel (i32.const 1)))
 *               (else
 *                 (local.set $delOk (i32.and (i32.ge_s (local.get $vDown) (i32.const 0)) (i32.lt_s (local.get $vDown) (local.get $N))))
 *                 (local.set $insOk (i32.and (i32.ge_s (local.get $vRight) (i32.const 0))
 *                   (i32.lt_s (i32.sub (local.get $vRight) (i32.add (local.get $k) (i32.const 1))) (local.get $M))))
 *                 (if (i32.and (local.get $delOk) (local.get $insOk))
 *                   (then (local.set $isDel (i32.ge_s (i32.add (local.get $vDown) (i32.const 1)) (local.get $vRight))))
 *                   (else (local.set $isDel (local.get $delOk))))))))
 *         (if (local.get $isDel)
 *           (then (local.set $px (i32.add (local.get $vDown) (i32.const 1))))
 *           (else (local.set $px (local.get $vRight))))
 *         (local.set $py (i32.sub (local.get $px) (local.get $k)))
 *         ;; the snake from (px, py) to (x, y) is equal lines
 *         (local.set $sn (i32.sub (local.get $x) (local.get $px)))
 *         (if (i32.gt_s (local.get $sn) (i32.const 0))
 *           (then
 *             (local.set $si (i32.sub (local.get $si) (i32.const 1)))
 *             (local.set $sp (i32.add (local.get $seg) (i32.mul (local.get $si) (i32.const 8))))
 *             (i32.store (local.get $sp) (i32.const 0))
 *             (i32.store (i32.add (local.get $sp) (i32.const 4)) (local.get $sn))))
 *         (local.set $si (i32.sub (local.get $si) (i32.const 1)))
 *         (local.set $sp (i32.add (local.get $seg) (i32.mul (local.get $si) (i32.const 8))))
 *         (i32.store (local.get $sp) (select (i32.const 1) (i32.const 2) (local.get $isDel)))
 *         (i32.store (i32.add (local.get $sp) (i32.const 4)) (i32.const 1))
 *         (if (local.get $isDel)
 *           (then
 *             (local.set $x (i32.sub (local.get $px) (i32.const 1)))
 *             (local.set $y (local.get $py)))
 *           (else
 *             (local.set $x (local.get $px))
 *             (local.set $y (i32.sub (local.get $py) (i32.const 1)))))
 *         (local.set $d (i32.sub (local.get $d) (i32.const 1)))
 *         (br $bt)))
 *     ;; level 0 is the snake from (0, 0) to (x, y): one EQ segment
 *     (if (i32.gt_s (local.get $x) (i32.const 0))
 *       (then
 *         (local.set $si (i32.sub (local.get $si) (i32.const 1)))
 *         (local.set $sp (i32.add (local.get $seg) (i32.mul (local.get $si) (i32.const 8))))
 *         (i32.store (local.get $sp) (i32.const 0))
 *         (i32.store (i32.add (local.get $sp) (i32.const 4)) (local.get $x))))
 *     (local.get $si)
 *   )
 *
 *   ;; Assemble the whole patch text, like emit, but take the change
 *   ;; structure from backtrackR's segment list ($seg, $segCount pairs of
 *   ;; kind/count) framed by the trimmed prefix/suffix lengths $pre/$suf
 *   ;; instead of a full per-line op list. From the hunk counting on,
 *   ;; this is emit's code unchanged; the runs it consumes are the same
 *   ;; 5-i32 records (start, oldStart, del, newStart, ins) in $runs.
 * (func (export "emitR") (param $seg i32) (param $segCount i32) (param $pre i32) (param $suf i32) (param $n i32) (param $m i32)
 *       (param $offA i32) (param $lenA i32) (param $offB i32) (param $lenB i32)
 *       (param $oldBare i32) (param $newBare i32) (param $runs i32) (param $numBuf i32) (param $outBase i32) (result i32)
 *     (local $t i32) (local $oi i32) (local $nj i32) (local $deleted i32) (local $inserted i32) (local $nruns i32)
 *     (local $start i32) (local $oldStart i32) (local $newStart i32) (local $del i32) (local $ins i32)
 *     (local $rp i32) (local $nhunks i32) (local $prevEnd i32) (local $out i32)
 *     (local $r i32) (local $rEnd i32) (local $ri i32) (local $q i32)
 *     (local $fOldStart i32) (local $fDel i32) (local $fNewStart i32)
 *     (local $lOldStart i32) (local $lDel i32) (local $lNewStart i32) (local $lIns i32)
 *     (local $before i32) (local $after i32) (local $hOldStart i32) (local $hOldEnd i32) (local $hNewStart i32) (local $hNewEnd i32)
 *     (local $ci i32) (local $cj i32) (local $gap i32) (local $runOff i32) (local $nextOff i32)
 *     (local $gi i32) (local $gp i32) (local $kind i32) (local $cnt i32) (local $inRun i32)
 *     ;; pass 1: runs, rebuilt from backtrackR's segment list instead of
 *     ;; a per-line op walk. Segments are (kind, count) pairs: 0 = EQ,
 *     ;; 1 = DEL, 2 = INS (edit counts are 1). The trimmed prefix acts as
 *     ;; a virtual EQ segment of length $pre before the list and the
 *     ;; suffix ($suf) as one after it, so the runs, totals and positions
 *     ;; reconstructed here are exactly the ones emit's op walk builds.
 *     (local.set $oi (local.get $pre))
 *     (local.set $nj (local.get $pre))
 *     (local.set $t (local.get $pre))
 *     (local.set $gi (i32.const 0))
 *     (block $sgdone
 *       (loop $sg
 *         (br_if $sgdone (i32.ge_u (local.get $gi) (local.get $segCount)))
 *         (local.set $gp (i32.add (local.get $seg) (i32.mul (local.get $gi) (i32.const 8))))
 *         (local.set $kind (i32.load (local.get $gp)))
 *         (local.set $cnt (i32.load (i32.add (local.get $gp) (i32.const 4))))
 *         (if (i32.eqz (local.get $kind))
 *           (then
 *             ;; EQ segment: close any open change run, then advance
 *             (if (local.get $inRun)
 *               (then
 *                 (call $storeRun (local.get $runs) (local.get $nruns) (local.get $start) (local.get $oldStart) (local.get $del) (local.get $newStart) (local.get $ins))
 *                 (local.set $nruns (i32.add (local.get $nruns) (i32.const 1)))
 *                 (local.set $inRun (i32.const 0))))
 *             (local.set $oi (i32.add (local.get $oi) (local.get $cnt)))
 *             (local.set $nj (i32.add (local.get $nj) (local.get $cnt)))
 *             (local.set $t (i32.add (local.get $t) (local.get $cnt))))
 *           (else
 *             (if (i32.eqz (local.get $inRun))
 *               (then
 *                 (local.set $start (local.get $t))
 *                 (local.set $oldStart (local.get $oi))
 *                 (local.set $newStart (local.get $nj))
 *                 (local.set $del (i32.const 0))
 *                 (local.set $ins (i32.const 0))
 *                 (local.set $inRun (i32.const 1))))
 *             (if (i32.eq (local.get $kind) (i32.const 1))
 *               (then
 *                 (local.set $del (i32.add (local.get $del) (local.get $cnt)))
 *                 (local.set $deleted (i32.add (local.get $deleted) (local.get $cnt)))
 *                 (local.set $oi (i32.add (local.get $oi) (local.get $cnt))))
 *               (else
 *                 (local.set $ins (i32.add (local.get $ins) (local.get $cnt)))
 *                 (local.set $inserted (i32.add (local.get $inserted) (local.get $cnt)))
 *                 (local.set $nj (i32.add (local.get $nj) (local.get $cnt)))))
 *             (local.set $t (i32.add (local.get $t) (local.get $cnt)))))
 *         (local.set $gi (i32.add (local.get $gi) (i32.const 1)))
 *         (br $sg)))
 *     ;; the segment stream can end on an edit: close the trailing run
 *     (if (local.get $inRun)
 *       (then
 *         (call $storeRun (local.get $runs) (local.get $nruns) (local.get $start) (local.get $oldStart) (local.get $del) (local.get $newStart) (local.get $ins))
 *         (local.set $nruns (i32.add (local.get $nruns) (i32.const 1)))
 *         (local.set $inRun (i32.const 0))))
 *     ;; count hunks (gap of kept old lines between runs <= 6 merges)
 *     (local.set $prevEnd (i32.const -100))
 *     (local.set $r (i32.const 0))
 *     (block $hcdone
 *       (loop $hc
 *         (br_if $hcdone (i32.ge_u (local.get $r) (local.get $nruns)))
 *         (local.set $rp (i32.add (local.get $runs) (i32.mul (local.get $r) (i32.const 20))))
 *         (local.set $oldStart (i32.load (i32.add (local.get $rp) (i32.const 4))))
 *         (if (i32.gt_s (i32.sub (local.get $oldStart) (local.get $prevEnd)) (i32.const 6))
 *           (then (local.set $nhunks (i32.add (local.get $nhunks) (i32.const 1)))))
 *         (local.set $prevEnd (i32.add (local.get $oldStart) (i32.load (i32.add (local.get $rp) (i32.const 8)))))
 *         (local.set $r (i32.add (local.get $r) (i32.const 1)))
 *         (br $hc)))
 *     ;; header
 *     (local.set $out (local.get $outBase))
 *     (memory.copy (local.get $out) (i32.const 0) (i32.const 19))
 *     (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 19)) (local.get $numBuf) (local.get $n)))
 *     (memory.copy (local.get $out) (i32.const 19) (i32.const 5))
 *     (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 5)) (local.get $numBuf) (local.get $m)))
 *     (memory.copy (local.get $out) (i32.const 24) (i32.const 7))
 *     (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 7)) (local.get $numBuf) (local.get $nhunks)))
 *     (memory.copy (local.get $out) (i32.const 31) (i32.const 9))
 *     (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 9)) (local.get $numBuf) (local.get $deleted)))
 *     (memory.copy (local.get $out) (i32.const 40) (i32.const 10))
 *     (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 10)) (local.get $numBuf) (local.get $inserted)))
 *     (i32.store8 (local.get $out) (i32.const 10))
 *     (local.set $out (i32.add (local.get $out) (i32.const 1)))
 *     ;; pass 2: hunks
 *     (local.set $r (i32.const 0))
 *     (block $hkdone
 *       (loop $hk
 *         (br_if $hkdone (i32.ge_u (local.get $r) (local.get $nruns)))
 *         ;; find hunk end
 *         (local.set $rEnd (local.get $r))
 *         (block $gedone
 *           (loop $ge
 *             (br_if $gedone (i32.ge_u (i32.add (local.get $rEnd) (i32.const 1)) (local.get $nruns)))
 *             (local.set $rp (i32.add (local.get $runs) (i32.mul (local.get $rEnd) (i32.const 20))))
 *             (local.set $nextOff (i32.add (local.get $runs) (i32.mul (i32.add (local.get $rEnd) (i32.const 1)) (i32.const 20))))
 *             (br_if $gedone (i32.gt_s (i32.sub (i32.load (i32.add (local.get $nextOff) (i32.const 4))) (i32.add (i32.load (i32.add (local.get $rp) (i32.const 4))) (i32.load (i32.add (local.get $rp) (i32.const 8))))) (i32.const 6)))
 *             (local.set $rEnd (i32.add (local.get $rEnd) (i32.const 1)))
 *             (br $ge)))
 *         (local.set $rp (i32.add (local.get $runs) (i32.mul (local.get $r) (i32.const 20))))
 *         (local.set $fOldStart (i32.load (i32.add (local.get $rp) (i32.const 4))))
 *         (local.set $fDel (i32.load (i32.add (local.get $rp) (i32.const 8))))
 *         (local.set $fNewStart (i32.load (i32.add (local.get $rp) (i32.const 12))))
 *         (local.set $rp (i32.add (local.get $runs) (i32.mul (local.get $rEnd) (i32.const 20))))
 *         (local.set $lOldStart (i32.load (i32.add (local.get $rp) (i32.const 4))))
 *         (local.set $lDel (i32.load (i32.add (local.get $rp) (i32.const 8))))
 *         (local.set $lNewStart (i32.load (i32.add (local.get $rp) (i32.const 12))))
 *         (local.set $lIns (i32.load (i32.add (local.get $rp) (i32.const 16))))
 *         (local.set $before (select (local.get $fOldStart) (i32.const 3) (i32.lt_u (local.get $fOldStart) (i32.const 3))))
 *         (local.set $after (i32.sub (local.get $n) (i32.add (local.get $lOldStart) (local.get $lDel))))
 *         (if (i32.gt_u (local.get $after) (i32.const 3)) (then (local.set $after (i32.const 3))))
 *         (local.set $hOldStart (i32.sub (local.get $fOldStart) (local.get $before)))
 *         (local.set $hOldEnd (i32.add (i32.add (local.get $lOldStart) (local.get $lDel)) (local.get $after)))
 *         (local.set $hNewStart (i32.sub (local.get $fNewStart) (local.get $before)))
 *         (local.set $hNewEnd (i32.add (i32.add (local.get $lNewStart) (local.get $lIns)) (local.get $after)))
 *         ;; hunk header: "@ <hOldStart+1> <hOldEnd-hOldStart> <hNewStart+1> <hNewEnd-hNewStart>\n"
 *         (memory.copy (local.get $out) (i32.const 52) (i32.const 2))
 *         (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 2)) (local.get $numBuf) (i32.add (local.get $hOldStart) (i32.const 1))))
 *         (i32.store8 (local.get $out) (i32.const 32))
 *         (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 1)) (local.get $numBuf) (i32.sub (local.get $hOldEnd) (local.get $hOldStart))))
 *         (i32.store8 (local.get $out) (i32.const 32))
 *         (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 1)) (local.get $numBuf) (i32.add (local.get $hNewStart) (i32.const 1))))
 *         (i32.store8 (local.get $out) (i32.const 32))
 *         (local.set $out (call $writenum (i32.add (local.get $out) (i32.const 1)) (local.get $numBuf) (i32.sub (local.get $hNewEnd) (local.get $hNewStart))))
 *         (i32.store8 (local.get $out) (i32.const 10))
 *         (local.set $out (i32.add (local.get $out) (i32.const 1)))
 *         (local.set $ci (local.get $hOldStart))
 *         (local.set $cj (local.get $hNewStart))
 *         ;; leading context
 *         (local.set $q (i32.const 0))
 *         (block $b4done
 *           (loop $b4
 *             (br_if $b4done (i32.ge_u (local.get $q) (local.get $before)))
 *             (local.set $out (call $emitLineW (local.get $out) (i32.const 61) (i32.load (i32.add (local.get $offA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.load (i32.add (local.get $lenA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.or (i32.lt_u (local.get $ci) (i32.sub (local.get $n) (i32.const 1))) (i32.eqz (local.get $oldBare)))))
 *             (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
 *             (local.set $cj (i32.add (local.get $cj) (i32.const 1)))
 *             (local.set $q (i32.add (local.get $q) (i32.const 1)))
 *             (br $b4)))
 *         ;; runs of this hunk
 *         (local.set $ri (local.get $r))
 *         (block $ridone
 *           (loop $rilp
 *             (br_if $ridone (i32.gt_u (local.get $ri) (local.get $rEnd)))
 *             (local.set $runOff (i32.add (local.get $runs) (i32.mul (local.get $ri) (i32.const 20))))
 *             (local.set $del (i32.load (i32.add (local.get $runOff) (i32.const 8))))
 *             (local.set $ins (i32.load (i32.add (local.get $runOff) (i32.const 16))))
 *             (local.set $q (i32.const 0))
 *             (block $ddone
 *               (loop $dlp
 *                 (br_if $ddone (i32.ge_u (local.get $q) (local.get $del)))
 *                 (local.set $out (call $emitLineW (local.get $out) (i32.const 45) (i32.load (i32.add (local.get $offA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.load (i32.add (local.get $lenA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.or (i32.lt_u (local.get $ci) (i32.sub (local.get $n) (i32.const 1))) (i32.eqz (local.get $oldBare)))))
 *                 (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
 *                 (local.set $q (i32.add (local.get $q) (i32.const 1)))
 *                 (br $dlp)))
 *             (local.set $q (i32.const 0))
 *             (block $idone2
 *               (loop $ilp2
 *                 (br_if $idone2 (i32.ge_u (local.get $q) (local.get $ins)))
 *                 (local.set $out (call $emitLineW (local.get $out) (i32.const 43) (i32.load (i32.add (local.get $offB) (i32.mul (local.get $cj) (i32.const 4)))) (i32.load (i32.add (local.get $lenB) (i32.mul (local.get $cj) (i32.const 4)))) (i32.or (i32.lt_u (local.get $cj) (i32.sub (local.get $m) (i32.const 1))) (i32.eqz (local.get $newBare)))))
 *                 (local.set $cj (i32.add (local.get $cj) (i32.const 1)))
 *                 (local.set $q (i32.add (local.get $q) (i32.const 1)))
 *                 (br $ilp2)))
 *             (if (i32.lt_u (local.get $ri) (local.get $rEnd))
 *               (then
 *                 (local.set $nextOff (i32.add (local.get $runs) (i32.mul (i32.add (local.get $ri) (i32.const 1)) (i32.const 20))))
 *                 (local.set $gap (i32.sub (i32.load (i32.add (local.get $nextOff) (i32.const 4))) (i32.add (i32.load (i32.add (local.get $runOff) (i32.const 4))) (i32.load (i32.add (local.get $runOff) (i32.const 8))))))
 *                 (local.set $q (i32.const 0))
 *                 (block $gdone
 *                   (loop $glp
 *                     (br_if $gdone (i32.ge_u (local.get $q) (local.get $gap)))
 *                     (local.set $out (call $emitLineW (local.get $out) (i32.const 61) (i32.load (i32.add (local.get $offA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.load (i32.add (local.get $lenA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.or (i32.lt_u (local.get $ci) (i32.sub (local.get $n) (i32.const 1))) (i32.eqz (local.get $oldBare)))))
 *                     (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
 *                     (local.set $cj (i32.add (local.get $cj) (i32.const 1)))
 *                     (local.set $q (i32.add (local.get $q) (i32.const 1)))
 *                     (br $glp)))))
 *             (local.set $ri (i32.add (local.get $ri) (i32.const 1)))
 *             (br $rilp)))
 *         ;; trailing context
 *         (local.set $q (i32.const 0))
 *         (block $afdone
 *           (loop $aflp
 *             (br_if $afdone (i32.ge_u (local.get $q) (local.get $after)))
 *             (local.set $out (call $emitLineW (local.get $out) (i32.const 61) (i32.load (i32.add (local.get $offA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.load (i32.add (local.get $lenA) (i32.mul (local.get $ci) (i32.const 4)))) (i32.or (i32.lt_u (local.get $ci) (i32.sub (local.get $n) (i32.const 1))) (i32.eqz (local.get $oldBare)))))
 *             (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
 *             (local.set $cj (i32.add (local.get $cj) (i32.const 1)))
 *             (local.set $q (i32.add (local.get $q) (i32.const 1)))
 *             (br $aflp)))
 *         (local.set $r (i32.add (local.get $rEnd) (i32.const 1)))
 *         (br $hk)))
 *     (i32.sub (local.get $out) (local.get $outBase)))
 * )
 *
 */

const PIPELINE_WASM_B64 =
  'AGFzbQEAAAABmwEMYAN/f38Bf2ACf38Bf2AEf39/fwF/YA1/f39/f39/f39/f39/AX9gEn9/f39/f39/f39/f39/f39/fwBgB39/f39/f38Bf2AJf39/f39/f39/AX9gE39/f39/f39/f39/f39/f39/f38Bf2AFf39/f38Bf2AGf39/f39/AX9gB39/f39/f38AYA9/f39/f39/f39/f39/f38BfwMWFQABAQIDBAUGBwAIAwYJBgYGBQoFCwUDAQABBgYBfwFBAAsHfgwGbWVtb3J5AgAKY291bnRMaW5lcwADC3NwbGl0SW50ZXJuAAUDZHViAAgEZW1pdAALB2ZvcndhcmQADAhmb3J3YXJkMgAOCGZvcndhcmQzAA8IZm9yd2FyZDQAEAliYWNrdHJhY2sAEQpiYWNrdHJhY2tSABMFZW1pdFIAFAqTVxWbAQECfyACQXhxIQQCQANAIAMgBE8NASAAIANqKQMAIAEgA2opAwBSBEBBAA8LIANBCGohAwwACwsgAkF8cSEEAkADQCADIARPDQEgACADaigCACABIANqKAIARwRAQQAPCyADQQRqIQMMAAsLAkADQCADIAJPDQEgACADai0AACABIANqLQAARwRAQQAPCyADQQFqIQMMAAsLQQELcAEDf0HFu/KIeCABcyECIAFBfHEhBAJAA0AgAyAETw0BIAIgACADaigCAHNBk4OACGwhAiADQQRqIQMMAAsLAkADQCADIAFPDQEgAiAAIANqLQAAc0GTg4AIbCECIANBAWohAwwACwsgAiACQQ12cwueAQEDfyABRQRAQQAPCwJAA0AgAkEEaiABSw0BIAAgAmooAgBBipSo0ABzIQQgAyAEQf/+/fsHcUH//v37B2ogBHJBf3NBgIGChHhxaWohAyACQQRqIQIMAAsLAkADQCACIAFPDQEgACACai0AAEEKRgRAIANBAWohAwsgAkEBaiECDAALCyAAIAFBAWtqLQAAQQpGBEAgAw8LIANBAWoLDwAgACABEAIgAiADEAJqC44FAhJ/A34CQANAIA4gAU8NASABIQ9BACEQIA4hDQJAA0AgDUEIaiABSw0BIAAgDWopAwAhHyAfQoqUqNCgwYKFCoUhICAgQv/+/fv379+//wCDQv/+/fv379+//wB8ICCEQn+FQoCBgoSIkKDAgH+DISEgIUIAUgRAIA0gIXpCA4inaiEPQQEhEAwCCyANQQhqIQ0MAAsLIBBFBEACQANAIA0gAU8NASAAIA1qLQAAQQpGBEAgDSEPQQEhEAwCCyANQQFqIQ0MAAsLCyAPIA5rIRIgACAOaiEbIBJBBE8EQCAbKAIAIBJzQZODgAhsIRMgEyAbIBJBAXZBfHFqKAIAc0G93MqVfGwhEyATIBsgEkEEa2ooAgBzQa/W074CbCETBUHFu/KIeCAScyETQQAhFAJAA0AgFCASTw0BIBMgGyAUai0AAHNBk4OACGwhEyAUQQFqIRQMAAsLCyATIBNBDXZzIRMgEyAIcSEXQQEhHgJAA0AgF0ECdCEYIAUgGGooAgAhGSAZQX9GBEAjACEaIAUgGGogGjYCACAGIBhqIBs2AgAgByAYaiASNgIAIwBBAWokAAwCCyAHIBhqKAIAIBJGIAYgGGooAgAgGyASEABxBEAgGSEaDAILIBdBAWogCHEhFyAeQQFqIR4gHiAIQQFqSwRAIAxBATYCAEF/DwsMAAsLIAMgEUEEbGogGzYCACAEIBFBBGxqIBI2AgAgGkECbCAQaiEcIAIgEUEEbGogHDYCACAKIBxBCGxqIR0gHUEEaigCACALRwRAIB1BBGogCzYCACAdQQE2AgAFIB0gHSgCAEEBajYCAAsgEUEBaiERIA8gEGohDgwACwsgAiARQQRsaiAJNgIAIBEL4QIBBn8gDUEBayESQQAkACAOQRRqQQA2AgAgCkH/ASANQQRs/AsAIAAgASAEIAUgBiAKIAsgDCASQX8gDyARIA5BFGoQBCETIBNBf0YhFyAXRQRAIAIgAyAHIAggCSAKIAsgDCASQX4gECARIA5BFGoQBCEUIBRBf0YhFwsgFwRAIA5BADYCACAOQQRqQQA2AgAgDkEIakEANgIAIA5BDGpBADYCACAOQRBqQQA2AgAFAkADQCAVIBNPDQEgFSAUTw0BIAQgFUEEbGooAgAgByAVQQRsaigCAEcNASAVQQFqIRUMAAsLAkADQCAWIBMgFWtPDQEgFiAUIBVrTw0BIAQgE0EBayAWa0EEbGooAgAgByAUQQFrIBZrQQRsaigCAEcNASAWQQFqIRYMAAsLIA4gEzYCACAOQQRqIBQ2AgAgDkEIaiAVNgIAIA5BDGogFjYCACAOQRBqIwBBAmw2AgALC7cDAQ9/IAMgAmshByAFIARrIQggByAIaiEJIAkhCgJAA0AgFUECIAlsSg0BIAYgFUEEbGpBfjYCACAVQQFqIRUMAAsLIAYgCkEBakEEbGpBADYCAAJAA0AgCyAJSg0BIAogC2shDCAGIAxBAWtBBGxqKAIAIQ5BACALayENAkADQCANIAtKDQEgBiAMQQFqQQRsaigCACEPIA5BAWohECAQIA8gECAPThshESARIA1rIRIgESAHSyASIAhKcgRAIA5BAE4gDiAHSHEhEyAPQQBOIA8gDUEBamsgCEhxIRQgEyAUcQRAIBAgDyAQIA9OGyERBSATBEAgDkEBaiERBSAUBEAgDyERBSAGIAxBBGxqQX42AgAgDyEOIA1BAmohDSAMQQJqIQwMBAsLCyARIA1rIRILAkADQCARIAdODQEgEiAITg0BIAAgAiARakEEbGooAgAgASAEIBJqQQRsaigCAEcNASARQQFqIREgEkEBaiESDAALCyAGIAxBBGxqIBE2AgAgDyEOIBEgB0YgEiAIRnEEQCALDwsgDUECaiENIAxBAmohDAwACwsgC0EBaiELDAALCyAJC+kDAQl/AkADQCACIANODQEgBCAFTg0BIAAgAkEEbGooAgAgASAEQQRsaigCAEcNASACQQFqIQIgBEEBaiEEDAALCwJAA0AgAyACTA0BIAUgBEwNASAAIANBAWtBBGxqKAIAIAEgBUEBa0EEbGooAgBHDQEgA0EBayEDIAVBAWshBQwACwsgAyACayEJIAUgBGshCiAJRQRAIAoPCyAKRQRAIAkPCyAJQTBMIApBMExxBEAgByEOIAghD0EAIQsCQANAIAsgCkoNASAOIAtBBGxqQQA2AgAgC0EBaiELDAALC0EBIQsCQANAIAsgCUoNASAPQQA2AgAgACACIAtBAWtqQQRsaigCACENQQEhDAJAA0AgDCAKSg0BIA0gASAEIAxBAWtqQQRsaigCAEYEQCAPIAxBBGxqIA4gDEEBa0EEbGooAgBBAWo2AgAFIA8gDEEEbGogDiAMQQRsaigCACAPIAxBAWtBBGxqKAIAIA4gDEEEbGooAgAgDyAMQQFrQQRsaigCAE4bNgIACyAMQQFqIQwMAAsLIA4hECAPIQ4gECEPIAtBAWohCwwACwsgDiAKQQRsaigCACERIAkgCmpBAiARbGsPCyAJIApqQfQDTARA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';

let pipeInst = null;
let pipeEpoch = 0;
try {
  const bytes = Uint8Array.from(atob(PIPELINE_WASM_B64), (c) => c.charCodeAt(0));
  pipeInst = new WebAssembly.Instance(new WebAssembly.Module(bytes), {});
} catch (e) {
  pipeInst = null;
}

const utf8Encoder = new TextEncoder();
const utf8Decoder = new TextDecoder();

function runPipe(input) {
  const inst = pipeInst;
  const mem = inst.exports.memory;
  const inOld = 1024;
  // Write both texts into the module as UTF-8, directly when possible
  // (a text of L code units needs at most 3L bytes, so the views are
  // always large enough; the byte counts come back in `written`).
  const reserve = inOld + 3 * input.old.length + 64 + 3 * input.new.length + 64;
  if (mem.buffer.byteLength < reserve) {
    mem.grow(Math.ceil((reserve - mem.buffer.byteLength) / 65536));
  }
  let obLen = -1;
  let nbLen = -1;
  let inNew = 0;
  if (typeof utf8Encoder.encodeInto === 'function') {
    const r1 = utf8Encoder.encodeInto(input.old, new Uint8Array(mem.buffer, inOld, 3 * input.old.length + 64));
    if (r1.read === input.old.length) {
      obLen = r1.written;
      inNew = (inOld + obLen + 64 + 3) & ~3;
      if (mem.buffer.byteLength < inNew + 3 * input.new.length + 64) {
        mem.grow(Math.ceil((inNew + 3 * input.new.length + 64 - mem.buffer.byteLength) / 65536));
      }
      const r2 = utf8Encoder.encodeInto(input.new, new Uint8Array(mem.buffer, inNew, 3 * input.new.length + 64));
      if (r2.read === input.new.length) nbLen = r2.written;
    }
  }
  if (obLen < 0 || nbLen < 0) {
    const ob = utf8Encoder.encode(input.old);
    const nb = utf8Encoder.encode(input.new);
    obLen = ob.length;
    nbLen = nb.length;
    inNew = (inOld + obLen + 64 + 3) & ~3;
    const inputsEnd0 = inNew + nbLen;
    if (mem.buffer.byteLength < inputsEnd0) {
      mem.grow(Math.ceil((inputsEnd0 - mem.buffer.byteLength) / 65536));
    }
    const u8 = new Uint8Array(mem.buffer);
    u8.set(ob, inOld);
    u8.set(nb, inNew);
  }
  const inputsEnd = inNew + nbLen;
  // Regions are sized from byte-count upper bounds (a text of B bytes
  // has at most B + 1 lines), so no counting pass is needed. The
  // intern table is sized from an estimate (average line >= 16 bytes);
  // if a pathological input overflows it, splitIntern flags it and
  // this run falls back to runV5.
  const maxLinesB = obLen + nbLen + 2;
  let tableSize = 1024;
  const estLines = (obLen + nbLen) >> 3;
  while (tableSize < 2 * estLines + 2 && tableSize < 4194304) tableSize *= 2;
  const aIds = (inputsEnd + 64 + 3) & ~3;
  const offA = aIds + 4 * (maxLinesB + 1);
  const lenA = offA + 4 * maxLinesB;
  const bIds = lenA + 4 * maxLinesB;
  const offB = bIds + 4 * (maxLinesB + 1);
  const lenB = offB + 4 * maxLinesB;
  const htId = lenB + 4 * maxLinesB;
  const htPtr = htId + 4 * tableSize;
  const htLen = htPtr + 4 * tableSize;
  const out = htLen + 4 * tableSize;
  // Anchor-bound scratch (sized by upper bounds on lines and ids).
  // The count arrays hold (value, epoch) pairs maintained by
  // splitIntern itself; the epoch makes stale counts from earlier
  // calls invisible without any clearing pass.
  const maxIdsB = 2 * maxLinesB + 4;
  const cntA = out + 32;
  const cntB = cntA + 8 * maxIdsB;
  const posB = cntB + 8 * maxIdsB;
  const candI = posB + 4 * maxIdsB;
  const candJ = candI + 4 * maxLinesB;
  const tails = candJ + 4 * maxLinesB;
  const tailsIdx = tails + 4 * maxLinesB;
  const prev = tailsIdx + 4 * maxLinesB;
  const ancI = prev + 4 * maxLinesB;
  const ancJ = ancI + 4 * maxLinesB;
  const scratchV = ancJ + 4 * maxLinesB;
  const rowA = scratchV + 4 * 1005;
  const rowB = rowA + 4 * 49;
  // Search regions; the trace region is last (forward grows memory).
  const vOff = rowB + 4 * 49;
  const maxD = maxLinesB + 2;
  const tOffOff = vOff + 4 * (2 * maxD + 1);
  const tLoOff = tOffOff + 4 * (maxD + 1);
  const opsOff = tLoOff + 4 * (maxD + 1);
  const tDataOff = opsOff + maxD + 64;
  if (mem.buffer.byteLength < tDataOff) {
    mem.grow(Math.ceil((tDataOff - mem.buffer.byteLength) / 65536));
  }
  const myEpoch = ++pipeEpoch;
  inst.exports.splitIntern(inOld, obLen, inNew, nbLen, aIds, offA, lenA, bIds, offB, lenB, htId, htPtr, htLen, tableSize, out, cntA, cntB, myEpoch);
  let i32 = new Int32Array(mem.buffer);
  if (i32[out / 4 + 5] !== 0) return null;
  const n = i32[out / 4];
  const m = i32[out / 4 + 1];
  const p = i32[out / 4 + 2];
  const s = i32[out / 4 + 3];
  const idCount = i32[out / 4 + 4];
  const N = n - p - s;
  const M = m - p - s;
  if (N === 0 || M === 0) return null;
  const aMid = aIds + 4 * p;
  const bMid = bIds + 4 * p;
  let Dub = inst.exports.dub(aMid, bMid, N, M, idCount, cntA, cntB, posB, candI, candJ, tails, tailsIdx, prev, ancI, ancJ, scratchV, rowA, rowB, myEpoch);
  const maxDm = N + M;
  if (Dub < 0 || Dub > maxDm) Dub = maxDm;
  if (Dub > 16384) return null;
  // The search reads one past each middle as a sentinel; swap the real
  // ids there for the sentinels and restore them afterwards.
  i32 = new Int32Array(mem.buffer);
  const saveA = i32[aMid / 4 + N];
  const saveB = i32[bMid / 4 + M];
  i32[aMid / 4 + N] = -1;
  i32[bMid / 4 + M] = -2;
  i32.fill(-2, vOff / 4, vOff / 4 + 2 * maxDm + 1);
  const D = inst.exports.forward4(aMid, bMid, vOff, tOffOff, tLoOff, tDataOff, N, M, Dub);
  i32[aMid / 4 + N] = saveA;
  i32[bMid / 4 + M] = saveB;
  if (D < 0) return null;
  // v11 segment path: backtrackR writes (kind, count) segments for
  // the middle (one per snake, one per edit) into a region right
  // after the trace, and emitR rebuilds the change runs from that
  // list framed by the trimmed prefix/suffix lengths - the per-line
  // op list is never materialized. The module still carries the old
  // op-based backtrack/emit as a fallback reference.
  const tOffD = new Int32Array(mem.buffer)[tOffOff / 4 + D];
  const segOff = (tDataOff + 4 * tOffD + 7) & ~7;
  const runsOff = segOff + 8 * (2 * D + 4) + 64;
  const numBuf = runsOff + 20 * (maxDm + 2);
  const outBase = numBuf + 64;
  const outBound = obLen + nbLen + 3 * (n + m) + 8192;
  if (mem.buffer.byteLength < outBase + outBound) {
    mem.grow(Math.ceil((outBase + outBound - mem.buffer.byteLength) / 65536));
  }
  const si = inst.exports.backtrackR(segOff, tOffOff, tLoOff, tDataOff, N, M, D);
  const segCount = 2 * D + 2 - si;
  const u8e = new Uint8Array(mem.buffer);
  const oldBare = obLen > 0 && u8e[inOld + obLen - 1] !== 10 ? 1 : 0;
  const newBare = nbLen > 0 && u8e[inNew + nbLen - 1] !== 10 ? 1 : 0;
  const outLen = inst.exports.emitR(segOff + 8 * si, segCount, p, s, n, m, offA, lenA, offB, lenB, oldBare, newBare, runsOff, numBuf, outBase);
  return utf8Decoder.decode(new Uint8Array(mem.buffer, outBase, outLen));
}

export function run(input) {
  if (pipeInst && typeof input.old === 'string' && typeof input.new === 'string' &&
      input.old.isWellFormed() && input.new.isWellFormed()) {
    try {
      const r = runPipe(input);
      if (r !== null) return r;
    } catch (e) {
      // fall through to the JS implementation
    }
  }
  return runV5(input);
}
