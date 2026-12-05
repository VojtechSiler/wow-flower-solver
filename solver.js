// Connect / Flow puzzle solver.
// Paths grow from both endpoints of each colour; depth-first search picks the most
// constrained path end, and every step is pruned with connectivity checks.

function solvePuzzle(W, H, endpoints, opts) {
  opts = opts || {};
  const fill = !!opts.fill;          // every cell must be used
  const noTouch = !!opts.noTouch;    // a path may not touch itself sideways
  const limit = opts.limit || 30000000;
  const onProgress = opts.onProgress || null;

  const K = endpoints.length, NN = W * H;
  const nb = [];
  for (let i = 0; i < NN; i++) {
    const r = (i / W) | 0, c = i % W, l = [];
    if (r > 0) l.push(i - W);
    if (r < H - 1) l.push(i + W);
    if (c > 0) l.push(i - 1);
    if (c < W - 1) l.push(i + 1);
    nb.push(l);
  }

  const grid = new Int8Array(NN).fill(-1);
  const isHead = new Int8Array(NN);           // colour+1 of an unfinished path end
  const heads = endpoints.map(p => [p[0], p[1]]);
  const paths = endpoints.map(p => [[p[0]], [p[1]]]);
  const done = new Uint8Array(K);
  for (let k = 0; k < K; k++) {
    grid[heads[k][0]] = k; grid[heads[k][1]] = k;
    isHead[heads[k][0]] = k + 1; isHead[heads[k][1]] = k + 1;
  }

  const region = new Int32Array(NN);
  const queue = new Int32Array(NN);
  let served = new Uint8Array(NN);
  let nodes = 0;

  function adjacent(a, b) {
    const l = nb[a];
    for (let i = 0; i < l.length; i++) if (l[i] === b) return true;
    return false;
  }

  function sharedRegion(a, b) {
    const la = nb[a], lb = nb[b];
    for (let i = 0; i < la.length; i++) {
      const ra = region[la[i]];
      if (ra < 0) continue;
      for (let j = 0; j < lb.length; j++) if (region[lb[j]] === ra) return ra;
    }
    return -1;
  }

  function check() {
    region.fill(-1);
    let R = 0;
    for (let i = 0; i < NN; i++) {
      if (grid[i] !== -1 || region[i] >= 0) continue;
      let qh = 0, qt = 0;
      queue[qt++] = i; region[i] = R;
      while (qh < qt) {
        const x = queue[qh++], l = nb[x];
        for (let j = 0; j < l.length; j++) {
          const y = l[j];
          if (grid[y] === -1 && region[y] < 0) { region[y] = R; queue[qt++] = y; }
        }
      }
      R++;
    }
    if (fill) served.fill(0, 0, R);
    // every unfinished colour must still be able to reach its other end
    for (let k = 0; k < K; k++) {
      if (done[k]) continue;
      const a = heads[k][0], b = heads[k][1];
      if (adjacent(a, b)) continue;
      if (!fill) {
        if (sharedRegion(a, b) < 0) return false;
      } else {
        // mark every region touched by both ends
        let any = false;
        const la = nb[a], lb = nb[b];
        for (let i = 0; i < la.length; i++) {
          const ra = region[la[i]];
          if (ra < 0) continue;
          for (let j = 0; j < lb.length; j++) {
            if (region[lb[j]] === ra) { served[ra] = 1; any = true; break; }
          }
        }
        if (!any) return false;
      }
    }
    if (fill) {
      // regions that only a finished-adjacent pair touches: allow colours whose ends are adjacent too
      for (let k = 0; k < K; k++) {
        if (done[k]) continue;
        const a = heads[k][0], b = heads[k][1];
        if (!adjacent(a, b)) continue;
        const la = nb[a], lb = nb[b];
        for (let i = 0; i < la.length; i++) {
          const ra = region[la[i]];
          if (ra < 0) continue;
          for (let j = 0; j < lb.length; j++) if (region[lb[j]] === ra) served[ra] = 1;
        }
      }
      for (let r = 0; r < R; r++) if (!served[r]) return false;
      // no dead-end empty cells
      for (let i = 0; i < NN; i++) {
        if (grid[i] !== -1) continue;
        const l = nb[i];
        let cnt = 0;
        for (let j = 0; j < l.length; j++) {
          const y = l[j];
          if (grid[y] === -1 || isHead[y]) cnt++;
        }
        if (cnt < 2) return false;
      }
    }
    return true;
  }

  function freeCount(n) {
    const l = nb[n];
    let c = 0;
    for (let j = 0; j < l.length; j++) if (grid[l[j]] === -1) c++;
    return c;
  }

  function movesFor(k, e) {
    const h = heads[k][e], o = heads[k][1 - e];
    const l = nb[h], res = [];
    if (adjacent(h, o)) {
      res.push(o);
      if (noTouch) return res;
    }
    for (let i = 0; i < l.length; i++) {
      const n = l[i];
      if (grid[n] !== -1) continue;
      if (noTouch) {
        const ln = nb[n];
        let bad = false;
        for (let j = 0; j < ln.length; j++) {
          const m = ln[j];
          if (m !== h && m !== o && grid[m] === k) { bad = true; break; }
        }
        if (bad) continue;
      }
      res.push(n);
    }
    return res;
  }

  function orderMoves(moves, o) {
    if (moves.length < 2) return moves;
    const oR = (o / W) | 0, oC = o % W;
    const score = n => {
      if (n === o) return -1000;
      if (fill) return freeCount(n);           // hug walls / filled areas
      return Math.abs(((n / W) | 0) - oR) + Math.abs((n % W) - oC);
    };
    return moves.map(n => [score(n), n]).sort((a, b) => a[0] - b[0]).map(x => x[1]);
  }

  function search() {
    nodes++;
    if (nodes > limit) throw new Error('LIMIT');
    if (onProgress && (nodes & 0x3ffff) === 0) onProgress(nodes);

    let bestK = -1, bestE = 0, bestMoves = null;
    for (let k = 0; k < K; k++) {
      if (done[k]) continue;
      for (let e = 0; e < 2; e++) {
        const mv = movesFor(k, e);
        if (mv.length === 0) return false;
        if (bestMoves === null || mv.length < bestMoves.length) {
          bestK = k; bestE = e; bestMoves = mv;
        }
      }
    }
    if (bestK < 0) {
      if (fill) for (let i = 0; i < NN; i++) if (grid[i] === -1) return false;
      return true;
    }

    const k = bestK, e = bestE;
    const h = heads[k][e], o = heads[k][1 - e];
    const moves = orderMoves(bestMoves, o);
    for (let i = 0; i < moves.length; i++) {
      const n = moves[i];
      if (n === o) {
        done[k] = 1; isHead[h] = 0; isHead[o] = 0;
        if (check() && search()) return true;
        done[k] = 0; isHead[h] = k + 1; isHead[o] = k + 1;
      } else {
        grid[n] = k; isHead[h] = 0; isHead[n] = k + 1;
        heads[k][e] = n; paths[k][e].push(n);
        if (check() && search()) return true;
        paths[k][e].pop(); heads[k][e] = h;
        isHead[n] = 0; isHead[h] = k + 1; grid[n] = -1;
      }
    }
    return false;
  }

  let solved;
  try {
    solved = check() && search();
  } catch (err) {
    if (err.message === 'LIMIT') return { status: 'limit', nodes };
    throw err;
  }
  if (!solved) return { status: 'none', nodes };
  const result = paths.map(p => p[0].concat(p[1].slice().reverse()));
  return { status: 'ok', nodes, paths: result };
}

// Try the strict (and fastest) variant first, then relax.
function solveWithFallback(W, H, endpoints, wantFill, onProgress) {
  const attempts = wantFill
    ? [
        { fill: true, noTouch: true, limit: 30000000, label: 'fill board' },
        { fill: true, noTouch: false, limit: 6000000, label: 'fill board (relaxed)' },
        { fill: false, noTouch: true, limit: 10000000, label: 'without filling the board' },
      ]
    : [{ fill: false, noTouch: true, limit: 10000000, label: 'without filling the board' }];
  let hitLimit = false;
  let total = 0;
  for (const a of attempts) {
    const r = solvePuzzle(W, H, endpoints, {
      fill: a.fill, noTouch: a.noTouch, limit: a.limit,
      onProgress: onProgress ? n => onProgress(total + n, a.label) : null,
    });
    total += r.nodes;
    if (r.status === 'ok') return { status: 'ok', paths: r.paths, nodes: total, mode: a.label, fill: a.fill };
    if (r.status === 'limit') hitLimit = true;
  }
  return { status: hitLimit ? 'limit' : 'none', nodes: total };
}

if (typeof module !== 'undefined') module.exports = { solvePuzzle, solveWithFallback };
