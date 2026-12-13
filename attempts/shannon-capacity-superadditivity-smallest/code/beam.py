"""Beam search downward in total order |img| + k over blob families (see blobs.py).

Start: all non-isotropic points as singleton blobs (or a given start set).  Moves lowering the
total: merge two X-adjacent blobs (-1), delete a blob (-1 or -2).  After every move a greedy
'reuse' pass adds already-used points to blobs (total unchanged, sum |S_i| + 1) when that
raises the slack sum|S_i| - r*theta(X).  Keeps the `width` states of largest slack per level.

Usage: python3 beam.py q r form width samples seed [start]   start in {all, s15}
"""
import sys
import random
import itertools
from geo import geom, theta_fast
from blobs import blob_graph, total

q, r, form = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
width, samples, seed = map(int, sys.argv[4:7])
start = sys.argv[7] if len(sys.argv) > 7 else 'all'
random.seed(seed)
V, orth = geom(q, r, form)
N = len(V)
cache = {}


def key(blobs):
    return tuple(sorted(tuple(sorted(b)) for b in blobs))


def slack(blobs):
    k = key(blobs)
    if k not in cache:
        cache[k] = sum(len(b) for b in blobs) - r * theta_fast(len(blobs), blob_graph(list(k), orth))
    return cache[k]


def reuse(blobs):
    blobs = [tuple(b) for b in blobs]
    cur = slack(blobs)
    used = sorted(set().union(*map(set, blobs)))
    improved = True
    while improved:
        improved = False
        cand = [(i, p) for i in range(len(blobs)) for p in used
                if p not in blobs[i] and all(orth[p][x] for x in blobs[i])]
        random.shuffle(cand)
        for i, p in cand[:40]:
            nb = list(blobs)
            nb[i] = tuple(sorted(blobs[i] + (p,)))
            v = slack(nb)
            if v > cur + 1e-7:
                blobs, cur, improved = nb, v, True
                break
    return blobs


if start == 's15':
    from t15 import S15
    init = [(p,) for p in S15]
else:
    init = [(p,) for p in range(N)]
pool = {total(init): {key(init): init}}
while pool:
    T = max(pool)
    lv = pool.pop(T)
    if T <= 2 * r:
        break
    ranked = sorted(lv.values(), key=slack, reverse=True)[:width]
    print('total', T, 'best slack %.4f' % slack(ranked[0]), 'k=%d' % len(ranked[0]),
          key(ranked[0]) if slack(ranked[0]) > 0 else '', flush=True)
    for blobs in ranked:
        E = blob_graph(blobs, orth)
        moves = [('m', i, j) for i, j in E] + [('d', i) for i in range(len(blobs))]
        for mv in random.sample(moves, min(samples, len(moves))):
            if mv[0] == 'm':
                nb = [b for t, b in enumerate(blobs) if t not in mv[1:]] + [tuple(sorted(blobs[mv[1]] + blobs[mv[2]]))]
            else:
                nb = [b for t, b in enumerate(blobs) if t != mv[1]]
            if total(nb) >= T:
                continue
            nb = reuse(nb)
            if slack(nb) < -2.5:
                continue
            pool.setdefault(total(nb), {})[key(nb)] = nb
