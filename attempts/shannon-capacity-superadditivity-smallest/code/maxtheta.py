"""Swap local search maximising theta(G[W]) over |W| = size (G = non-orthogonality graph).

A pair of total order < 2|W|... built from W needs theta(G[W]) > r (necessary condition,
since sum(m)/theta(K[W], m) <= theta(G[W]) for all weights m).
Usage: python3 maxtheta.py q r form size restarts iters seed
"""
import sys
import random
from geo import geom, theta_fast, sub_edges

q, r, form = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
size, restarts, iters, seed = map(int, sys.argv[4:8])
random.seed(seed)
V, orth = geom(q, r, form)
N = len(V)
cache = {}


def f(W):
    key = tuple(sorted(W))
    if key not in cache:
        cache[key] = theta_fast(len(W), sub_edges(sorted(W), orth, False))
    return cache[key]


best = (0, None)
for rs in range(restarts):
    W = set(random.sample(range(N), size))
    cur = f(W)
    for it in range(iters):
        a = random.choice(sorted(W))
        b = random.choice([v for v in range(N) if v not in W])
        W2 = (W - {a}) | {b}
        v = f(W2)
        if v >= cur - 1e-9:
            W, cur = W2, v
    if cur > best[0]:
        best = (cur, sorted(W))
print(q, r, form, 'size', size, 'best theta(G[W]) = %.5f' % best[0], 'W =', best[1], 'evals', len(cache))
