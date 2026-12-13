"""Greedy vertex deletion keeping theta(G[W]) as large as possible (G = non-orthogonality graph).

Prints, for each size |W|, the best theta(G[W]) found and the induced unit-weight slack
|W| - r*theta(K[W]).  Usage: python3 shrink.py q r form [seed]
"""
import sys
import random
from geo import geom, theta, sub_edges

q, r, form = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
random.seed(seed)
V, orth = geom(q, r, form)
W = list(range(len(V)))
while len(W) > r + 2:
    cands = random.sample(W, min(len(W), 12))
    best = None
    for v in cands:
        W2 = [x for x in W if x != v]
        t = theta(len(W2), sub_edges(W2, orth, False))
        if best is None or t > best[0]:
            best = (t, v)
    W.remove(best[1])
    tK = theta(len(W), sub_edges(W, orth, True))
    print(len(W), 'theta(G[W])=%.4f' % best[0], 'r*theta(K[W])=%.3f' % (r * tK), 'W=', W, flush=True)
    if best[0] < r + 1e-6:
        break
