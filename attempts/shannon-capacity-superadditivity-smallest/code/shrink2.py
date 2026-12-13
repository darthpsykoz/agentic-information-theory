"""Randomised greedy deletion maximising the unit-weight slack |W| - r*theta(K[W]).

Usage: python3 shrink2.py q r form runs seed
Prints the best slack found at each size over all runs (positive slack = complementary
superadditive pair (G[W], K[W]) on 2|W| vertices).
"""
import sys
import random
from geo import geom, theta_fast, sub_edges

q, r, form = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
runs, seed = int(sys.argv[4]), int(sys.argv[5])
random.seed(seed)
V, orth = geom(q, r, form)
N = len(V)
best = {}
cache = {}


def sl(W):
    key = tuple(sorted(W))
    if key not in cache:
        cache[key] = len(W) - r * theta_fast(len(W), sub_edges(key, orth, True))
    return cache[key]


for run in range(runs):
    W = list(range(N))
    while len(W) > r + 1:
        cands = random.sample(W, min(len(W), 16))
        vals = sorted(((sl([x for x in W if x != v]) + 1e-7 * random.random(), v) for v in cands), reverse=True)
        k = 0 if random.random() < 0.8 or len(vals) < 2 else 1
        W.remove(vals[k][1])
        s = sl(W)
        if len(W) not in best or s > best[len(W)][0]:
            best[len(W)] = (s, sorted(W))
        if s < -3:
            break
for k in sorted(best):
    print(k, 'slack %.4f' % best[k][0], best[k][1] if best[k][0] > 0 else '')
