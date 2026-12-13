"""Blob formulation.  A blob is a pairwise-orthogonal family of distinct points.  Given blobs
S_1..S_k, let X be the graph on the blobs with S_i ~ S_j iff S_i u S_j is again a pairwise-
orthogonal family of distinct points.  The words (g, i), g in S_i, are independent in
G[img] x X, so sum |S_i| > r * theta(X) gives a strictly supermultiplicative pair on
|img| + k vertices.  Here: saturate a partner solution, then local search over blob families.

Usage: python3 blobs.py q r form T restarts iters seed   (T = target total |img| + k)
"""
import sys
import random
import itertools
import networkx as nx
from geo import geom, theta_fast


def blob_graph(blobs, orth):
    k = len(blobs)
    E = []
    for i, j in itertools.combinations(range(k), 2):
        if not (set(blobs[i]) & set(blobs[j])) and all(orth[a][b] for a in blobs[i] for b in blobs[j]):
            E.append((i, j))
    return E


def slack(blobs, orth, r):
    E = blob_graph(blobs, orth)
    return sum(len(b) for b in blobs) - r * theta_fast(len(blobs), E)


def total(blobs):
    return len(blobs) + len(set().union(*map(set, blobs)))


if __name__ == '__main__':
    q, r, form = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    T, restarts, iters, seed = map(int, sys.argv[4:8])
    random.seed(seed)
    V, orth = geom(q, r, form)
    N = len(V)
    Kg = nx.Graph([(a, b) for a in range(N) for b in range(a + 1, N) if orth[a][b]])
    cl = [tuple(sorted(c)) for C in nx.find_cliques(Kg) for s in range(1, len(C) + 1)
          for c in itertools.combinations(C, s)]
    cl = sorted(set(cl))

    def rand_state():
        while True:
            k = random.randint(4, T // 2)
            blobs = [random.choice(cl) for _ in range(k)]
            if total(blobs) <= T:
                return blobs

    best = None
    for rs in range(restarts):
        st = rand_state()
        cur = slack(st, orth, r)
        for it in range(iters):
            s = list(st)
            mv = random.random()
            if mv < 0.5:
                s[random.randrange(len(s))] = random.choice(cl)
            elif mv < 0.75 and len(s) > 3:
                s.pop(random.randrange(len(s)))
            else:
                s.append(random.choice(cl))
            if total(s) > T:
                continue
            v = slack(s, orth, r)
            if v >= cur - 1e-9 or random.random() < 0.02:
                st, cur = s, v
        if best is None or cur > best[0]:
            best = (cur, st)
        print('restart', rs, 'slack %.4f total %d k=%d' % (cur, total(st), len(st)), st, flush=True)
    print('BEST', best)
