"""m=4 over GF(2): (i) random general FLS - does the unique non-partition subspace T*
ever strictly beat all partitions (C_aff < partition bound)?  (ii) exhaustive over all
wiretapper row spaces for the K4 PIN model (unit edges)."""
import numpy as np, itertools
from gfla import rank, all_subspaces
from linear_wsk import analyze, pin_source
rng = np.random.default_rng(3)
gaps = 0; tr = 0; ex = None
for t in range(400):
    N = int(rng.integers(3, 7))
    A = [rng.integers(0, 2, size=(int(rng.integers(1, N)), N)) for i in range(4)]
    if rank(np.vstack(A), 2) < N: continue
    W = rng.integers(0, 2, size=(int(rng.integers(1, N)), N))
    d, ba, bp = analyze(A, W, 2); tr += 1
    if ba[0] != bp[0]:
        gaps += 1
        if ex is None: ex = (A, W, d, ba, bp)
print("general binary m=4 FLS: trials", tr, "gaps", gaps)
if ex: print("example:", [a.tolist() for a in ex[0]], ex[1].tolist(), "d", ex[2], "all", ex[3][0], ex[3][1].tolist(), "part", ex[4])
A, N = pin_source(4, list(itertools.combinations(range(4), 2)))
subs = all_subspaces(N, 2)
g = 0
for Wr in subs:
    d, ba, bp = analyze(A, Wr, 2)
    if ba[0] != bp[0]: g += 1
print("K4 binary PIN, all", len(subs), "wiretapper row spaces: gaps", g)
