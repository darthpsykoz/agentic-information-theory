"""Exhaustive test of pairwise merging for ALL subsets of [k1]x[k2]x[k3] (uniform).
For each set A, retention r and shift c, compute
   g_pair = E Phi(c + T^{x3} 1_A) - E Phi(c + (R_pair x T) 1_A),   Phi(u)=u ln u,
for the three pairs. Reports max_A g_pair for each pair (PMS for that pair fails iff > 0)
and max_A min_pair g_pair (the 'exists a good merge' hypothesis EM fails iff > 0).
Double precision; values below ~1e-14 are rounding.
Usage: python3 merge_exhaustive.py k1 k2 k3
"""
import numpy as np, sys, itertools

def Phi(u):
    out = np.zeros_like(u); m = u > 0; out[m] = u[m]*np.log(u[m]); return out

def noise(F, axes, r):
    return r*F + (1-r)*F.mean(axis=axes, keepdims=True)

k1, k2, k3 = (int(v) for v in sys.argv[1:4])
cells = k1*k2*k3
N = 2**cells
B = 1 << 14
rs = [0.05, 0.2, 0.43, 0.6, 0.8, 0.95]
cs = [0.0, 0.05, 0.5]
res = {}
for r in rs:
    for c in cs:
        mx = np.full(3, -np.inf); mxmin = -np.inf; arg = None
        for start in range(1, N-1, B):
            idx = np.arange(start, min(start+B, N-1))
            A = ((idx[:, None] >> np.arange(cells)) & 1).astype(float).reshape(-1, k1, k2, k3)
            full = noise(noise(noise(A, 1, r), 2, r), 3, r)
            L = Phi(c+full).mean(axis=(1, 2, 3))
            g = []
            for pair, other in [((1, 2), 3), ((1, 3), 2), ((2, 3), 1)]:
                g.append(L-Phi(c+noise(noise(A, pair, r), other, r)).mean(axis=(1, 2, 3)))
            g = np.array(g)
            mx = np.maximum(mx, g.max(axis=1))
            mn = g.min(axis=0)
            j = mn.argmax()
            if mn[j] > mxmin: mxmin = mn[j]; arg = int(idx[j])
        print(f"r={r} c={c} max g per pair={mx} max min-pair={mxmin:.3e} at set #{arg}", flush=True)
