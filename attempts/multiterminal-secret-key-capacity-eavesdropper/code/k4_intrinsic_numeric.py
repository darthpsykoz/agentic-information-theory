"""Heuristic numerical search (not a certificate): min over channels Z -> J (|J| <= 8)
of CN(X_1..X_4 | J) for the binary K4 / perfect-matching-sum example.  Reports the best
value found; linear J give exactly 2."""
import numpy as np, itertools
from scipy.optimize import minimize
from linear_wsk import pin_source, setparts
E = list(itertools.combinations(range(4), 2)); A, N = pin_source(4, E)
us = np.array(list(itertools.product(range(2), repeat=N)))
Zm = np.array([[1,0,0,0,0,1],[0,1,0,0,1,0],[0,0,1,1,0,0]])
zid = ((us @ Zm.T) % 2) @ np.array([4,2,1])
parts = [P for P in setparts(list(range(4))) if len(P) >= 2]
def lab(rows):
    M = np.vstack([A[i] for i in rows]); v = (us @ M.T) % 2
    return v @ (2 ** np.arange(v.shape[1]))
labels = {}
for P in parts:
    for C in P:
        labels[tuple(C)] = lab(C)
def ent(p):
    p = p[p > 1e-15]; return -(p * np.log2(p)).sum()
def condH(lbl, PJ):  # PJ: 64 x k joint of (u, j)
    k = PJ.shape[1]; L = lbl.max() + 1
    M = np.zeros((L, k))
    np.add.at(M, lbl, PJ)
    return ent(M.ravel()) - ent(PJ.sum(0))
def cn(Wch):
    PJ = Wch[zid] / 64.0
    HUJ = ent(PJ.ravel()) - ent(PJ.sum(0))
    best = 1e9
    for P in parts:
        s = sum(condH(labels[tuple(C)], PJ) for C in P) - HUJ
        best = min(best, s / (len(P) - 1))
    return best
rng = np.random.default_rng(0)
def f(th, k):
    L = th.reshape(8, k); Wc = np.exp(L - L.max(1, keepdims=True)); Wc /= Wc.sum(1, keepdims=True)
    return cn(Wc)
best = 9
for k in [2, 3, 4, 8]:
    for r in range(15):
        res = minimize(f, rng.normal(size=8 * k) * 4, args=(k,), method='Powell', options={'maxiter': 4000, 'xtol': 1e-6, 'ftol': 1e-9})
        best = min(best, res.fun)
    print("k", k, "best so far", best, flush=True)
