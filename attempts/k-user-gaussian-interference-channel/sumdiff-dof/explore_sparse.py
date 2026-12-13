"""Exploratory float search over sparse supports A, B subset of {0..N}
(|A|,|B| <= k), U on A, V on B independent, minimizing H(U+V)/H(U-V).
Usage: python3 explore_sparse.py N k samples iid|pair seed"""
import sys, itertools
import numpy as np
from scipy.optimize import minimize

def H(p):
    p = p[p > 1e-300]
    return -(p * np.log2(p)).sum()

def dense(supp, w, N):
    x = np.zeros(N + 1); x[list(supp)] = w; return x

def softmax(z):
    z = z - z.max(); w = np.exp(z); return w / w.sum()

def ratio(u, v):
    return H(np.convolve(u, v)) / H(np.convolve(u, v[::-1]))

def opt(A, B, N, iid, rng, restarts=3):
    best = (9, None)
    for _ in range(restarts):
        nA, nB = len(A), len(B)
        z0 = rng.normal(scale=3, size=nA + (0 if iid else nB))
        def f(z):
            u = dense(A, softmax(z[:nA]), N)
            v = u if iid else dense(B, softmax(z[nA:]), N)
            return ratio(u, v)
        r = minimize(f, z0, method="Nelder-Mead", options={"maxiter": 4000})
        if r.fun < best[0]:
            best = (r.fun, r.x)
    return best

if __name__ == "__main__":
    N, k, S = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    iid = sys.argv[4] == "iid"; rng = np.random.default_rng(int(sys.argv[5]))
    results = []
    for s in range(S):
        kA = rng.integers(2, k + 1)
        A = tuple(sorted({0} | set(rng.choice(np.arange(1, N + 1), kA - 1, replace=False).tolist())))
        if iid:
            B = A
        else:
            kB = rng.integers(2, k + 1)
            B = tuple(sorted({0} | set(rng.choice(np.arange(1, N + 1), kB - 1, replace=False).tolist())))
        val, z = opt(A, B, N, iid, rng)
        results.append((val, A, B, z))
    results.sort(key=lambda t: t[0])
    for val, A, B, z in results[:6]:
        nA = len(A)
        u = softmax(z[:nA]); v = u if iid else softmax(z[nA:])
        print(round(val, 7), A, np.round(u, 6), B, np.round(v, 6))
