"""Classical check: global eta_KL(BSC_d^{(x)n}) for n = 2, 3, 4.

Usage: python3 bsc_powers_numerics.py   (seed 3, 150 Nelder-Mead restarts)

Uses eta_KL(W) = sup_P s_2(W, P)^2 (classical; global KL and chi^2
contraction coefficients coincide), maximizing over input laws P on
{0,1}^n.  Optimization gives lower bounds on the supremum only.
Compares with the odds value S/(1+S), S = n g/(1-g), g = (1-2d)^2, and
the percolation upper bound 1-(1-g)^n (Polyanskiy-Wu 2017, Cor. 6).
"""
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(3)


def bsc(d):
    return np.array([[1 - d, d], [d, 1 - d]])


def s2sq(P, W):
    Q = P @ W
    M = np.sqrt(P)[:, None] * W / np.sqrt(Q)[None, :]
    return np.linalg.svd(M, compute_uv=False)[1] ** 2


def eta(W, R=150):
    n = W.shape[0]
    best = 0.0
    for _ in range(R):
        def f(z):
            z = np.clip(z, -30, 30)
            P = np.exp(z - z.max())
            P /= P.sum()
            return -s2sq(np.clip(P, 1e-300, None), W)
        r = minimize(f, rng.normal(size=n) * 2, method="Nelder-Mead",
                     options={"maxiter": 20000, "xatol": 1e-11, "fatol": 1e-14})
        best = max(best, -r.fun)
    return best


for d in [0.1, 0.2, 0.3]:
    g = (1 - 2 * d) ** 2
    for n in [2, 3, 4]:
        W = bsc(d)
        for _ in range(n - 1):
            W = np.kron(W, bsc(d))
        S = n * g / (1 - g)
        print(f"d={d} n={n}: numeric {eta(W):.6f}  odds {S/(1+S):.6f}  "
              f"percolation {1-(1-g)**n:.6f}", flush=True)
