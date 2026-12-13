"""Search for independent (not identically distributed) U, V on {0..m} violating
    H(U-V) + (H(U)+H(V))/2 <= 2 H(U+V)                       (*)
which holds for i.i.d. pairs (Madiman's doubling-difference bound, the constant 2
in Abbe-Li-Madiman (22)).  If (*) held for all independent pairs, then
H(U+V)/H(U-V) >= 3/4 for all independent pairs and DoF(H_{-1}) <= 5/4.
Prints the most negative normalized margin found (negative = violation).
Usage: python3 test_doubling2.py seed"""
import sys
import numpy as np
from scipy.optimize import minimize

def H(p):
    p = p[p > 1e-300]; return -(p * np.log2(p)).sum()

def sm(z):
    z = z - z.max(); w = np.exp(z); return w / w.sum()

rng = np.random.default_rng(int(sys.argv[1]))
best = (1e9, None, None)
for m in [2, 3, 5, 8]:
    for t in range(40):
        z0 = rng.normal(scale=3, size=2 * (m + 1))
        def f(z):
            u = sm(z[: m + 1]); v = sm(z[m + 1 :])
            a, b = H(u), H(v)
            s = H(np.convolve(u, v)); d = H(np.convolve(u, v[::-1]))
            return (2 * s - d - (a + b) / 2) / max(d, 1e-9)
        r = minimize(f, z0, method="Nelder-Mead", options={"maxiter": 6000})
        if r.fun < best[0]:
            best = (r.fun, r.x, m)
val, z, m = best
np.set_printoptions(precision=5, suppress=True)
u = sm(z[: m + 1]); v = sm(z[m + 1 :])
print("min normalized margin", val, "m", m)
print("u", u); print("v", v)
s = H(np.convolve(u, v)); d = H(np.convolve(u, v[::-1]))
print("H(U)", H(u), "H(V)", H(v), "H(U+V)", s, "H(U-V)", d, "ratio", s / d)

# ---- second pass: random sparse supports A, B in {0..N}, |A|,|B| <= 6 ----------
N = 24
best2 = (1e9, None)
for t in range(300):
    A = sorted({0} | set(rng.choice(np.arange(1, N + 1), rng.integers(1, 6), replace=False).tolist()))
    B = sorted({0} | set(rng.choice(np.arange(1, N + 1), rng.integers(1, 6), replace=False).tolist()))
    def g(z):
        u = np.zeros(N + 1); v = np.zeros(N + 1)
        u[A] = sm(z[: len(A)]); v[B] = sm(z[len(A) :])
        a, b = H(u), H(v)
        s = H(np.convolve(u, v)); d = H(np.convolve(u, v[::-1]))
        return (2 * s - d - (a + b) / 2) / max(d, 1e-9)
    r = minimize(g, rng.normal(scale=2, size=len(A) + len(B)), method="Nelder-Mead",
                 options={"maxiter": 3000})
    if r.fun < best2[0]:
        best2 = (r.fun, (A, B, r.x))
print("sparse supports: min normalized margin", best2[0], "supports", best2[1][0], best2[1][1])
