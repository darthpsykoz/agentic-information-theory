"""Maximise the normalised fourth-order coefficient K / E1st^2 over the
first-chaos feedback family of k4.py (M cells, piecewise-constant data).
A positive maximum would give a scheme with V > E/2 at small amplitude
(refuting the frozen Statement, modulo the expansion of the attempt file);
a non-positive maximum is evidence that linear feedback is fourth-order optimal.
Usage: python3 search.py [M] [restarts] [seed]
"""
import sys
import numpy as np
from scipy.optimize import minimize
from k4 import K_exact

M = int(sys.argv[1]) if len(sys.argv) > 1 else 5
restarts = int(sys.argv[2]) if len(sys.argv) > 2 else 6
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
iu = np.tril_indices(M, -1)
npar = 2 * M + 2 * len(iu[0])


def unpack(p):
    a = p[:M]
    b = p[M:2 * M]
    k = np.zeros((M, M))
    m = np.zeros((M, M))
    n = len(iu[0])
    k[iu] = p[2 * M:2 * M + n]
    m[iu] = p[2 * M + n:]
    return a, b, k, m


def obj(p):
    K, E, _, _ = K_exact(*unpack(p), Rs=(10, 20))
    return -K / E ** 2


rng = np.random.default_rng(seed)
best = None
for r in range(restarts):
    p0 = rng.normal(size=npar)
    res = minimize(obj, p0, method="L-BFGS-B", options={"maxiter": 300})
    val = -res.fun
    K, E, Jp, Pp = K_exact(*unpack(res.x), Rs=(20, 40))
    print(f"restart {r}: max K/E^2 = {val:.6e}  (re-evaluated at R=20,40: {K / E ** 2:.6e};"
          f" int J/E^2 = {Jp / E ** 2:.4f}, Psi^2/E^2 = {Pp / E ** 2:.4f})", flush=True)
    if best is None or val > best[0]:
        best = (val, res.x)
print(f"M={M}: best K/E1st^2 = {best[0]:.6e}")
