"""Referee adversarial search: minimize (9H(X)+9H(Y)+4H(X+Y))/(12H(X-Y)) over joint pmfs on
{0..n-1}^2 (in Z, or reduced mod m), softmax-parametrized, Nelder-Mead/L-BFGS multistart.
Evidence only (local search). Usage: python3 referee_search.py n mod(0=Z) starts seed"""
import sys, numpy as np
from scipy.optimize import minimize
n, mod, starts, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rng = np.random.default_rng(seed)
X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
def lab(v):
    v = v % mod if mod else v
    u, inv = np.unique(v.ravel(), return_inverse=True); return inv, len(u)
idx = {k: lab(v) for k, v in {"x": X, "y": Y, "s": X + Y, "d": X - Y}.items()}
def H(p, k):
    inv, m = idx[k]; q = np.bincount(inv, weights=p, minlength=m); q = q[q > 1e-300]
    return -(q * np.log2(q)).sum()
def f(z):
    p = np.exp(z - z.max()); p /= p.sum()
    d = H(p, "d")
    if d < 1e-6: return 10.0
    return (9 * H(p, "x") + 9 * H(p, "y") + 4 * H(p, "s")) / (12 * d)
best = (9, None)
for s in range(starts):
    z0 = rng.normal(size=n * n) * rng.uniform(0.5, 6)
    r = minimize(f, z0, method="L-BFGS-B", options={"maxiter": 400})
    r = minimize(f, r.x, method="Nelder-Mead", options={"maxiter": 3000, "xatol": 1e-9, "fatol": 1e-12})
    if r.fun < best[0]: best = (r.fun, r.x)
print("n=%d mod=%s best ratio (must be >= 1): %.6f" % (n, mod or "Z", best[0]))
