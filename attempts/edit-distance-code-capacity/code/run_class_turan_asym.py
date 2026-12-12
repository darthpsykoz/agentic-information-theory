"""Asymptotic exponent of the run-class Turan bound (see run_class_turan.py).

rate(delta) = max_rho [ 2 h(rho) - E(rho) ],
E(rho) = max over (u, a, b, g, j) with u + 2a + j = rho of
         m h(u/m) + 2 [ (m-u) h(a/(m-u)) + u h(b/u) + g h((a+b)/g) + (delta-g) h(j/(delta-g)) ],
m = 1 - delta, all quantities per symbol, h = binary entropy in bits.
The inner problem is a concave maximisation under one linear constraint.

Usage: python3 run_class_turan_asym.py delta [delta ...]
"""
import math
import sys

import numpy as np
from scipy.optimize import minimize, minimize_scalar


def h(p):
    if p <= 0 or p >= 1:
        return 0.0
    return -p * math.log2(p) - (1 - p) * math.log2(1 - p)


def ph(x, y):
    """perspective y*h(x/y), 0 if y <= 0."""
    if y <= 1e-15:
        return 0.0
    return y * h(min(max(x / y, 0.0), 1.0))


def inner(delta, rho, starts=12, seed=0):
    m = 1 - delta
    rng = np.random.default_rng(seed)

    def obj(v):
        u, a, b, g = v
        j = rho - u - 2 * a
        val = ph(u, m) + 2 * (ph(a, m - u) + ph(b, u) + ph(a + b, g) + ph(j, delta - g))
        return -val

    cons = [
        {"type": "ineq", "fun": lambda v: v[0] - 1e-9},            # u > 0
        {"type": "ineq", "fun": lambda v: m - v[0] - v[1]},         # a <= m-u
        {"type": "ineq", "fun": lambda v: v[1]},                    # a >= 0
        {"type": "ineq", "fun": lambda v: v[2]},                    # b >= 0
        {"type": "ineq", "fun": lambda v: v[0] - v[2]},             # b <= u
        {"type": "ineq", "fun": lambda v: v[3] - v[1] - v[2]},      # a+b <= g
        {"type": "ineq", "fun": lambda v: delta - v[3]},            # g <= delta
        {"type": "ineq", "fun": lambda v: rho - v[0] - 2 * v[1]},   # j >= 0
        {"type": "ineq", "fun": lambda v: (delta - v[3]) - (rho - v[0] - 2 * v[1])},  # j <= tau
    ]
    best = -1e9
    for _ in range(starts):
        g = rng.uniform(0.2, 1.0) * delta
        a = rng.uniform(0, 0.5) * g
        b = rng.uniform(0, 1) * (g - a)
        u = max(1e-4, min(m - a, rho - 2 * a - rng.uniform(0, 1) * (delta - g)))
        b = min(b, u)
        res = minimize(obj, [u, a, b, g], constraints=cons, method="SLSQP",
                       options={"ftol": 1e-13, "maxiter": 500})
        v = res.x
        feas = all(c["fun"](v) >= -1e-8 for c in cons)
        if feas:
            best = max(best, -res.fun)
    return best


def rate(delta):
    f = lambda rho: -(2 * h(rho) - inner(delta, rho))
    grid = np.linspace(0.2, 0.6, 41)
    vals = [f(r) for r in grid]
    i = int(np.argmin(vals))
    lo, hi = grid[max(i - 1, 0)], grid[min(i + 1, len(grid) - 1)]
    res = minimize_scalar(f, bounds=(lo, hi), method="bounded", options={"xatol": 1e-7})
    return -res.fun, res.x


def uniform(delta):
    return 1 + delta - 2 * h(delta)


if __name__ == "__main__":
    for d in map(float, sys.argv[1:]):
        r, rho = rate(d)
        print(f"delta={d}: run-class rate={r:.5f} at rho={rho:.4f}; all-words 1+delta-2h(delta)={uniform(d):.5f}", flush=True)
