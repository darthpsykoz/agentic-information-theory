#!/usr/bin/env python3
"""Scan random ternary-input DMBCs (kappa(1)=kappa(2)) with the envelope
(dual) evaluators of corner_dual.py: UV corner vs Marton corner.

Same channel generator as `corner_scan.py n seed weak`.
Usage: python3 corner_dual_scan.py n seed N
"""
import os
import sys
import numpy as np
from scipy.optimize import minimize_scalar

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from corner_scan import random_channel  # noqa: E402
from corner_dual import Env, MI_grid, point_quantities  # noqa: E402


def corner_values(W1K, W2, N, lams=np.linspace(0, 1, 51), ss=np.linspace(0, 1, 101)):
    E = Env(N, W1K, W2)
    r = minimize_scalar(lambda q: -MI_grid(np.array([[q, 1 - q, 0]]),
                                           np.vstack([W1K, W1K[1]]))[0],
                        bounds=(0, 1), method="bounded",
                        options={"xatol": 1e-13})
    q, C1 = r.x, -r.fun
    cav = [E._interp(-(E.G - lam * E.f12), "low") for lam in lams]
    vex12 = E._interp(E.f12, "low")
    uv_best, m_best, ik_at = -1.0, -1.0, None
    for s in ss:
        p = np.array([q, (1 - q) * s, (1 - q) * (1 - s)])
        iy1, iy2, _ = point_quantities(p, W1K, W2)
        f12 = iy2 - iy1
        iky2 = MI_grid(np.array([[q, 1 - q]]),
                       np.vstack([W2[0], s * W2[1] + (1 - s) * W2[2]]))[0]
        g = iy2 - iky2
        uv = min(g, f12 - E.at(vex12, p))
        m = min(lam * f12 - E.at(c, p) for lam, c in zip(lams, cav))
        if uv > uv_best:
            uv_best, ik_at = uv, iky2
        m_best = max(m_best, m)
    return C1, ik_at, uv_best, m_best


def main():
    n, seed, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng0 = np.random.default_rng(seed)
    print(f"seed={seed} N={N}")
    print("idx  C1      I(K;Y2)  UVc       Marton    UVc-Marton")
    for k in range(n):
        W1K = random_channel(rng0, 2, 2)
        W2 = random_channel(rng0, 3, 3)
        e = rng0.uniform(0.0, 0.1, size=2)
        W1K = np.array([[1 - e[0], e[0]], [e[1], 1 - e[1]]])
        t = rng0.uniform(0.2, 0.8)
        W2[0] = t * W2[1] + (1 - t) * W2[2]
        C1, ik, uv, m = corner_values(W1K, W2, N)
        print(f"{k:3d}  {C1:.4f}  {ik:.4f}   {uv:.6f}  {m:.6f}  {uv - m:+.6f}",
              flush=True)


if __name__ == "__main__":
    main()
