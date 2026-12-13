"""Scan: best numerical K (random-restart SLSQP, ep1_numerics.solve) vs. the
amplitude-damping value AD(p, D), for several p, D and auxiliary dims (m, r).
Usage: python3 small_D_scan.py   (all parameters fixed below; seed 7, 25 restarts)"""
import numpy as np
from ep1_numerics import solve


def h(x):
    return 0.0 if x <= 0 or x >= 1 else float(-x * np.log2(x) - (1 - x) * np.log2(1 - x))


def ad(p, D):
    """Output entropy of amplitude damping toward |0> meeting 1 - F_e = D (p >= 1/2)."""
    s = (np.sqrt(1 - D) - p) / (1 - p)
    return h((1 - p) * s * s)


if __name__ == '__main__':
    rng = np.random.default_rng(7)
    for p in [0.5, 0.7, 0.9]:
        for (m, r) in [(2, 2), (2, 3), (3, 3)]:
            for D in [0.005, 0.01, 0.02, 0.05, 0.1]:
                if D >= 1 - p * p:
                    continue
                b = solve(p, D, m, r, 25, rng)
                print(p, m, r, D, 'num', round(b[0], 7), 'AD', round(ad(p, D), 7),
                      'num-AD', f"{b[0] - ad(p, D):.2e}", flush=True)
