"""Bounds in the gap (Rright, Rcr) for pure-state binary cq channels (floating point, informative).

U(R)   = min over v in [max(q, tau(h^{-1}(R))), 1/2) of max(kappa b v, b v + 1 - h(v) - R),
         kappa = 1/2  (Claim 2 of 2026-12-12-codex-new-r1-h.md)
JPL(R) = b * tau(h^{-1}(R))   (one pair at the first linear-programming distance)
Esp(R) = sup_{s>=0} [E0(s) - s R], E0(s) = -log(p^{1+s} + (1-p)^{1+s}), p = (1+c)/2
Lower bound a - R (expurgated / random coding at s = 1).

Run:  python3 gap_bounds_pure.py   (numpy + scipy; a few seconds)
"""
import numpy as np
from scipy.optimize import brentq


def h(p):
    return 0.0 if p <= 0 or p >= 1 else float(-(p * np.log2(p) + (1 - p) * np.log2(1 - p)))


def hinv(R):
    return brentq(lambda x: h(x) - R, 1e-15, 0.5)


def tau(v):
    return 0.5 - np.sqrt(v * (1 - v))


def bounds(c, R):
    z = c * c
    b, a, q, k = -np.log2(z), np.log2(2 / (1 + z)), z / (1 + z), 0.5
    vmin = max(q, tau(hinv(R)))
    U = min(max(k * b * v, b * v + 1 - h(v) - R) for v in np.linspace(vmin, 0.4999, 4000))
    JPL = b * tau(hinv(R))
    p = (1 + c) / 2
    ss = np.linspace(0, 200, 200001)
    Esp = float(np.max(-np.log2(p ** (1 + ss) + (1 - p) ** (1 + ss)) - ss * R))
    return a - R, U, JPL, Esp


if __name__ == "__main__":
    for c in [0.6, 0.8, 0.9]:
        z = c * c
        b, a, q = -np.log2(z), np.log2(2 / (1 + z)), z / (1 + z)
        Rr = a - b * q / 2
        p = (1 + c) / 2
        Rcr = -(p * p * np.log(p) + (1 - p) ** 2 * np.log(1 - p)) / ((p * p + (1 - p) ** 2) * np.log(2))
        print(f"c={c}: R1={h(tau(q)):.5f} Rright={Rr:.5f} Rcr={Rcr:.5f} Rinf={-np.log2(p):.5f}")
        for R in list(np.linspace(h(tau(q)), Rr, 3)) + list(np.linspace(Rr, Rcr, 5))[1:]:
            lo, U, J, E = bounds(c, R)
            print(f"   R={R:.5f}  a-R={lo:.5f}  U={U:.5f}  JPL={J:.5f}  Esp={E:.5f}")
