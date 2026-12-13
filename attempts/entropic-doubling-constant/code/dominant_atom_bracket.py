"""Dominant-atom bracket for the open sub-branch (claude-opus-5-5, 2026-12-12).

Float scan of B(p) = 3/4 - (1-p)*theta(p) - p - p/(4(1-p)), the coefficient of x in
the Branch-3b fibre estimate of 2026-12-06-gemini-4-neon-flag-soft-truncation.md with
the quotient surplus gamma*p removed, for thresholds a* in {0.825, 0.85, 0.875, 0.9}.
rho = 1 - 2 h^{-1}((a*-p)/(1-p)); theta(p) = max over 60 deficits d in [0.01, 1/(1-p)]
of min over M in {1.5,2,2.5,3,4,6,8} (log2 M > d) of Phi_M(d, rho)/d, with Phi_M
maximised over a 400-point tau grid.  Also prints the Branch-3a worst corner
g(a*) + g(1-a*) - 1/4.  Floating point, grid-based: not a certificate.

Run: python3 dominant_atom_bracket.py   (about 20 s)
"""
import numpy as np
from math import log2, log

LN2 = log(2)


def h(p):
    if p <= 0 or p >= 1:
        return 0.0
    return -(p * log2(p) + (1 - p) * log2(1 - p))


def hinv(z):
    lo, hi = 0.0, 0.5
    for _ in range(100):
        mid = (lo + hi) / 2
        if h(mid) < z:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def g(z):
    if z <= 0 or z >= 1:
        return 0.0
    p = hinv(z)
    return h(2 * p * (1 - p)) - z


def psi(M):
    return M * log2(M) - (M - 1) / LN2


def Phi(d, rho, M):
    L = log2(M)
    K = (M - 1) ** 2 / psi(M)
    best = 0.0
    for t in np.linspace(0, min(1, d / L), 400):
        if t >= 1:
            continue
        v = (1 - t) * log2(1 + rho ** 2 * max(K * (d - t * L) - t * t, 0) / (1 - t) ** 2) + t * d
        best = max(best, v)
    return best


def theta(rho, dmax):
    Ms = [1.5, 2, 2.5, 3, 4, 6, 8]
    worst = 0.0
    for d in np.linspace(0.01, dmax, 60):
        worst = max(worst, min(Phi(d, rho, M) / d for M in Ms if log2(M) > d))
    return worst


if __name__ == "__main__":
    for astar in [0.825, 0.85, 0.875, 0.9]:
        print("a*", astar, "3a worst-corner margin", round(g(astar) + g(1 - astar) - 0.25, 4))
        for p in [0.0, 0.05, 0.1, 0.15, 0.2, 0.25]:
            rho = 1 - 2 * hinv((astar - p) / (1 - p))
            th = theta(rho, 1 / (1 - p))
            B = 0.75 - (1 - p) * th - p - p / (4 * (1 - p))
            print("   p", p, "rho", round(rho, 3), "theta", round(th, 4), "B", round(B, 4))
