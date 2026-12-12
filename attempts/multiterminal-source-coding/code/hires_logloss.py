"""Courtade-Weissman log-loss + Fano converse at high resolution, 2026-12-12 claude-opus-5-5.

BSC test channels U_j = X_j xor Bern(delta) are a Berger-Tung *log-loss* point with
H(X_j|U1U2) = F(delta).  Choosing delta with F(delta) = h(D) gives a point of the region
that the CW+Fano converse must allow at Hamming distortion D, with sum rate
   I(X;U) = 1 + h(p) - 2h(D) + I(X1;X2|U1U2)        (exact identity).
This script evaluates I(X1;X2|U)/D and the chi^2 bound used in Claim 3.
"""
import numpy as np
from scipy.optimize import brentq


def H(v):
    v = np.asarray(v, float); v = v[v > 0]
    return float(-(v * np.log2(v)).sum())


def h(x):
    return H([x, 1 - x])


def post(p, d, v):
    """posterior of (N1,N2) given V = U1 xor U2 = v (Z = v xor N1 xor N2)."""
    w = np.zeros((2, 2))
    for n1 in (0, 1):
        for n2 in (0, 1):
            z = v ^ n1 ^ n2
            w[n1, n2] = (d if n1 else 1 - d) * (d if n2 else 1 - d) * (p if z else 1 - p)
    return w.sum(), w / w.sum()


def stats(p, d):
    HX1 = 0.0; I12 = 0.0; chi = 0.0
    for v in (0, 1):
        pv, w = post(p, d, v)
        a = w.sum(1); b = w.sum(0)
        HX1 += pv * H(a)
        I12 += pv * (H(a) + H(b) - H(w.ravel()))
        chi += pv * (((w - np.outer(a, b)) ** 2) / np.outer(a, b)).sum()
    return HX1, I12, chi


for p in (0.1, 0.25, 0.4):
    for D in (1e-2, 1e-3, 1e-4, 1e-5):
        delta = brentq(lambda d: stats(p, d)[0] - h(D), 1e-14, 0.4)
        _, I12, chi = stats(p, delta)
        q = 2 * delta * (1 - delta)
        rate = 1 + h(p * (1 - q) + (1 - p) * q) - 2 * h(delta)
        slb = 1 + h(p) - 2 * h(D)
        print(f"p={p} D={D:.0e} delta={delta:.4e} rate-SLB={rate - slb:.3e} "
              f"I(X1;X2|U)={I12:.3e} (ratio/D={I12 / D:.2e}) chi2/delta^2={chi / delta**2:.3f}")
