"""Deficit of (shifted) discrete Gaussians at prescribed input entropy (orders n=1..4).
Usage: python3 gaussian_at_entropy.py h1 h2 ...   (float64)"""
import sys
import numpy as np
from scipy.optimize import brentq


def dg(v, c, K=60):
    x = np.arange(-K, K + 1)
    w = np.exp(-(x - c) ** 2 / (2 * v))
    return w / w.sum()


def H(p):
    q = p[p > 1e-300]
    return float(-(q * np.log(q)).sum())


def incs(p, nmax=4):
    P = [np.array([1.0]), p]
    for _ in range(nmax):
        P.append(np.convolve(P[-1], p))
    Hs = [H(s) for s in P]
    return [Hs[n + 1] - Hs[n] - 0.5 * np.log((n + 1) / n) for n in range(1, nmax + 1)]


if __name__ == "__main__":
    for h in map(float, sys.argv[1:]):
        out = []
        for c in [0.0, 0.25]:
            v = brentq(lambda v: H(dg(v, c)) - h, 1e-3, 50)
            out.append((c, v, incs(dg(v, c))))
        for c, v, d in out:
            print(f"h={h:.3f} c={c} v={v:.5f}", " ".join(f"{x:.4e}" for x in d))
