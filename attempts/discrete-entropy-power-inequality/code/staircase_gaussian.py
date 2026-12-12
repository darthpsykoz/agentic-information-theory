"""Increments of X = m*G + B, G centred discrete Gaussian (weights e^{-k^2/(2v)}),
B independent uniform on a residue pattern.  Prints delta_n - b_n for n=1..4.
Usage: python3 staircase_gaussian.py m pattern v1 v2 ...   (pattern e.g. 0,1)"""
import sys
import numpy as np


def H(p):
    q = p[p > 1e-300]
    return float(-(q * np.log(q)).sum())


def law(m, pattern, v):
    K = int(12 * np.sqrt(v)) + 12
    k = np.arange(-K, K + 1)
    g = np.exp(-k ** 2 / (2 * v))
    g /= g.sum()
    p = np.zeros(m * (2 * K) + max(pattern) + 1)
    for b in pattern:
        p[m * (k + K) + b] += g / len(pattern)
    return p


if __name__ == "__main__":
    m = int(sys.argv[1])
    pattern = [int(t) for t in sys.argv[2].split(",")]
    for v in map(float, sys.argv[3:]):
        p = law(m, pattern, v)
        P = [np.array([1.0]), p]
        for _ in range(4):
            P.append(np.convolve(P[-1], p))
        Hs = [H(s) for s in P]
        d = [Hs[n + 1] - Hs[n] - 0.5 * np.log((n + 1) / n) for n in range(1, 5)]
        print(f"m={m} B={pattern} v={v:7.2f} H(X)={Hs[1]:.4f} "
              + " ".join(f"d{n}={x:+.4e}" for n, x in zip(range(1, 5), d))
              + f"  v^2*d2={v * v * d[1]:+.4f} v^2*d3={v * v * d[2]:+.4f}", flush=True)
