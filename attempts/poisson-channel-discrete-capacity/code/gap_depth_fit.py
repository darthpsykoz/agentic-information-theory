"""Fits of the measured gap depth Lambda_A against the square-root width S.

Usage:
  python3 gap_depth.py data/kkt_poisson_lam0_0.jsonl 400 > d0.txt
  python3 gap_depth.py data/kkt_poisson_lam0_1.jsonl 400 > d1.txt
  python3 gap_depth_fit.py d0.txt 0 d1.txt 1
Fits use all stored peaks with S >= 12 (81 peaks at lam0 = 0, 74 at lam0 = 1).
"""
import sys

import numpy as np

args = sys.argv[1:]
for fn, lam0 in zip(args[::2], map(float, args[1::2])):
    d = np.loadtxt(fn, skiprows=1)
    A, N, L, Lam = d[:, 0], d[:, 1], d[:, 2], d[:, 3]
    S = L - 2 * np.sqrt(lam0)
    m = S >= 12
    x, y = S[m], Lam[m]
    print(fn, "log-log slope of Lambda vs S:", np.polyfit(np.log(x), np.log(y), 1)[0])
    for name, f in [("S^(2/3)", x ** (2 / 3)), ("log S", np.log(x)),
                    ("S", x), ("S^(1/2)", x ** 0.5)]:
        X = np.vstack([f, np.ones_like(f)]).T
        c = np.linalg.lstsq(X, y, rcond=None)[0]
        r = y - X @ c
        print(f"  {name:8s} a={c[0]:.3f} b={c[1]:.3f} rms={np.sqrt(np.mean(r ** 2)):.3f}")
    for i in np.linspace(0, len(A) - 1, 6).astype(int):
        print("   A=%.1f N=%d S=%.2f Lambda=%.2f N/(S sqrt Lambda)=%.3f"
              % (A[i], N[i], S[i], Lam[i], N[i] / (S[i] * np.sqrt(Lam[i]))))
