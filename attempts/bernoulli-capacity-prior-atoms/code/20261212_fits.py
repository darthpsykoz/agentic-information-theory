#!/usr/bin/env python3
"""Growth fits for k_n from the continuation table (CSV from 20261212_symmetric_continuation.py).

For each candidate shape x(n) fit k ~ a x(n) + b by least squares on the rows with n >= NMIN,
and fit a free power k ~ a n^gamma + b.  Also prints local exponents d log k / d log n between
the first n of each atom count (transition points).

Usage: python 20261212_fits.py table.csv [NMIN=50]
"""
import sys, csv, math
import numpy as np
from scipy.optimize import curve_fit

rows = [r for r in csv.DictReader(open(sys.argv[1]))]
NMIN = int(sys.argv[2]) if len(sys.argv) > 2 else 50
n = np.array([int(r['n']) for r in rows], float)
k = np.array([int(r['k']) for r in rows], float)
sel = n >= NMIN
N, Kv = n[sel], k[sel]
shapes = {
    'n^(2/3)': N ** (2 / 3),
    'n^(1/2)': N ** 0.5,
    'sqrt(n ln n)': np.sqrt(N * np.log(N)),
    'n^(2/3)/ln n': N ** (2 / 3) / np.log(N),
    'n^(3/4)': N ** 0.75,
    'sqrt(n) ln n': np.sqrt(N) * np.log(N),
}
print(f"rows used: {sel.sum()}  (n from {int(N.min())} to {int(N.max())})")
for name, x in shapes.items():
    A = np.vstack([x, np.ones_like(x)]).T
    (a, b), *_ = np.linalg.lstsq(A, Kv, rcond=None)
    r = Kv - (a * x + b)
    print(f"  k ~ a*{name:13s} + b : a={a:.4f} b={b:+.3f}  rms={math.sqrt((r**2).mean()):.3f}  max|r|={abs(r).max():.3f}")
f = lambda x, a, g, b: a * x ** g + b
(a, g, b), cov = curve_fit(f, N, Kv, p0=(1, 0.66, 0))
r = Kv - f(N, a, g, b)
print(f"  free power: a={a:.4f} gamma={g:.4f} (+-{math.sqrt(cov[1,1]):.4f}) b={b:+.3f} rms={math.sqrt((r**2).mean()):.3f}")
# transitions
first = {}
for nn, kk in zip(n, k):
    first.setdefault(int(kk), int(nn))
ks = sorted(first)
print("transition points (k: first n with k atoms):")
print("  " + ", ".join(f"{kk}:{first[kk]}" for kk in ks))
T = np.array([[kk, first[kk]] for kk in ks if first[kk] >= 20], float)
print("local exponent d ln k / d ln n over windows of 10 transitions:")
for i in range(0, len(T) - 10, 10):
    k1, n1 = T[i]; k2, n2 = T[i + 10]
    print(f"  k {int(k1)}->{int(k2)}  n {int(n1)}->{int(n2)}: {math.log(k2 / k1) / math.log(n2 / n1):.3f}")
