"""Independent check of the output-run part of beta_3.

Evaluates f(d) = -(1-d) D(q(d,d) || g) / nu(d,d)  (bits) at real d from the output run
law q computed numerically from generating function (1) of 2026-12-03-codex-scheduled.md,
then fits f(d) = f2 d^2 + f3 d^3 + ... and compares f2, f3 with out2, out3 of
cubic_coefficient.py.  Usage: python3 check_output_run_part.py
"""
import math

from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60
mpf = Decimal
binomial = math.comb


def mlog(x):
    return Decimal(x).ln()

L = 260
a = mpf(1) / 2 * sum(mpf(2) ** (-l) * l * mlog(l) for l in range(1, 400))
z = [None] + [l * mlog(l) - a * l if l > 1 else -a for l in range(1, L + 1)]
g = [None] + [mpf(2) ** (-l) for l in range(1, L + 1)]


def f(d):
    d = mpf(d)
    p = [None] + [g[l] * (1 + d * z[l]) for l in range(1, L + 1)]
    # P(u) as polynomial in s, u = d + (1-d)s
    Pu = [mpf(0)] * (L + 1)
    for l in range(1, L + 1):
        for j in range(0, l + 1):
            Pu[j] += p[l] * binomial(l, j) * d ** (l - j) * (1 - d) ** j
    u0 = sum(p[l] * d ** l for l in range(1, L + 1))
    num = Pu[:]
    num[0] -= u0
    # Q = num / (1 - u0 * Pu)
    den = [-u0 * c for c in Pu]
    den[0] += 1
    q = [mpf(0)] * (L + 1)
    for j in range(L + 1):
        s = num[j] - sum(den[i] * q[j - i] for i in range(1, j + 1))
        q[j] = s / den[0]
    assert abs(q[0]) < mpf(10) ** -40
    mass = sum(q[1:])
    D = sum(q[l] * mlog(q[l] / g[l]) for l in range(1, L + 1) if q[l] > 0)
    nu = sum(l * q[l] for l in range(1, L + 1))
    return -(1 - d) * D / nu / mlog(2), mass


ds = [mpf(k) / mpf(4000) for k in range(1, 9)]
vals = []
for d in ds:
    v, mass = f(d)
    vals.append(v)
    print(f"d={float(d):.6f} f={float(v):.15e} mass-1={float(mass-1):.1e}")
# fit f(d)/d^2 = f2 + f3 d + ... with a degree-7 polynomial (exact interpolation)
# exact rational Lagrange/Vandermonde solve on the Decimal data
n = len(ds)
M = [[Fraction(d) ** k for k in range(n)] + [Fraction(v) / Fraction(d) ** 2]
     for v, d in zip(vals, ds)]
for col in range(n):
    piv = M[col][col]
    M[col] = [x / piv for x in M[col]]
    for r in range(n):
        if r != col and M[r][col] != 0:
            fac = M[r][col]
            M[r] = [x - fac * y for x, y in zip(M[r], M[col])]
print("f2 =", float(M[0][n]))
print("f3 =", float(M[1][n]))
