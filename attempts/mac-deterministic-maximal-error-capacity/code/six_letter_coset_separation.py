r"""Certified separation of three finite zero-error points of the six-letter regular sd-MAC from the
single-letter coset-scheme region

    G' = conv( [0,1]x[0,1]  U  U_{q in [0,1]} [0,(1-q) log2 3] x [0, h(q)] )      (coordinates (R1, R2)).

For a direction lam = (l1, l2) > 0 the support function of G' is
    sigma(lam) = max( l1 + l2 ,  l1 log2 3 + l2 log2(1 + 2^{-l1 log2 3 / l2}) ),
using max_q [h(q) - c q] = log2(1 + 2^{-c}).  A point p lies outside G' iff lam.p > sigma(lam) for some lam >= 0.
We exhibit a rational lam for each point and verify the strict inequality with Python's decimal module at
80 significant digits.  decimal's ln/exp/power/division are correctly rounded, each of the ~30 operations has
relative error <= 1e-79, so the total error is < 1e-70, far below the printed margins (> 1e-3).

Points (from the Lean module InfoTheory.PaperProofs.MacSixLetterSdMac, all in cl C_max):
  P2  = (log2 6 / 2,  log2 3 / 2)     length-2 code, 6 x 3
  P3a = (log2 12 / 3, log2 7 / 3)     length-3 code, 12 x 7
  P3b = (log2 18 / 3, 2/3)            length-3 code, 18 x 4
Also prints, for comparison, sigma_Ra(lam) for the average-error region
  R_a = conv U_q [0, q + (1-q) log2 3] x [0, h(q)]:  sigma_Ra = l1 log2 3 + l2 log2(1 + 2^{-l1 (log2 3 - 1)/l2}).
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction
import math

getcontext().prec = 80
LN2 = D(2).ln()
def lg(x):
    return D(x).ln() / LN2
L3 = lg(3)

def sigma_G(l1, l2):
    return max(l1 + l2, l1 * L3 + l2 * lg(1 + (-(l1 * L3) / l2 * LN2).exp()))

def sigma_Ra(l1, l2):
    return l1 * L3 + l2 * lg(1 + (-(l1 * (L3 - 1)) / l2 * LN2).exp())

pts = {'P2': (lg(6) / 2, L3 / 2), 'P3a': (lg(12) / 3, lg(7) / 3), 'P3b': (lg(18) / 3, D(2) / 3)}

def best_lambda(p):
    p1, p2 = float(p[0]), float(p[1]); l3 = math.log2(3)
    best = None
    for k in range(1, 1000):
        l1 = k / 1000; l2 = 1 - l1
        s = max(l1 + l2, l1 * l3 + l2 * math.log2(1 + 2 ** (-l1 * l3 / l2)))
        m = l1 * p1 + l2 * p2 - s
        if best is None or m > best[0]:
            best = (m, k)
    return Fraction(best[1], 1000)

ok = True
for name, p in pts.items():
    fl1 = best_lambda(p); fl2 = 1 - fl1
    l1 = D(fl1.numerator) / D(fl1.denominator); l2 = D(fl2.numerator) / D(fl2.denominator)
    sg = sigma_G(l1, l2); val = l1 * p[0] + l2 * p[1]
    margin = val - sg
    sep = margin > D('1e-60')
    ok &= sep
    print(f"{name}: p=({float(p[0]):.5f},{float(p[1]):.5f}) lam=({fl1},{fl2})  lam.p={float(val):.6f}  "
          f"sigma_G'={float(sg):.6f}  margin={float(margin):.6f}  sigma_Ra={float(sigma_Ra(l1, l2)):.6f}  outside G': {sep}")
print('ALL SEPARATIONS CERTIFIED' if ok else 'FAILED')
