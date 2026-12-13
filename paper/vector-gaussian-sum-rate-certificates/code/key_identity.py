"""Exact check of the polynomial identities used in the paper (Lemma on the end-point function).

  g_s(l) = s(1+(1-s)l)^2 + s(1-s) l (1-(1+s)l) / (1-s+s^2 l)
  f_s(l) = s(1-(1-s)l)^2 + s(1-s) l (1-(1+s)l) / (1-s+s^2 l)
Identities:  (1-s+s^2 l)(1-g_s(l)) = (1-s)^2 (1-s l)^3,     g_s(l) - f_s(l) = 4 s (1-s) l.
After clearing the denominator both sides are polynomials of degree <= 6 in s and <= 3 in l,
so agreement on a 7 x 4 grid of distinct rationals proves them; we use a 12 x 12 grid.
Also prints delta(sigma) = max(sigma, max_{0<=l<=1/(1+s)} sqrt(f_s(l))) for a few sigma.
"""
from fractions import Fraction as Fr
import math

def g(s, l): return s*(1+(1-s)*l)**2 + s*(1-s)*l*(1-(1+s)*l)/(1-s+s*s*l)
def f(s, l): return s*(1-(1-s)*l)**2 + s*(1-s)*l*(1-(1+s)*l)/(1-s+s*s*l)

ok = True
for i in range(12):
    for j in range(12):
        s = Fr(i, 13); l = Fr(j, 7)
        ok &= (1-s+s*s*l)*(1-g(s, l)) == (1-s)**2*(1-s*l)**3
        ok &= g(s, l) - f(s, l) == 4*s*(1-s)*l
print("identities exact on 12x12 rational grid:", ok)
for sig in (0.3, 0.7, 0.9, 0.99, 0.999):
    s = sig*sig; L = [k/(1+s)/200000 for k in range(200001)]
    m = max(f(s, l) for l in L)
    print("sigma=%.3f  max_l sqrt(f)=%.9f  delta(sigma)=%.9f" % (sig, math.sqrt(m), max(sig, math.sqrt(m))))
