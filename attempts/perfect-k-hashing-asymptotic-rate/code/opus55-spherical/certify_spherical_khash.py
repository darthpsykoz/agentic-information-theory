"""Certified evaluation of the spherical (Kabatiansky-Levenshtein) upper bound on R_k.

Claim checked: for each listed k and rational r, with FK = k!/k^(k-1) and s = 1 - r/FK,
    (k-1) * K(s) < r,   K(s) = (1+u) log2(1+u) - u log2(u),  u = ((1-s^2)^(-1/2) - 1)/2.
Since K is increasing on (0,1), this implies R_k <= r by the argument in the attempt file.
All arithmetic is interval arithmetic (mpmath.iv, 200 bits); r and FK are exact rationals.
"""
import sys
from fractions import Fraction as Fr
from math import factorial
from mpmath import iv, mp
iv.prec = 200
mp.prec = 200

def ivfrac(q):  # exact rational -> tight interval
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)

def K_iv(s):
    u = ((1 - s * s) ** iv.mpf(-0.5) - 1) / 2
    return (1 + u) * iv.log(1 + u) / iv.log(2) - u * iv.log(u) / iv.log(2)

def check(k, r):
    FK = Fr(factorial(k), k ** (k - 1))
    assert 0 < r < FK
    s = ivfrac(1 - r / FK)
    val = (k - 1) * K_iv(s)
    ok = val.b < ivfrac(r).a
    return ok, val, FK

def root_float(k):
    from math import log2, factorial as fa
    FK = fa(k) / k ** (k - 1)
    def K(s):
        u = ((1 - s * s) ** -0.5 - 1) / 2
        return (1 + u) * log2(1 + u) - u * log2(u)
    lo, hi = 1e-12, FK * (1 - 1e-15)
    for _ in range(200):
        R = (lo + hi) / 2
        if R < (k - 1) * K(1 - R / FK): lo = R
        else: hi = R
    return hi

# r values: smallest 6-significant-digit decimals above the float root
targets = {4: "0.292516", 5: "0.166408", 6: "0.0852336", 7: "0.0408225", 8: "0.0186909",
           9: "0.00829113", 10: "0.00359343", 11: "0.00153007", 12: "0.000642466"}
for k, rs in targets.items():
    r = Fr(rs)
    ok, val, FK = check(k, r)
    print(f"k={k:2d} FK={float(FK):.7g} root~{root_float(k):.9g}  r={rs}  (k-1)K(1-r/FK) in [{float(val.a):.9g},{float(val.b):.9g}]  certified={ok}")
    assert ok
print("ALL CERTIFIED")
