"""Rigorous enclosure of c3 = (16/3) exp(-sqrt(e) E1(1/2)) (Python 3 stdlib only).

c3 = N(E1 - E2 + E3) / (N(E1) + N(E2) + N(E3)) for i.i.d. standard exponentials.
All arithmetic is exact (fractions.Fraction); every series is truncated with an
explicit remainder bound, so the printed interval is a certified enclosure.

Inputs: Euler's constant gamma in [0.5772156649015328, 0.5772156649015329]
(published decimal expansion 0.57721566490153286060...).
"""
from fractions import Fraction as F
from math import factorial

GAMMA_LO = F(5772156649015328, 10**16)
GAMMA_HI = F(5772156649015329, 10**16)


def exp_enclosure(z, terms=40):
    """Enclose exp(z) for rational 0 <= z <= 1."""
    assert 0 <= z <= 1
    s = sum(z**j / factorial(j) for j in range(terms))
    rem = 3 * z**terms / factorial(terms)  # Lagrange remainder, e^z <= 3
    return s, s + rem


def log2_enclosure(terms=80):
    """log 2 = sum_{j>=1} 1/(j 2^j); tail after N terms <= 1/((N+1) 2^N)."""
    s = sum(F(1, j * 2**j) for j in range(1, terms + 1))
    return s, s + F(1, (terms + 1) * 2**terms)


def e1_half_enclosure(terms=40):
    """E1(x) = -gamma - log x + sum_{j>=1} (-1)^{j+1} x^j/(j j!) at x = 1/2.
    The series alternates with decreasing terms, so consecutive partial sums bracket it."""
    x = F(1, 2)
    partial = [F(0)]
    for j in range(1, terms + 2):
        partial.append(partial[-1] + (-1)**(j + 1) * x**j / (j * factorial(j)))
    lo_series, hi_series = min(partial[-1], partial[-2]), max(partial[-1], partial[-2])
    l2lo, l2hi = log2_enclosure()
    return -GAMMA_HI + l2lo + lo_series, -GAMMA_LO + l2hi + hi_series


sqrt_e_lo, sqrt_e_hi = exp_enclosure(F(1, 2))
e1_lo, e1_hi = e1_half_enclosure()
z_lo, z_hi = sqrt_e_lo * e1_lo, sqrt_e_hi * e1_hi       # z = sqrt(e) E1(1/2) in (0, 1)
assert 0 < z_lo < z_hi < 1
ez_lo, _ = exp_enclosure(z_lo)
_, ez_hi = exp_enclosure(z_hi)
c3_lo, c3_hi = F(16, 3) / ez_hi, F(16, 3) / ez_lo

def outward(lo, hi, digits):
    """Decimal strings rounded outward: lower endpoint down, upper endpoint up."""
    from math import floor, ceil
    s = 10**digits
    return "%.*f" % (digits, F(floor(lo * s), s)), "%.*f" % (digits, F(ceil(hi * s), s))


print("E1(1/2) in [%s, %s]" % outward(e1_lo, e1_hi, 15))
print("sqrt(e) E1(1/2) in [%s, %s]" % outward(z_lo, z_hi, 15))
print("c3 in [%s, %s]  (outward-rounded)" % outward(c3_lo, c3_hi, 12))
assert c3_lo > F(21192, 10000)
assert c3_hi < F(21193, 10000)
print("CERTIFIED: 2.1192 < c3 < 2.1193")
