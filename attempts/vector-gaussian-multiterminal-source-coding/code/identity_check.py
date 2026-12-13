"""Exact rational check of the polynomial identity behind Claim 2:
 D*K - s*y*(1-y)*(1+s)^2 == (1-s)*((1+s) - s*y)^3,
 D = (1-s^2) + s^2*y,  K = (1+s)^2 - 2*s*(1+s)*y - s*(1-s)*y^2,
checked as polynomials (degree <= 3 in y, <= 4 in s) on a 6x6 rational grid,
which determines them; plus a float check of the closed form of 1 - Phi(y)."""
from fractions import Fraction as F
def lhs(s, y):
    D = (1 - s*s) + s*s*y
    K = (1 + s)**2 - 2*s*(1 + s)*y - s*(1 - s)*y*y
    return D*K - s*y*(1 - y)*(1 + s)**2
def rhs(s, y):
    return (1 - s)*((1 + s) - s*y)**3
pts = [F(k, 7) for k in range(6)]
assert all(lhs(s, y) == rhs(s, y) for s in pts for y in [F(k, 5) - 1 for k in range(6)])
print("polynomial identity verified (exact, 36 points, degrees <=5 per variable)")
import random
for _ in range(100000):
    s = random.random(); y = random.random(); p = (1 - s)/(1 + s)
    Phi = s*(1 + p*y)**2 + s*y*(1 - y)*(1 - s)/((1 - s*s) + s*s*y)
    closed = (1 - s)**2*((1 + s) - s*y)**3/((1 + s)**2*((1 - s*s) + s*s*y))
    assert abs((1 - Phi) - closed) < 1e-12
print("1 - Phi(y) closed form verified (float, 1e5 samples)")
