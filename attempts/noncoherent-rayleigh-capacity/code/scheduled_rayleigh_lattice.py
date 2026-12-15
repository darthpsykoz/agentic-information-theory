"""Rational enclosures for the periodic entropy check in the Dec 15 attempt.

No floating-point operations. The periodic law is only a bulk model.
"""

from fractions import Fraction as F
from math import factorial


def require(condition):
    if not condition:
        raise ArithmeticError("failed rational enclosure")


def atan_inverse(n):
    # Alternating series at 1/n ends on a negative term.
    low = sum(F((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(20))
    return low, low + F(1, 41*n**41)


def pi_bounds():
    a, b = atan_inverse(5)
    c, d = atan_inverse(239)
    return 16*a - 4*d, 16*b - 4*c


def exp_bounds(x):
    require(0 < x < 40)
    # The term ratios from the first omitted term onward are below 1/4.
    low = sum(x**i / factorial(i) for i in range(160))
    return low, low + F(4, 3)*x**160 / factorial(160)


def certify(step, deviation, lower, upper):
    p, q = pi_bounds()
    # Round outward before exponentiation to keep fractions small.
    scale = 10**18
    a = F((2*p*p*scale)//step, scale)
    b = F((2*q*q*scale)//step + 1, scale)
    u = 1 / exp_bounds(b)[1]
    v = 1 / exp_bounds(a)[0]
    require(0 < a < b and 0 < u < v < F(1, 2))
    # Fourier energy per positive frequency has consecutive ratio <= 2v.
    first_low = 2*a*u
    first_high = 2*b*v / (1-v*v)
    ratio = F(1, 10000)
    require(2*v < ratio**2)
    require(4*first_high < deviation**2 * (1-ratio)**2 and 0 < deviation < 1)
    require(lower < first_low / (1+deviation))
    require(first_high / ((1-2*v)*(1-deviation)) < upper)
    print(f"step {step}: {lower} < periodic entropy loss < {upper} nats")


if __name__ == "__main__":
    certify(F(1), F(66, 100000), F("1.055e-7"), F("1.057e-7"))
    certify(F(1, 2), F("5e-8"), F("5.65107e-16"), F("5.65108e-16"))
