"""Exact constants for the GADC one-use separation. Run with Python 3.8+."""
from fractions import Fraction as F
from math import isqrt


def check(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def log_interval(x):
    """Bound log(x) for x >= 1 by the atanh series with geometric tail."""
    check(x >= 1)
    t = (x - 1) / (x + 1)
    n = 64
    low = 2 * sum(t**j / j for j in range(1, 2*n, 2))
    return low, low + 2*t**(2*n+1) / ((2*n+1)*(1-t*t))


def symmetric_threshold():
    log2 = log_interval(F(2))
    for q, sign in [(F(110027, 10**6), 1), (F(110028, 10**6), -1)]:
        u, v = log_interval(1/q), log_interval(1/(1-q))
        low = log2[0] - 2*(q*u[1] + (1-q)*v[1])
        high = log2[1] - 2*(q*u[0] + (1-q)*v[0])
        check(low > 0 if sign > 0 else high < 0)
        g = 4*q*(1-q)
        k = 4*(1-2*g)/g**2
        check(F(56479, 10000) < k < F(56482, 10000))
    print("0.110027 < q0 < 0.110028 and 5.6479 < K0 < 5.6482")


def finite_repetition_for_gadc():
    p, g, x, n = F(1, 10), F(9, 20), F(9, 10), 4000
    h = g*g*p*(1-p)
    check(5 < (1-2*g)/h < F(56479, 10000))
    s2 = g*p*(1-p) + g*(1-g)*(x-p)**2
    scale = 10**10
    lo = F(isqrt(s2.numerator * scale**2 // s2.denominator), scale)
    hi = lo + F(1, scale)
    check(0 < lo**2 <= s2 < hi**2)
    factor = 4*x*(1-x)
    b_low = 1 - factor*(1-g)/(1+2*lo)
    b_high = 1 - factor*(1-g)/(1+2*hi)
    numerator = 1-2*g-2*h/lo
    check(numerator > 0)
    e_low = b_low + factor*numerator/(1+2*hi)
    b, e = F(895346853, 10**9), F(898823288, 10**9)
    check(0 < b_high < b < e < e_low < 1)
    # h_bin(b^n/2) <= (b^n/2)(2+n(1/b-1)), in nats.
    bob = b**n / 2 * (2+n*(1/b-1))
    eve = e**n / (4*(n+1))
    check((eve-bob)/n > F(1, 2**644))
    print("p=1/10, g=9/20, x=9/10, n=4000: Ic/n > 2^(-644) nats")


if __name__ == "__main__":
    symmetric_threshold()
    finite_repetition_for_gadc()
