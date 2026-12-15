"""Rational certificate for the half-rate two-channel degree lower bound.

Run with Python 3, no dependencies. All asserted inequalities are exact.
"""
from fractions import Fraction as F
from math import factorial


def log_bounds(x):
    """Enclose ln(x) for x >= 1 by the atanh series with geometric tail."""
    assert x >= 1
    z = (x - 1) / (x + 1)
    n = 48
    lo = 2 * sum(z**k / k for k in range(1, 2*n, 2))
    return lo, lo + 2 * z**(2*n+1) / ((2*n+1) * (1-z*z))


def certify():
    q, s = F(1, 2), F(4999, 10000)
    p = F(11, 100)
    _, log2_hi = log_bounds(F(2))
    entropy_lo = (p*log_bounds(1/p)[0] + (1-p)*log_bounds(1/(1-p))[0]) / log2_hi
    assert entropy_lo > s  # target BSC crossover is smaller than p

    # Bound the bracket in (6) from below on [0,T]. For k > n use
    # b_k + t^k <= 1/s, then sum the geometric series.
    a, T, n = (1-2*p)**2, F(19, 100), 6
    g = 1 - (1-a)/s
    endpoint = g - T
    integral = g*T - T*T/2
    for k in range(2, n+1):
        b = (1-a**k)/s - 1
        assert b > 0
        endpoint -= (b + T**k)*T**(k-1)/(2*k-1)
        integral -= (b*T**k + T**(2*k)/2)/(k*(2*k-1))
    tail = T**n / (s*(2*n+1)*(1-T))
    endpoint -= tail
    integral -= T * tail / (n+1)
    assert endpoint > F(3, 1000)
    assert integral / (2*log2_hi) > F(1525, 100000)
    w = q * F(1525, 100000) / (q-s)
    assert w > 76
    # (exp(w)-1)/w has a power series with positive coefficients.
    lower = sum(F(76**k, factorial(k+1)) for k in range(150))
    assert lower > 13 * 10**30
    print("R = 1/2, common entropy = 4999/10000")
    print("p < 11/100, bracket > 3/1000, C > 0.01525, w > 76")
    print("mean check degree > 1.3e31, mean variable degree > 6.5e30")


if __name__ == "__main__":
    certify()
