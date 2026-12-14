#!/usr/bin/env python3
"""Independent exact-rational certificate of 0.0528 < Delta < 0.0530 (Python stdlib only).

    Delta = int_0^inf [ e^{-2t} - (1-t)_+ ]_+ / t^2 dt.

No floating point is used.  Steps:
  * On [0, 1/2] the integrand vanishes: g(t) = e^{-2t} - (1 - t) is convex with g(0) = 0
    and g(1/2) = e^{-1} - 1/2 < 0, so g <= 0 on [0, 1/2].
  * On [1/2, 8], split into panels [a, b] of width 1/4096.  For s = t/8 in [0, 1] the
    alternating Taylor series of e^{-s} gives  T_11(s) <= e^{-s} <= T_11(s) + s^12/12!,
    where T_11 is the degree-11 partial sum (the terms decrease in absolute value since
    s <= 1).  Raising to the 16th power encloses e^{-2t}.  On a panel, e^{-2t} is
    decreasing and (1-t)_+ is nonincreasing, so the integrand's numerator lies between
    [e^{-2b} - (1-a)_+]_+ and [e^{-2a} - (1-b)_+]_+; dividing by b^2 resp. a^2 gives
    lower/upper panel bounds.
  * The tail beyond 8 is at most int_8^inf e^{-2t}/64 dt = e^{-16}/128 <= e^{-16}/8,
    and e^{-16} is bounded above by the same Taylor enclosure.
  * Each panel contribution is rounded outward to a multiple of 10^-12.
"""
from fractions import Fraction as F
from math import factorial


def exp_neg2t_bounds(t):
    """Rational enclosure of e^{-2t} for 0 <= t <= 8, via (e^{-t/8})^16."""
    s = F(t) / 8
    assert 0 <= s <= 1
    partial = sum((-s) ** k / factorial(k) for k in range(12))  # degree 11
    lower = partial  # next term (+s^12/12!) is positive, series alternating & decreasing
    upper = partial + s ** 12 / factorial(12)
    assert 0 < lower <= upper
    return lower ** 16, upper ** 16


def floor_units(x):
    y = x * 10 ** 12
    return y.numerator // y.denominator


def ceil_units(x):
    return -floor_units(-x)


# [0, 1/2]: g(1/2) = e^{-1} - 1/2 < 0 certified
_, e_half_hi = exp_neg2t_bounds(F(1, 2))
assert e_half_hi < F(1, 2)

N = 4096
lower = 0
upper = 0
a = F(1, 2)
_, ea_hi = exp_neg2t_bounds(a)
for j in range(N // 2 + 1, 8 * N + 1):
    b = F(j, N)
    eb_lo, eb_hi = exp_neg2t_bounds(b)
    num_lo = max(F(0), eb_lo - max(F(0), 1 - a))
    num_hi = max(F(0), ea_hi - max(F(0), 1 - b))
    lower += floor_units((b - a) * num_lo / b ** 2)
    upper += ceil_units((b - a) * num_hi / a ** 2)
    a, ea_hi = b, eb_hi
assert a == 8
upper += ceil_units(ea_hi / 8)  # tail bound e^{-16}/8, with ea_hi >= e^{-16}

print("Delta in [%d, %d] x 1e-12" % (lower, upper))
assert 52_800_000_000 < lower <= upper < 53_000_000_000
print("CERTIFIED (exact rational arithmetic): 0.0528 < Delta < 0.0530")
