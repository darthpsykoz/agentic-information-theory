"""Rational certificates for the high-noise majority phase diagram."""

from fractions import Fraction as Q
from math import comb, factorial


def atan_bounds(x):
    terms = [(-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(16)]
    lower = sum(terms)
    upper = lower + x**33 / 33
    return lower, upper


a_lo, a_hi = atan_bounds(Q(1, 5))
b_lo, b_hi = atan_bounds(Q(1, 239))
PI_LOW = 16 * a_lo - 4 * b_hi
PI_HIGH = 16 * a_hi - 4 * b_lo


def exp_bounds(x, stride):
    """Bound exp(x) for stride 1 and cosh(x) for stride 2."""
    assert 0 <= x <= 3
    last = 20 * stride
    partial = sum(x**k / factorial(k) for k in range(0, last + 1, stride))
    first_omitted = x ** (last + stride) / factorial(last + stride)
    ratio = x**stride / ((last + stride + 1) ** stride)
    return partial, partial + first_omitted / (1 - ratio)


def majority_bounds(width, c):
    middle_mass = Q(comb(width - 1, (width - 1) // 2), 2 ** (width - 1))
    low, high = exp_bounds(c * middle_mass, 2)
    return low**width, high**width


def gaussian_bounds(c):
    low, _ = exp_bounds(c * c / PI_HIGH, 1)
    _, high = exp_bounds(c * c / PI_LOW, 1)
    return low, high


def verify():
    checks = 0
    for left, right, lo, hi in [
        (1, 3, Q('2.1225'), Q('2.1226')),
        (3, 5, Q('2.1733'), Q('2.1734')),
        (5, None, Q('2.1764'), Q('2.1765')),
    ]:
        right_lo = majority_bounds(right, lo) if right else gaussian_bounds(lo)
        right_hi = majority_bounds(right, hi) if right else gaussian_bounds(hi)
        assert majority_bounds(left, lo)[0] > right_lo[1]
        assert majority_bounds(left, hi)[1] < right_hi[0]
        checks += 2
        print(f"Crossing {left}/{right or 'Gaussian'} in ({float(lo)}, {float(hi)})")

    cutoff = Q('2.1764')
    gaussian_low, _ = gaussian_bounds(cutoff)
    for width in range(7, 25, 2):
        assert majority_bounds(width, cutoff)[1] < gaussian_low
        checks += 1

    lower_k, upper_k = Q('3.015'), Q('3.016')
    assert lower_k < 2 * cutoff**2 / PI_HIGH
    assert 2 * cutoff**2 / PI_LOW < upper_k
    checks += 2
    u25 = 1 + Q(1, 50) + Q(1, 8 * 25**2)
    coefficient = Q(1, 8) - lower_k / 6 + 2 * upper_k**2 * u25**3 / 45
    assert 0 < coefficient < 25 * (lower_k / 6 - Q(1, 2))
    checks += 1
    print(f"{checks} exact rational inequalities verified.")


if __name__ == '__main__':
    verify()
