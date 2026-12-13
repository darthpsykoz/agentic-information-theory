#!/usr/bin/env python3
"""Certify the octahedral MLSI interval with rational enclosures."""

from fractions import Fraction
from functools import lru_cache
from math import ceil, floor


def log_unit_interval(value):
    """Enclose log(value) for 1 <= value <= 2 using the atanh series."""
    z = (value - 1) / (value + 1)
    square = z * z
    term = z
    lower = Fraction(0)
    for denominator in range(1, 34, 2):
        lower += 2 * term / denominator
        term *= square
    return lower, lower + 2 * term / (35 * (1 - square))


LOG_TWO = log_unit_interval(Fraction(2))
SCALE = 10**20


@lru_cache(maxsize=None)
def log_bounds(value):
    exponent = 0
    while value > 2:
        value /= 2
        exponent += 1
    while value < 1:
        value *= 2
        exponent -= 1
    lower, upper = log_unit_interval(value)
    shifts = [exponent * bound for bound in LOG_TWO]
    lower += min(shifts)
    upper += max(shifts)
    return Fraction(floor(lower * SCALE), SCALE), Fraction(ceil(upper * SCALE), SCALE)


def imbalance_bounds(y):
    """Return intervals for g, D and L at z = (y-1)/(y+1)."""
    if y == 1:
        return (Fraction(1), Fraction(1)), (Fraction(0),) * 2, (Fraction(0),) * 2
    log_y_lower, log_y_upper = log_bounds(y)
    log_mean_lower, log_mean_upper = log_bounds((1 + y) / 2)
    half_difference = (y - 1 / y) / 2
    g = (half_difference / log_y_upper, half_difference / log_y_lower)
    d = (
        max(Fraction(0), y / (1 + y) * log_y_lower - log_mean_upper),
        y / (1 + y) * log_y_upper - log_mean_lower,
    )
    ell = (log_mean_lower - log_y_upper / 2, log_mean_upper - log_y_lower / 2)
    return g, d, ell


def deficit_bounds(rate, w, d, ell):
    t = rate - 1
    w_low, w_high = w
    # All w used in the certificate exceed one.
    return (
        -(t * w_high + 1) * log_bounds(w_high)[1]
        + rate * (w_low + 2) * log_bounds((w_low + 2) / 3)[0]
        - t * w_high * d[1] + ell[0],
        -(t * w_low + 1) * log_bounds(w_low)[0]
        + rate * (w_high + 2) * log_bounds((w_high + 2) / 3)[1]
        - t * w_low * d[0] + ell[1],
    )


def slope_bounds(rate, w_low, w_high, d_low, d_high):
    t = rate - 1
    return (
        1 - 1 / w_low - t * log_bounds(w_high)[1]
        + rate * log_bounds((w_low + 2) / 3)[0] - t * d_high,
        1 - 1 / w_high - t * log_bounds(w_low)[0]
        + rate * log_bounds((w_high + 2) / 3)[1] - t * d_low,
    )


def certify_positive(rate, intervals):
    t = rate - 1

    @lru_cache(maxsize=None)
    def profile(y):
        g, d, ell = imbalance_bounds(y)
        return (g[0] / t, g[1] / t), d, ell

    # Analytical tail bound applies from w=9 onward.
    assert profile(Fraction(100))[0][0] > 9
    pending = [(left, right, 0) for left, right in intervals]
    checked = 0
    while pending:
        left, right, depth = pending.pop()
        middle = (left + right) / 2
        w_left, d_left, _ = profile(left)
        w_right, d_right, _ = profile(right)
        w_middle, d_middle, ell_middle = profile(middle)
        slope_low, slope_high = slope_bounds(
            rate, w_left[0], w_right[1], d_left[0], d_right[1]
        )
        if slope_low >= 0:
            lower = deficit_bounds(rate, *profile(left))[0]
        elif slope_high <= 0:
            lower = deficit_bounds(rate, *profile(right))[0]
        else:
            radius = max(w_middle[1] - w_left[0], w_right[1] - w_middle[0])
            lower = deficit_bounds(rate, w_middle, d_middle, ell_middle)[0]
            lower -= radius * max(-slope_low, slope_high)
        if lower > 0:
            checked += 1
            continue
        assert depth < 30, (left, right)
        pending.extend(((left, middle, depth + 1), (middle, right, depth + 1)))
    return checked


def certify_strict_convexity(lower_rate, upper_rate, y_left, y_right):
    """The unique minimizing profile is in a region of F'' > 0."""
    t_low, t_high = lower_rate - 1, upper_rate - 1
    # The candidate w window was computed at the upper rate.
    w_left = imbalance_bounds(y_left)[0][0] / t_high
    w_right = imbalance_bounds(y_right)[0][1] / t_high
    # Enclose the corresponding y coordinates over the entire rate bracket.
    a, b = Fraction("4.64"), Fraction("4.67")
    assert imbalance_bounds(a)[0][1] < t_low * w_left
    assert imbalance_bounds(b)[0][0] > t_high * w_right

    log_a_lower = log_bounds(a)[0]
    log_b_upper = log_bounds(b)[1]
    denominator = (1 + a)**2 * ((1 + 1 / b**2) * log_a_lower - 1 + 1 / b**2)
    assert denominator > 0
    d_over_g = 2 * log_b_upper**3 / denominator
    curvature_lower = (
        1 / w_right**2 - t_high / w_left
        + lower_rate / (w_right + 2) - t_high**2 * d_over_g
    )
    assert curvature_lower > 0


def main():
    lower_rate = Fraction("1.9893057946")
    upper_rate = Fraction("1.9893057947")
    one, hundred = Fraction(1), Fraction(100)
    checked = certify_positive(lower_rate, [(one, hundred)])
    w = Fraction("1.45952158")
    y = Fraction("4.65765746")
    _, d, ell = imbalance_bounds(y)
    assert deficit_bounds(upper_rate, (w, w), d, ell)[1] < 0
    print(f"Certified strict lower bound on {checked} intervals and the tail")
    print("Certified 1.9893057946 < 4*rho_0(4,2) < 1.9893057947")

    left, right = Fraction("4.65"), Fraction("4.66")
    outside_checks = certify_positive(upper_rate, [(one, left), (right, hundred)])
    certify_strict_convexity(lower_rate, upper_rate, left, right)
    print(f"Certified uniqueness using strict positivity on {outside_checks} intervals"
          " and positive second derivative in the remaining window")


if __name__ == "__main__":
    main()
