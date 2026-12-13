"""Certify the composition and reveal inequalities on 0.678 <= sqrt(p) <= 0.70.

Only the search for auxiliary channel parameters uses floating point. Every
comparison that certifies the result uses exact fractions and enclosing series.
"""

from fractions import Fraction as Q
from functools import cache
from math import ceil, floor, isqrt, log, log1p

TERMS = 20
SCALE = 10**18
FIRST_TANGENT = Q(161, 100)
SECOND_TANGENT = Q(36, 25)


def unit_log_bounds(x):
    """Enclose ln(x) for 1 <= x <= 2 by the atanh series."""
    assert 1 <= x <= 2
    u = (x - 1) / (x + 1)
    square = u * u
    power = u
    partial = Q(0)
    for j in range(TERMS):
        partial += 2 * power / (2 * j + 1)
        power *= square
    remainder = 2 * power / ((2 * TERMS + 1) * (1 - square))
    return Q(floor(partial * SCALE), SCALE), Q(ceil((partial + remainder) * SCALE), SCALE)


LN2_LO, LN2_HI = unit_log_bounds(Q(2))


@cache
def log_bounds(x):
    assert x > 0
    shift = 0
    while x < 1:
        x *= 2
        shift -= 1
    while x > 2:
        x /= 2
        shift += 1
    lo, hi = unit_log_bounds(x)
    lower_shift = min(shift * LN2_LO, shift * LN2_HI)
    upper_shift = max(shift * LN2_LO, shift * LN2_HI)
    return lo + lower_shift, hi + upper_shift


def entropy_bounds(x):
    lo, hi = log_bounds(x)
    complement_lo, complement_hi = log_bounds(1 - x)
    return -x * hi - (1 - x) * complement_hi, -x * lo - (1 - x) * complement_lo


def divergence_upper(x, p):
    return x * log_bounds(x / p)[1] + (1 - x) * log_bounds((1 - x) / (1 - p))[1]


def rate_bounds(z):
    q = z / (1 + z)
    square = q * (1 - q)
    root_floor = isqrt(square.numerator * SCALE**2 // square.denominator)
    root_lo = Q(root_floor, SCALE)
    root_hi = Q(root_floor + 1, SCALE)
    return entropy_bounds(Q(1, 2) - root_hi)[0], entropy_bounds(Q(1, 2) - root_lo)[1]


def exp_negative_bounds(x):
    """Enclose exp(-x) by reciprocating bounds for the positive series."""
    assert 0 < x < 1
    partial = term = Q(1)
    for j in range(1, TERMS + 1):
        term *= x / j
        partial += term
    tail = term * x / (TERMS + 1) / (1 - x / (TERMS + 2))
    return 1 / (partial + tail), 1 / partial


EXP_FIRST_LO, EXP_FIRST_HI = exp_negative_bounds(FIRST_TANGENT / 2)
EXP_SECOND_LO, EXP_SECOND_HI = exp_negative_bounds(SECOND_TANGENT / 2)
A_LO = 1 - EXP_FIRST_HI * EXP_SECOND_HI
A_HI = 1 - EXP_FIRST_LO * EXP_SECOND_LO


def reveal_b_upper(z):
    # The integral defining B increases with z, so use the right endpoint.
    t_hi = -2 * log_bounds(z)[0]
    assert SECOND_TANGENT > t_hi
    assert z > max(EXP_FIRST_HI, EXP_SECOND_HI)
    first_loss = FIRST_TANGENT - 1 - log_bounds(FIRST_TANGENT)[0]
    second_loss = SECOND_TANGENT - 1 - log_bounds(SECOND_TANGENT)[0]
    first_part = first_loss * EXP_SECOND_HI * (z - EXP_FIRST_LO) / (FIRST_TANGENT - t_hi)
    second_part = second_loss * z * (z - EXP_SECOND_LO) / (SECOND_TANGENT - t_hi)
    return first_part + second_part


def suggest_auxiliary(weight, rate_lower):
    # Find a convenient rational erasure probability with strict rate slack.
    # Nothing about this floating-point bisection is used as a certificate.
    def entropy(t):
        return -t * log(t) - (1 - t) * log1p(-t)

    w = float(weight)
    lo, hi = 0.8, 0.95
    for _ in range(34):
        x = (lo + hi) / 2
        if entropy((1 - x) * w) - w * entropy(x) > float(rate_lower) - 1e-6:
            lo = x
        else:
            hi = x
    return Q(ceil(hi * 10**7), 10**7)


def certify_tile(z_lo, z_hi, w0):
    q_lo, q_hi = (z / (1 + z) for z in (z_lo, z_hi))
    s_lo, s_hi = q_lo / 2, q_hi / 2
    rate_lo, rate_hi = rate_bounds(z_hi)[0], rate_bounds(z_lo)[1]
    hq_hi = entropy_bounds(q_hi)[1]
    t_lo = LN2_LO - (1 + z_hi) * hq_hi / 2
    e_lo = LN2_LO - log_bounds(1 + z_hi)[1] - rate_hi
    t_erase_lo = -2 * log_bounds(z_hi)[1]
    x = suggest_auxiliary(w0, rate_lo)
    p_lo = z_lo**2
    assert x > z_hi**2
    assert 1 / w0 - 1 + x > Q(11, 4)
    info_hi = entropy_bounds((1 - x) * w0)[1] - w0 * entropy_bounds(x)[0]
    error_exponent_hi = w0 * divergence_upper(x, p_lo)
    b_hi = reveal_b_upper(z_hi)
    assert w0 > s_hi
    assert A_LO * s_lo**2 > b_hi * (1 - w0)**2
    assert b_hi + 2 * A_HI * s_hi / (1 - w0) < 1
    gain_lo = A_LO * s_lo**2 / (1 - w0) - b_hi * (w0 - s_lo)
    assert gain_lo > 0
    margins = (
        t_lo - rate_hi,
        rate_lo - info_hi,
        e_lo - error_exponent_hi,
        t_erase_lo * gain_lo - (rate_hi - LN2_LO + hq_hi),
    )
    assert margins[0] > 0 and margins[1] > 0, (z_lo, z_hi, "rate")
    assert margins[2] > 0, (z_lo, z_hi, "composition")
    assert margins[3] > 0, (z_lo, z_hi, "reveal")
    return margins


def main():
    # Each integer step is 1/100000 in sqrt(p).
    ranges = ((67800, 68000, Q(691, 2000)), (68000, 70000, Q(683, 2000)))
    minima = [Q(1)] * 4
    tile_count = 0
    for start, end, floor_weight in ranges:
        for k in range(start, end):
            margins = certify_tile(Q(k, 100000), Q(k + 1, 100000), floor_weight)
            minima = [min(a, b) for a, b in zip(minima, margins)]
            tile_count += 1
    lower_bounds = (Q("0.071"), Q("0.0000009"), Q("0.00008"), Q("0.00006"))
    assert all(margin > bound for margin, bound in zip(minima, lower_bounds))
    print(f"Certified {tile_count} closed tiles with exact rational enclosures.")
    print("Lower margins in nats, for display only:", ", ".join(f"{float(m):.8g}" for m in minima))


if __name__ == "__main__":
    main()
