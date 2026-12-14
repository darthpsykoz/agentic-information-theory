"""Certify the finite binary example using exact rational arithmetic."""

from fractions import Fraction as F


def log_near_one(x):
    """Enclose log(x) for 1 <= x <= 2 with 24 terms of the atanh series."""
    assert 1 <= x <= 2
    y = (x - 1) / (x + 1)
    total = F(0)
    power = y
    for j in range(24):
        total += 2 * power / (2 * j + 1)
        power *= y**2
    return total, total + 2 * power / (49 * (1 - y**2))


LOG2_LO, LOG2_HI = log_near_one(F(2))


def log_interval(x):
    """Enclose log(x) by binary reduction and outward endpoint selection."""
    assert x > 0
    if x < 1:
        lo, hi = log_interval(1 / x)
        return -hi, -lo

    shift = 0
    while x > 2:
        x /= 2
        shift += 1
    lo, hi = log_near_one(x)
    return lo + shift * LOG2_LO, hi + shift * LOG2_HI


def main():
    rho = F(32931, 50000)
    assert sum(rho**n for n in (1, 3, 7, 15)) + rho**31 / (1 - rho) < 1
    assert log_interval(1 / rho)[1] < F(6025, 10000) * LOG2_LO

    masses = (F(41, 64), F(18, 64), F(5, 64))
    mean = sum(mass * n for mass, n in zip(masses, (1, 3, 6)))
    entropy_lo = sum(mass * log_interval(1 / mass)[0] for mass in masses)
    x = masses[2] / 64
    y = masses[1] / 8
    loss_hi = x * log_interval(1 + y / x)[1] + y * log_interval(1 + x / y)[1]
    assert entropy_lo - loss_hi > F(6174, 10000) * mean * LOG2_HI

    print("Zero-error capacity < 0.6025 bits per input bit")
    print("Three-length achievable rate > 0.6174 bits per input bit")
    print("Certified difference > 0.0149 bits per input bit")


if __name__ == "__main__":
    main()
