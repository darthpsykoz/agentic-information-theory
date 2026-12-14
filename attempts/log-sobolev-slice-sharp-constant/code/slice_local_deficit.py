#!/usr/bin/env python3
"""Check the balanced-slice perturbation coefficients with exact arithmetic."""

from fractions import Fraction
from itertools import combinations
from math import comb

from octahedral_mlsi import log_bounds


def centered_moments(n, coefficients):
    values = [
        2 * sum(coefficients[i] for i in subset)
        for subset in combinations(range(n), n // 2)
    ]
    return Fraction(sum(u**2 for u in values), len(values)), Fraction(
        sum(u**4 for u in values), len(values)
    )


def check_fourth_order():
    checked = 0
    for n in range(4, 13, 2):
        balanced = [1] * (n // 2) + [-1] * (n // 2)
        directions = [
            balanced,
            [n - 1] + [-1] * (n - 1),
            [1, -1] + [0] * (n - 2),
            list(range(1 - n, n, 2)),
        ]
        curvature_factor = Fraction((n - 1)**2, 4 * n * (n - 2))
        sharp_coefficient = Fraction((n - 6) * (n - 1), 6 * n**2 * (n - 3))
        for coefficients in directions:
            second, fourth = centered_moments(n, coefficients)
            p2 = sum(a**2 for a in coefficients)
            p4 = sum(a**4 for a in coefficients)
            assert second == Fraction(n * p2, n - 1)
            assert fourth == Fraction(
                3 * n * (n - 2) * p2**2 - 2 * n**2 * p4, (n - 1) * (n - 3)
            )
            quartic = fourth / 6 - curvature_factor * (fourth - second**2)
            assert quartic >= sharp_coefficient * second**2
            assert (quartic == sharp_coefficient * second**2) == (coefficients == balanced)
            checked += 1
    return checked


def multiply(left, right):
    """Multiply power series truncated after degree six."""
    return [sum(left[i] * right[d - i] for i in range(d + 1)) for d in range(7)]


def log_and_entropy_series(h):
    log = [Fraction(0)] * 7
    power = [Fraction(1)] + [Fraction(0)] * 6
    for exponent in range(1, 7):
        power = multiply(power, h)
        for degree in range(exponent, 7):
            log[degree] += Fraction((-1)**(exponent - 1), exponent) * power[degree]
    return log, multiply([Fraction(1)] + h[1:], log)


def radial_series(cubic_amplitude):
    multiplicities = [comb(3, j)**2 for j in range(4)]
    densities, logs, entropies = [], [], []
    for u in [-3, -1, 1, 3]:
        v = Fraction(5, 8) * (u**2 - Fraction(9, 5))
        w = u**3 - 5 * u
        h = [Fraction(0), Fraction(u), v, cubic_amplitude * w] + [Fraction(0)] * 3
        log, entropy = log_and_entropy_series(h)
        densities.append(h)
        logs.append(log)
        entropies.append(entropy)
    deficit = [
        -sum(m * entropy[d] for m, entropy in zip(multiplicities, entropies)) / 10
        for d in range(7)
    ]
    for j in range(3):
        density_difference = [x - y for x, y in zip(densities[j], densities[j + 1])]
        log_difference = [x - y for x, y in zip(logs[j], logs[j + 1])]
        edge_energy = multiply(density_difference, log_difference)
        edge_count = multiplicities[j] * (3 - j)**2
        for d in range(7):
            deficit[d] += edge_count * edge_energy[d] / 120
    return deficit


def check_radial_upper_bound():
    weights = [Fraction(w) for w in ("0.015341", "0.029479", "0.062419", "0.157576")]
    multiplicities = [comb(3, j)**2 for j in range(4)]
    normalizer = sum(m * w for m, w in zip(multiplicities, weights)) / 20
    f = [w / normalizer for w in weights]
    rate = Fraction("1.99922159")
    upper_deficit = Fraction(0)
    for j, value in enumerate(f):
        down = j**2 * (value - f[j - 1]) if j > 0 else 0
        up = (3 - j)**2 * (value - f[j + 1]) if j < 3 else 0
        coefficient = (down + up) / 6 - rate * value
        lower_log, upper_log = log_bounds(value)
        upper_deficit += multiplicities[j] * max(
            coefficient * lower_log, coefficient * upper_log
        ) / 20
    assert upper_deficit < 0


def main():
    print(f"Checked second moments, fourth moments and sharp quartic bounds in "
          f"{check_fourth_order()} exact cases")
    for c in [Fraction(-1), Fraction(0), Fraction(1, 3), Fraction(1)]:
        target = Fraction(144, 5) * c**2 - Fraction(96, 5) * c + Fraction(309, 100)
        assert radial_series(c) == [0] * 6 + [target]
    assert radial_series(Fraction(1, 3))[-1] == -Fraction(11, 100)
    assert -Fraction(11, 100) / Fraction(9, 5)**3 == -Fraction(55, 2916)
    print("Checked the six-site sextic polynomial and its minimum")
    check_radial_upper_bound()
    print("Certified 6*rho_0(6,3) < 1.99922159 with outward-rounded rational logs")


if __name__ == "__main__":
    main()
