"""Check the rational comparisons for the Gaussian phase at q*rho >= 5."""

from fractions import Fraction as F
from math import factorial


def arctan_bounds(inverse: int, pairs: int) -> tuple[F, F]:
    """Enclose arctan(1/inverse) by consecutive alternating partial sums."""
    terms = 2 * pairs
    lower = sum(
        (F((-1) ** k, (2 * k + 1) * inverse ** (2 * k + 1)) for k in range(terms)),
        F(0),
    )
    return lower, lower + F(1, (2 * terms + 1) * inverse ** (2 * terms + 1))


def main() -> None:
    atan5_lower, atan5_upper = arctan_bounds(5, 4)
    atan239_lower, atan239_upper = arctan_bounds(239, 2)
    pi_lower = 16 * atan5_lower - 4 * atan239_upper
    pi_upper = 16 * atan5_upper - 4 * atan239_lower
    assert F(25, 8) < pi_lower < pi_upper < F(22, 7)
    assert F(79, 100) ** 2 * pi_upper < 2 < F(4, 5) ** 2 * pi_lower
    assert pi_upper**2 < 10

    weight_cutoff = F(3, 5)
    fourth_moment_constant = F(7, 10)
    assert F(1, 2) < 4 * fourth_moment_constant * weight_cutoff**3
    large_weight_bound = 3 * weight_cutoff / 4 + 1 / (4 * weight_cutoff)
    assert large_weight_bound - fourth_moment_constant * weight_cutoff**4 < F(79, 100)
    assert pi_lower / (2 * weight_cutoff) > F(13, 5)
    exp_argument = F(169, 50)
    assert sum(exp_argument**k / factorial(k) for k in range(9)) > 25
    assert 2 * F(16, 25) ** 5 * F(13, 5) / 25 < F(3, 125)
    assert F(25, 128) + F(3, 125) + F(12, 25) < fourth_moment_constant

    assert F(39, 128) * pi_upper < 1
    mu_lower = F(79, 100)
    sqrt2_lower, sqrt2_upper = F(1414, 1000), F(1415, 1000)
    assert sqrt2_lower**2 < 2 < sqrt2_upper**2
    assert mu_lower * (4 - sqrt2_lower) / 7 < F(3, 8)
    root_lower = F(611, 1000)
    root_upper = F(612, 1000)
    assert root_lower < mu_lower * (4 + sqrt2_lower) / 7
    assert mu_lower * (4 + sqrt2_upper) / 7 < root_upper
    for left, right in [(F(3, 8), F(3, 8)), (root_lower, root_upper)]:
        assert left * ((mu_lower - right) ** 2 / 2 + left**2 / 12) > F(1, 35)
    assert F(25, 35) > fourth_moment_constant
    assert F(7, 10) ** 3 * 25 / 12 > fourth_moment_constant
    print("Gaussian phase scalar comparisons passed using exact rational arithmetic.")


if __name__ == "__main__":
    main()
