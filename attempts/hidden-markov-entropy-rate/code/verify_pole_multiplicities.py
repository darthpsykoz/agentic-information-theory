"""Check all-leading-pole formulas and the Bessel coefficients with exact arithmetic."""

from fractions import Fraction
from math import factorial

from referee_poles_exact import RF, ZERO, ONE, cyclo, d_elem, kernel_coeffs, pdivmod

POLE_ORDER = 16
BESSEL_ORDER = 256


def entropy_coefficients(max_order):
    """Use the referee's literal bivariate kernel and cyclotomic arithmetic."""
    height = max_order // 2
    diagonal = [None] + [d_elem(i) for i in range(1, height + 1)]
    kernels = [None] + [kernel_coeffs(i, max_order) for i in range(1, height + 1)]
    moments = [[ZERO] * (max_order + 1) for _ in range(height + 1)]
    moments[0][0] = ONE
    for degree in range(1, max_order):
        for i in range(1, min(height, degree, max_order - degree) + 1):
            coefficient = ZERO
            for (j, order), weight in kernels[i].items():
                if j <= height and 1 <= order <= degree and weight:
                    coefficient += moments[j][degree - order].scale(weight)
            moments[i][degree] = diagonal[i] * coefficient

    coefficients = [ZERO] * (max_order + 1)
    for k in range(2, max_order + 1):
        for i in range(1, k // 2 + 1):
            coefficients[k] += moments[i][k - i].scale(Fraction(1, 2 * i * (2 * i - 1)))
    return coefficients


def moment_coefficients(max_order):
    """Return the formal coefficients of the stationary second moment."""
    column = [0, 1, 0]
    coefficients = [0, 1]
    for _ in range(1, max_order):
        column.append(0)
        column = [0] + [
            (2 * i - 1) * (column[i - 1] - 2 * column[i] + column[i + 1])
            for i in range(1, len(column) - 1)
        ] + [0]
        coefficients.append(column[1])
    return coefficients


def cumulants(count):
    """Compute even cumulants by solving (tanh z)' = 1 - (tanh z)^2."""
    tanh = [Fraction(1)]
    for i in range(1, count):
        tanh.append(-sum(tanh[j] * tanh[i - 1 - j] for j in range(i)) / (2 * i + 1))
    return [None] + [coefficient * factorial(2 * i + 1) for i, coefficient in enumerate(tanh)]


def check_poles(moment_series):
    coefficients = entropy_coefficients(POLE_ORDER)
    kappa = cumulants(POLE_ORDER // 2)
    checks = 0
    for k in range(2, POLE_ORDER + 1):
        predicted = {n: k - 2 * n + 1 for n in range(1, k // 2 + 1)}
        coefficient = coefficients[k]
        assert coefficient.den == predicted, (k, coefficient.den, predicted)
        for n, order in predicted.items():
            factor = RF([Fraction(1)] + [Fraction(0)] * (n - 1) + [Fraction(-1)])
            scaled = coefficient
            for _ in range(order):
                scaled *= factor
            assert n not in scaled.den, (k, n)
            if n == 1:
                leading = Fraction(moment_series[k - 1], 2)
            else:
                leading = Fraction(kappa[n] ** 2, 2 * n * (2 * n - 1))
                leading *= (-2 * n * (2 * n - 1)) ** (k - 2 * n)
            assert not pdivmod((scaled + ONE.scale(-leading)).num, cyclo(n))[1], (k, n)
            checks += 1
    return checks


def check_bessel(moment_series):
    half_sum = [Fraction(1)]
    half_difference = [Fraction(0)]
    k0, k1 = Fraction(1), Fraction(1)
    quotient = [Fraction(0)]
    for j in range(1, BESSEL_ORDER + 1):
        k0 *= Fraction(-(2 * j - 1) ** 2, 2 * j)
        k1 *= Fraction(4 - (2 * j - 1) ** 2, 2 * j)
        half_sum.append((k1 + k0) / 2)
        half_difference.append((k1 - k0) / 2)
        quotient.append(half_difference[j] - sum(half_sum[i] * quotient[j - i] for i in range(1, j)))
        assert quotient[j] == moment_series[j], j
    assert quotient[:5] == [0, 1, -2, 7, -38]


if __name__ == "__main__":
    moment_series = moment_coefficients(BESSEL_ORDER)
    pole_checks = check_poles(moment_series)
    check_bessel(moment_series)
    print(f"Passed {POLE_ORDER - 1} exact denominators and {pole_checks} local leading coefficients.")
    print(f"Passed {BESSEL_ORDER} exact Bessel-ratio coefficients against the moment recursion.")
