#!/usr/bin/env python3
"""Check the Bernoulli endpoint bounds with outward integer and rational arithmetic."""

from dataclasses import dataclass
from fractions import Fraction
from math import comb, factorial, isqrt


SCALE = 10**80


def ceil_div(a, b):
    return -((-a) // b)


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    @classmethod
    def point(cls, value):
        value = Fraction(value)
        lhs = value.numerator * SCALE
        return cls(lhs // value.denominator, ceil_div(lhs, value.denominator))

    def __add__(self, other):
        other = as_interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-as_interval(other))

    def __rsub__(self, other):
        return as_interval(other) - self

    def __mul__(self, other):
        other = as_interval(other)
        products = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(products) // SCALE, ceil_div(max(products), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, Interval):
            other = Fraction(other)
            assert other > 0
            return Interval(
                self.lo * other.denominator // other.numerator,
                ceil_div(self.hi * other.denominator, other.numerator),
            )
        assert other.lo > 0
        inverse = Interval(SCALE**2 // other.hi, ceil_div(SCALE**2, other.lo))
        return self * inverse

    def sqrt(self):
        assert self.lo >= 0
        lower = isqrt(self.lo * SCALE)
        upper = isqrt(self.hi * SCALE) + 1
        return Interval(lower, upper)

    def above(self, value):
        return self.lo > Interval.point(value).hi

    def below(self, value):
        return self.hi < Interval.point(value).lo


def as_interval(value):
    if isinstance(value, Interval):
        return value
    return Interval.point(value)


def exp_endpoint(x):
    value = Interval(x, x)
    squares = 0
    while max(abs(value.lo), abs(value.hi)) > SCALE:
        value = value / 2
        squares += 1
    term = total = Interval.point(1)
    for order in range(1, 65):
        term = term * value / order
        total += term
    # On [-1,1], the Taylor remainder is at most e/65! < 1/SCALE.
    result = Interval(total.lo - 1, total.hi + 1)
    for _ in range(squares):
        result = result * result
    return result


def exp(value):
    value = as_interval(value)
    return Interval(exp_endpoint(value.lo).lo, exp_endpoint(value.hi).hi)


def twice_atanh(value):
    assert value.lo >= 0 and 3 * value.hi <= SCALE + 2
    power = value
    square = value * value
    total = Interval.point(0)
    for order in range(96):
        total += 2 * power / (2 * order + 1)
        power *= square
    # For z <= 1/3 the omitted sum is less than 1/SCALE.
    return Interval(total.lo, total.hi + 1)


LOG_TWO = twice_atanh(Interval.point(Fraction(1, 3)))


def log_endpoint(x):
    assert x > 0
    value = Fraction(x, SCALE)
    exponent = 0
    while value < 1:
        value *= 2
        exponent -= 1
    while value >= 2:
        value /= 2
        exponent += 1
    atanh_arg = Interval.point((value - 1) / (value + 1))
    return twice_atanh(atanh_arg) + exponent * LOG_TWO


def log(value):
    value = as_interval(value)
    return Interval(log_endpoint(value.lo).lo, log_endpoint(value.hi).hi)


def atan_reciprocal(denominator):
    total = sum(
        (Fraction((-1)**j, (2 * j + 1) * denominator**(2 * j + 1)) for j in range(70)),
        Fraction(0),
    )
    next_term = Fraction(1, 141 * denominator**141)
    return Interval(Interval.point(total).lo, Interval.point(total + next_term).hi)


PI = 16 * atan_reciprocal(5) - 4 * atan_reciprocal(239)
BETA = exp(Fraction(-1, 2)) / Interval.point(2).sqrt()
C = BETA / PI.sqrt()


def endpoint_reference(max_count):
    harmonic = [Interval.point(0)]
    for j in range(1, 4097):
        harmonic.append(harmonic[-1] + Interval.point(Fraction(1, j)))
    m = 4096
    gamma_upper = harmonic[m] - log(m) - Fraction(1, 2 * m) + Fraction(1, 12 * m**2)
    gamma_upper -= Fraction(1, 120 * m**4)
    gamma_upper += Fraction(1, 252 * m**6)
    gamma_lower = gamma_upper - Fraction(1, 240 * m**8)
    gamma = Interval(gamma_lower.lo, gamma_upper.hi)
    d = [Interval.point(1)]
    q = [BETA]
    for j in range(1, max_count + 1):
        d.append(exp(j * (harmonic[j - 1] - 1 - gamma)) / factorial(j))
        q.append(q[-1] * Fraction(2 * j - 1, 2 * j))
    return gamma, d, q


DUAL = tuple(Fraction(value) for value in (
    '0', '-.469366669', '.0396388470', '.117813641', '.0229118864',
    '-.0516555737', '-.0385944861', '.00666025890', '.0284644714',
    '.0188815751', '-.00265504120', '-.0155937916', '-.0132106701',
    '-.00215402990', '.00738768590', '.00972128580', '.00541427420',
    '-.00119220200', '-.00561932570', '-.00582767580', '-.00268949040',
    '.00129874870', '.00380012360', '.00380413380', '.00180463380',
    '-.00078678080', '-.00252583490', '-.00265570470', '-.00136292290',
    '.00046561210', '.00178064430', '.00190949320', '.00086671640',
    '-.00065930950', '-.00161529770', '-.00106766340', '.00131882010',
))

LOCATIONS = tuple(Fraction(value) for value in (
    '0', '2.442340', '7.249622', '13.544414', '20.915462', '28.614741', '34.480057',
))
WEIGHTS = tuple(Fraction(value) for value in (
    '.947824', '.595908', '.502803', '.452675', '.408283', '.330535', '.158584',
))
CUTOFF = 36
MAX_COUNT = 256


def shift(coefficients, origin):
    return [
        sum(c * comb(j, i) * origin**(j - i)
            for j, c in enumerate(coefficients) if j >= i)
        for i in range(len(coefficients))
    ]


def bernstein(coefficients, width):
    degree = len(coefficients) - 1
    return [
        sum(coefficients[j] * width**j * Fraction(comb(i, j), comb(degree, j))
            for j in range(i + 1))
        for i in range(degree + 1)
    ]


def positive_bernstein(coefficients, remaining_depth):
    if min(coefficients) >= 0:
        return 1
    assert remaining_depth > 0
    left, right = [coefficients[0]], [coefficients[-1]]
    while len(coefficients) > 1:
        coefficients = [(a + b) / 2 for a, b in zip(coefficients, coefficients[1:])]
        left.append(coefficients[0])
        right.append(coefficients[-1])
    return (
        positive_bernstein(left, remaining_depth - 1)
        + positive_bernstein(right[::-1], remaining_depth - 1)
    )


def dual_polynomials():
    order = 12
    denominator = [Fraction(comb(order, j), factorial(j)) for j in range(order + 1)]
    numerator = [
        sum((-1)**(j - 1 - k) * denominator[j] * factorial(j - 1 - k)
            for j in range(k + 1, order + 1))
        for k in range(order)
    ]
    polynomial = [Fraction(0)] * (len(DUAL) - 1 + order)
    assert DUAL[0] == 0
    for s, f in enumerate(DUAL[1:], 1):
        for j, coefficient in enumerate(denominator):
            polynomial[s - 1 + j] += f * coefficient / factorial(s)
    for j, coefficient in enumerate(numerator):
        polynomial[j] += coefficient
    return numerator, denominator, polynomial


def check_dual(d):
    _, _, polynomial = dual_polynomials()
    width = 70
    assert min(shift(polynomial, width)) > 0
    cells = positive_bernstein(bernstein(polynomial, width), 28)
    objective = sum(d[s] * (1 - exp(f)) for s, f in enumerate(DUAL))
    assert objective.above('0.0576328')
    return objective, cells


def exp_integral(x, gamma):
    assert 0 < x <= CUTOFF
    term = Interval.point(1)
    total = -gamma - log(x)
    for j in range(1, 241):
        term = -term * x / j
        total -= term / j
    remainder = Interval.point(x**241 / factorial(241) / 241)
    return Interval(total.lo, (total + remainder).hi)


def half_gamma(x):
    term = Interval.point(1)
    partial = term
    for j in range(1, 241):
        term = -term * x / j
        partial += term / (2 * j + 1)
    scale = 2 * Interval.point(x).sqrt()
    result = PI.sqrt() - scale * partial
    remainder = scale * Interval.point(Fraction(x**241, factorial(241) * 483))
    return Interval(result.lo, (result + remainder).hi)


def check_primal(gamma, d):
    assert max(LOCATIONS) < CUTOFF and min(WEIGHTS) > 0
    tail = C * half_gamma(CUTOFF)
    step = C * Interval.point(CUTOFF).sqrt() * exp(-CUTOFF)
    penalty = Fraction(2, 3) * (
        tail / 2 + step - C * (CUTOFF * isqrt(CUTOFF)) * exp_integral(Fraction(CUTOFF), gamma)
    )
    for x, w in zip(LOCATIONS[1:], WEIGHTS[1:]):
        penalty += w * x * exp_integral(x, gamma)
    atoms = [w * exp(-x) for x, w in zip(LOCATIONS, WEIGHTS)]
    total = penalty
    for s in range(MAX_COUNT + 1):
        output = tail + sum(atoms)
        total += output * log(output / d[s]) - output + d[s]
        tail = (tail * (s + Fraction(1, 2)) + step) / (s + 1)
        step = step * Fraction(CUTOFF, s + 1)
        atoms = [a * x / (s + 1) for a, x in zip(atoms, LOCATIONS)]
    # For s > MAX_COUNT, the compact perturbation changes q_s by at most c_s/(1000s).
    mass_bound = sum(WEIGHTS) + 2 * isqrt(CUTOFF) * Fraction(1, 4)
    start = MAX_COUNT + 1
    assert C.above(Fraction(1, 5)) and C.below(Fraction(1, 4))
    assert mass_bound * CUTOFF**start * start**2 * 5000 < factorial(start)
    assert Fraction(CUTOFF * (start + 1), start**2) < 1
    assert Fraction(1, 24) + Fraction(1, 32 * start) + Fraction(1, 1000) < Fraction(1, 22)
    tail_bound = Fraction(6, 5 * 22**2) * C * Fraction(2, 3 * MAX_COUNT * isqrt(MAX_COUNT))
    upper = total + tail_bound
    assert upper.below('0.0576367')
    return upper


def check_capacity_coefficient(d, q, lower, upper):
    # Integral upper and lower bounds for the leading s^(-3/2) tail.
    n = MAX_COUNT
    sum_lower = Interval.point(2) / Interval.point(n + 1).sqrt()
    sum_upper = Interval.point(Fraction(2, isqrt(n)))
    remainder = C * Fraction(1, 48 * n * isqrt(n))
    partial = sum(a - b for a, b in zip(d, q))
    m_lo = partial - C * sum_upper / 24 - remainder
    m_hi = partial - C * sum_lower / 24 + remainder
    capacity_scale = (PI / (2 * exp(1))).sqrt()
    coefficient_lower = 2 * (m_lo - upper) / capacity_scale
    coefficient_upper = 2 * (m_hi - lower) / capacity_scale
    print('coefficient bracket:', coefficient_lower.lo / SCALE, coefficient_upper.hi / SCALE)
    assert coefficient_lower.above('1.289103')
    assert coefficient_upper.below('1.289127')


def box(left, right):
    return Interval(Interval.point(left).lo, Interval.point(right).hi)


def polynomial_value(coefficients, x):
    value = Interval.point(0)
    for c in reversed(coefficients):
        value = value * x + c
    return value


def check_first_atom(gamma, d):
    gap = Fraction(39, 10**7)
    error_tail = Fraction(1, 10**16)
    assert Fraction(3 * 39**2, 36 * 38**2) < Fraction(1, 2)
    assert Fraction(40 * 38**2 * 3**35, factorial(35)) < error_tail
    b = [d[s] * exp(f) for s, f in enumerate(DUAL)]
    for bs in b[1:]:
        assert (bs * Fraction(49, 50) / 5000).above(gap)
    log_error = [
        (Interval.point(Fraction(100, 49) * gap) / bs).sqrt() for bs in b[1:]
    ]
    a1_lower = b[1] * exp(-log_error[0])
    a1_upper = b[1] * exp(log_error[0])
    a2_upper = b[2] * exp(log_error[1])
    a5_upper = b[5] * exp(log_error[4])
    assert a1_lower.above('0.128') and a1_upper.below('0.131')
    assert a2_upper.below('0.166') and a5_upper.below('0.101')
    assert a1_lower.above(Fraction(1, 25) + Fraction(1, 20) + Fraction(2, 10) * Fraction('0.166'))

    numerator, denominator, polynomial = dual_polynomials()

    def error(values):
        norm_squared = Interval.point(0)
        for value, bs in zip(values[1:], b[1:]):
            absolute_upper = Interval(max(abs(value.lo), abs(value.hi)),
                                      max(abs(value.lo), abs(value.hi)))
            norm_squared += absolute_upper * absolute_upper / bs
        return (norm_squared * Fraction(100, 49) * gap).sqrt() + error_tail

    # Divide the slack by k_1(x) and use the polynomial lower bound at small x.
    ratio_coefficients = [f / factorial(s) for s, f in enumerate(DUAL) if s]
    for j in range(760):
        x = box(Fraction(j, 400), Fraction(j + 1, 400))
        power = Interval.point(1)
        weights = [Interval.point(0)]
        for s in range(1, len(DUAL)):
            weights.append(power / factorial(s))
            power *= x
        lower = (polynomial_value(numerator, x) / polynomial_value(denominator, x)
                 + polynomial_value(ratio_coefficients, x))
        assert (lower - error(weights)).above(0), j

    def derivatives(x, degree):
        p = [Interval.point(0), Interval.point(0), exp(-x)]
        for s in range(1, len(DUAL)):
            p.append(p[-1] * x / s)
        if degree == 1:
            return [p[s + 1] - p[s + 2] for s in range(len(DUAL))]
        return [p[s] - 2 * p[s + 1] + p[s + 2] for s in range(len(DUAL))]

    for j in range(1900, 2570):
        x = box(Fraction(j, 1000), Fraction(j + 1, 1000))
        weights = derivatives(x, 2)
        center = exp(-x) * (1 - Interval.point(1) / x) + sum(
            f * k for f, k in zip(DUAL, weights)
        )
        assert (center - error(weights)).above(0), j

    left, right = Fraction('2.35'), Fraction('2.57')
    for x, sign in ((left, -1), (right, 1)):
        weights = derivatives(Interval.point(x), 1)
        center = exp_integral(x, gamma) - exp(-x) + sum(f * k for f, k in zip(DUAL, weights))
        assert (sign * center - error(weights)).above(0)

    # A positive slack elsewhere and the fifth output mass force an atom in the interval.
    separation = Fraction(1, 4000)
    for j, coefficient in enumerate(denominator):
        polynomial[j] -= separation * coefficient
    cells = 0
    for lo, hi in ((Fraction(0), left), (right, Fraction(5))):
        cells += positive_bernstein(bernstein(shift(polynomial, lo), hi - lo), 28)
    assert (4000 * Interval.point(gap) + Fraction(120, 625) * a5_upper - a1_lower).below(0)
    # From a_0=1, Jensen on the x e^(-x)-weighted law gives the upper mass bound.
    assert (1 - a1_upper / left).above('0.944')
    assert (1 - a1_lower * a1_lower / (2 * a2_upper)).below('0.951')
    print('first atom separation cells:', cells, 'sign and curvature intervals:', 760 + 670 + 2)


def main():
    gamma, d, q = endpoint_reference(MAX_COUNT)
    lower, cells = check_dual(d)
    upper = check_primal(gamma, d)
    print('dual Bernstein cells:', cells)
    print('B bracket:', lower.lo / SCALE, upper.hi / SCALE)
    check_capacity_coefficient(d, q, lower, upper)
    check_first_atom(gamma, d)


if __name__ == '__main__':
    main()
