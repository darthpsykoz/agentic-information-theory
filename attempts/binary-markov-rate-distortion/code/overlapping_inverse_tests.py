"""Exact checks of the finite-block formulas and the 20-letter KL test."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

F = Fraction


def alternating_word(length):
    return sum(1 << (2 * index + 1) for index in range(length // 2))


def transition(p, previous_bit, bit):
    return (1 - p) if bit == previous_bit else p


def source_law(p, length):
    law = {}
    edge_mask = (1 << (length - 1)) - 1
    for word in range(1 << length):
        flips = ((word ^ (word >> 1)) & edge_mask).bit_count()
        law[word] = p**flips * (1 - p)**(length - 1 - flips) / 2
    return law


def inverse_coefficients(d, length):
    z = 1 - 2 * d
    return [((1 - d) / z)**(length - k) * (-d / z)**k for k in range(length + 1)]


def recurrence_mass(p, d, length, word):
    z = 1 - 2 * d
    r_squared = (1 - 2 * p) * d * (1 - d) / z**2
    previous, current = F(1), F(1, 2)
    for index in range(1, length):
        flips = ((word >> index) ^ (word >> (index - 1))) & 1
        if flips:
            previous, current = current, p * current - r_squared * previous
        else:
            previous, current = current, (1 - p) * current + r_squared * previous
    return current


def check_recurrence():
    count = 0
    for p in (F(1, 5), F(1, 4), F(2, 5)):
        for d in (F(1, 100), F(1, 19), F(1, 5)):
            for n in range(1, 7):
                law = source_law(p, n)
                coefficients = inverse_coefficients(d, n)
                for y in law:
                    direct = sum(prob * coefficients[(x ^ y).bit_count()] for x, prob in law.items())
                    assert direct == recurrence_mass(p, d, n, y)
                    count += 1
    print(f"Inverse recurrence agrees with direct inversion on {count} cases.")


def root_bracket(law, test):
    left = F(0)
    right = (1 - F(1, 2**16)) / max(test.values())

    def equation(t):
        return sum(prob * test[x] / (1 - t * test[x]) for x, prob in law.items())

    assert equation(left) < 0 < equation(right)
    for _ in range(42):
        midpoint = (left + right) / 2
        if equation(midpoint) < 0:
            left = midpoint
        else:
            right = midpoint
    assert equation(left) < 0 <= equation(right)
    return left, right


def conditional_inverse_bounds(p, d, n):
    law = source_law(p, n)
    alt = alternating_word(n)
    complement = (1 << n) - 1
    other_alt = alt ^ complement
    coefficients = inverse_coefficients(d, n)
    test = {x: coefficients[(x ^ alt).bit_count()] +
            coefficients[(x ^ other_alt).bit_count()] for x in law}
    left, right = root_bracket(law, test)
    observed = {}
    for x, prob in law.items():
        low, high = sorted((1 - left * test[x], 1 - right * test[x]))
        assert low > 0
        observed[x] = prob / high, prob / low

    bounds = {}
    for y in law:
        lower = upper = F(0)
        for x, (lo, hi) in observed.items():
            coefficient = coefficients[(x ^ y).bit_count()]
            lower += coefficient * (lo if coefficient >= 0 else hi)
            upper += coefficient * (hi if coefficient >= 0 else lo)
        if y in (alt, other_alt):
            assert lower <= 0 <= upper
        else:
            bounds[y] = lower, upper
    return bounds


def check_reduced_support():
    p = F(1, 4)
    examples = ((3, F(1, 10)), (4, F(1, 19)), (5, F(1, 25)),
                (6, F(1, 27)), (7, F(1, 29)))
    count = 0
    for n, d in examples:
        bounds = conditional_inverse_bounds(p, d, n)
        assert all(lower > 0 for lower, _ in bounds.values())
        count += len(bounds)

    bounds = conditional_inverse_bounds(p, F(1, 19), 5)
    negative = [y for y, (_, upper) in bounds.items() if upper < 0]
    assert negative
    print(f"Certified {count} positive nonalternating masses and {len(negative)} "
          "negative masses outside the reduced-support branch.")


def count_law(p, n):
    """Law of the counts of the three four-site window classes."""
    law = {(0, (0, 0, 0)): F(1)}
    alt = alternating_word(4)
    for index in range(n):
        updated = defaultdict(F)
        for (suffix, counts), prob in law.items():
            for bit in (0, 1):
                word = (suffix << 1) | bit
                next_counts = list(counts)
                if index >= 3:
                    mismatches = (word ^ alt).bit_count()
                    next_counts[min(mismatches, 4 - mismatches)] += 1
                factor = F(1, 2) if index == 0 else transition(p, suffix & 1, bit)
                updated[(word & 7, tuple(next_counts))] += prob * factor
        law = updated
    marginal = defaultdict(F)
    for (_, counts), prob in law.items():
        marginal[counts] += prob
    return dict(marginal)


def check_counts():
    classes = [min(k, 4 - k) for k in range(5)]
    alt = alternating_word(4)
    for p in (F(1, 5), F(1, 4), F(2, 5)):
        for n in range(4, 11):
            brute = defaultdict(F)
            for x, prob in source_law(p, n).items():
                counts = [0, 0, 0]
                for start in range(n - 3):
                    window = (x >> start) & 15
                    counts[classes[(window ^ alt).bit_count()]] += 1
                brute[tuple(counts)] += prob
            assert count_law(p, n) == brute
    print("Window counts agree with direct enumeration on 21 block laws.")


@lru_cache(maxsize=None)
def log_unit_interval(value):
    assert 1 <= value <= 2
    ratio = (value - 1) / (value + 1)
    power = ratio
    partial = F(0)
    for index in range(20):
        partial += 2 * power / (2 * index + 1)
        power *= ratio * ratio
    return partial, partial + 2 * power / (41 * (1 - ratio * ratio))


def log_bounds(value):
    assert value > 0
    shifts = 0
    while value < 1:
        value *= 2
        shifts += 1
    while value > 2:
        value /= 2
        shifts -= 1
    low, high = log_unit_interval(value)
    log_two = log_unit_interval(F(2))
    offsets = sorted(-shifts * bound for bound in log_two)
    return low + offsets[0], high + offsets[1]


def certificate():
    p, d, t, n = F(1, 4), F(1, 19), F(23, 500), 20
    coefficients = inverse_coefficients(d, 4)
    values = [coefficients[k] + coefficients[4 - k] for k in range(3)]
    law = count_law(p, n)
    assert sum(law.values()) == 1
    lower = upper = F(0)
    for counts, prob in law.items():
        test = sum(count * value for count, value in zip(counts, values))
        low, high = log_bounds(1 - t * test)
        lower += prob * low / n
        upper += prob * high / n
    assert F("0.00003960") < lower <= upper < F("0.00003961")
    print(f"20-letter test ({len(law)} count classes) in "
          "(0.00003960, 0.00003961) nats per letter.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_recurrence()
    check_reduced_support()
    check_counts()
    certificate()
