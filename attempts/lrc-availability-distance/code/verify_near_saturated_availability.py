"""Exact finite checks for the near-saturated locality-two attempt."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import ceil, prod
from operator import xor


def binary_field_multiplication(size, modulus):
    def multiply(left, right):
        result = 0
        while right:
            if right & 1:
                result ^= left
            right >>= 1
            left <<= 1
            if left & size:
                left ^= modulus
        return result

    return multiply


def ternary_add(left, right):
    return (left + right) % 3 + 3 * ((left // 3 + right // 3) % 3)


def ternary_multiply(left, right):
    a, b = left % 3, left // 3
    c, d = right % 3, right // 3
    return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)


def minimum_evaluation_weight(columns, size, add, multiply):
    dimension = len(columns[0])
    scaled_rows = [
        [tuple(multiply(a, x) for x in row) for a in range(size)]
        for row in zip(*columns)
    ]
    partial_evaluations = {(0,) * len(columns)}
    for scaled_row in scaled_rows:
        next_evaluations = {
            tuple(map(add, existing, term))
            for existing, term in product(partial_evaluations, scaled_row)
        }
        assert len(next_evaluations) == size * len(partial_evaluations)
        partial_evaluations = next_evaluations
    return min(sum(value != 0 for value in word) for word in partial_evaluations if any(word))


def verify_repairs(columns, partner, coefficient_pairs, add, multiply):
    for point, target in columns.items():
        used = set()
        repairs = 0
        for helper in columns:
            other = partner(point, helper)
            if helper == point or other not in columns or helper >= other:
                continue
            assert other != point and helper not in used and other not in used
            left, right = columns[helper], columns[other]
            assert any(
                all(add(multiply(a, y), multiply(b, z)) == x for x, y, z in zip(target, left, right))
                for a, b in coefficient_pairs
            )
            used.update((helper, other))
            repairs += 1
        assert repairs == (len(columns) - 1) // 2


def verify_linearized_codes():
    cases = 0
    for degree, modulus, max_dimension in ((3, 0b1011, 3), (4, 0b10011, 4), (5, 0b100101, 3)):
        size = 2**degree
        multiply = binary_field_multiplication(size, modulus)
        for punctured in (False, True):
            for dimension in range(2, max_dimension + 1):
                columns = {}
                for point in range(1 + punctured, size):
                    powers = [point]
                    for _ in range(1, dimension):
                        powers.append(multiply(powers[-1], powers[-1]))
                    columns[point] = tuple(powers)
                verify_repairs(columns, xor, [(1, 1)], xor, multiply)
                distance = minimum_evaluation_weight(tuple(columns.values()), size, xor, multiply)
                assert distance == len(columns) - 2 ** (dimension - 1) + 1
                cases += 1
    return cases


def ternary_partner(point, helper):
    total = ternary_add(point, helper)
    return (-total % 3) + 3 * (-(total // 3) % 3)


def verify_cubic_codes():
    for punctured in (False, True):
        columns = {
            x: (1, x, ternary_multiply(x, ternary_multiply(x, x)))
            for x in range(punctured, 9)
        }
        coefficient_pairs = [(a, ternary_add(1, ternary_multiply(2, a))) for a in range(9)]
        verify_repairs(columns, ternary_partner, coefficient_pairs, ternary_add, ternary_multiply)
        distance = minimum_evaluation_weight(tuple(columns.values()), 9, ternary_add, ternary_multiply)
        assert distance == len(columns) - 3


def verify_binary_point_sets():
    checked = 0
    equality_lengths = set()
    for length in range(5, 16):
        availability = (length - 1) // 2
        for columns in combinations(range(1, 16), length):
            points = set(columns)
            if any(sum((x ^ y) in points for y in columns) < 2 * availability for x in points):
                continue
            distance = min(sum((x & row).bit_count() % 2 for x in points) for row in range(1, 16))
            if distance == 0:
                continue
            assert distance <= length - 7
            if length % 2 and ((length + 1) & length):
                assert distance <= length - 9
            if distance == length - 7:
                equality_lengths.add(length)
            checked += 1
    assert equality_lengths == {14, 15}
    return checked, sorted(equality_lengths)


def verify_binary_multisets():
    checked = 0
    for length in range(5, 10):
        availability = (length - 1) // 2
        for columns in combinations_with_replacement(range(8), length):
            counts = Counter(columns)
            if len(counts) == length and 0 not in counts:
                continue
            distance = min(sum((x & row).bit_count() % 2 for x in columns) for row in range(1, 8))
            if not distance:
                continue
            repairs = [
                counts[x] - 1 + sum(
                    min(counts[y], counts[x ^ y]) for y in range(1, 8) if y < (x ^ y)
                )
                for x in counts if x
            ]
            if min(repairs) < availability:
                continue
            assert distance <= length - (5 if length % 2 else 4)
            checked += 1
    assert checked > 0
    return checked


def verify_benchmarks():
    n, k, t = 63, 5, 31
    floor_sum = sum((k - 1) // 2**j for j in range(t + 1))
    rate = prod(Fraction(2 * j, 2 * j + 1) for j in range(1, t + 1))
    dual_rank = ceil(n * (1 - rate))
    support = n
    balaji_bounds = []
    for i in range(dual_rank, 0, -1):
        shortened_dimension = k + i - support
        if shortened_dimension > 0:
            shortening_sum = sum((shortened_dimension - 1) // 2**j for j in range(1, t + 1))
            balaji_bounds.append(n - k - i + 1 - shortening_sum)
        support = min(support, support - ceil(Fraction(2 * support, i)) + 3)
    assert n - k - ceil(Fraction(t * (k - 1) + 1, t + 1)) + 2 == 56
    assert n - floor_sum == n - 2 * k + 3 == min(balaji_bounds) == 56
    assert n - 2 ** (k - 1) + 1 == 48


if __name__ == "__main__":
    print(f"Verified {verify_linearized_codes()} characteristic-two evaluation codes")
    verify_cubic_codes()
    print("Verified both characteristic-three cubic evaluation codes over F_9")
    checked, lengths = verify_binary_point_sets()
    print(f"Verified {checked} qualifying binary rank-four point sets, equality lengths {lengths}")
    print(f"Verified {verify_binary_multisets()} qualifying binary rank-three multisets")
    verify_benchmarks()
    print("Verified the four distance benchmark calculations")
