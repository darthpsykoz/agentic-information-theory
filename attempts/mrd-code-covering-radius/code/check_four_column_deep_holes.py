"""Exact incidence and rank checks for binary four-column Gabidulin codes."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb


def polynomial_product(left, right):
    result = 0
    while right:
        if right & 1:
            result ^= left
        left <<= 1
        right >>= 1
    return result


def polynomial_remainder(value, divisor):
    while value.bit_length() >= divisor.bit_length():
        value ^= divisor << (value.bit_length() - divisor.bit_length())
    return value


def multiply(left, right, modulus):
    return polynomial_remainder(polynomial_product(left, right), modulus)


def power(value, exponent, modulus):
    result = 1
    while exponent:
        if exponent & 1:
            result = multiply(result, value, modulus)
        value = multiply(value, value, modulus)
        exponent >>= 1
    return result


def binary_combination(values, mask):
    result = 0
    for i, value in enumerate(values):
        if mask & (1 << i):
            result ^= value
    return result


def projective_point(coordinates, modulus):
    field_size = 1 << (modulus.bit_length() - 1)
    first = next(coordinate for coordinate in coordinates if coordinate)
    inverse = power(first, field_size - 2, modulus)
    return tuple(multiply(coordinate, inverse, modulus) for coordinate in coordinates)


def intersection_profile(evaluation, modulus):
    points = range(1, 16)
    planes = {tuple(sorted((u, v, u ^ v))) for u, v in combinations(points, 2)}
    normals = []
    for u, v, _ in sorted(planes):
        # The quotient representative has first coordinate zero.
        left = binary_combination(evaluation, u)
        right = binary_combination(evaluation, v)
        normal = tuple(
            (left if v & (1 << i) else 0) ^ (right if u & (1 << i) else 0)
            for i in range(1, 4)
        )
        normals.append(projective_point(normal, modulus))
    assert len(set(normals)) == 35
    pair_counts = Counter()
    for left, right in combinations(normals, 2):
        cross_product = tuple(
            multiply(left[j], right[k], modulus) ^ multiply(left[k], right[j], modulus)
            for j, k in ((1, 2), (2, 0), (0, 1))
        )
        pair_counts[projective_point(cross_product, modulus)] += 1
    multiplicity = {comb(j, 2): j for j in (2, 3, 5, 7)}
    return Counter(multiplicity[count] for count in pair_counts.values())


def hyperbolic_relations(evaluation, modulus):
    monomials = list(combinations_with_replacement(range(4), 2))
    products = [multiply(evaluation[i], evaluation[j], modulus) for i, j in monomials]
    evaluation_masks = [
        sum(
            1 << position
            for position, (i, j) in enumerate(monomials)
            if vector & (1 << i) and vector & (1 << j)
        )
        for vector in range(16)
    ]
    opposite_pairs = [
        (monomials.index(first), monomials.index(second))
        for first, second in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
    ]
    count = 0
    for form in range(1 << len(monomials)):
        if binary_combination(products, form) != 0:
            continue
        pfaffian = sum(bool(form & (1 << i)) and bool(form & (1 << j))
                       for i, j in opposite_pairs) % 2
        zeros = sum((form & values).bit_count() % 2 == 0 for values in evaluation_masks)
        count += pfaffian == 1 and zeros == 10
    return count


def binary_rank(columns):
    pivots = {}
    for column in columns:
        while column:
            pivot = column.bit_length()
            if pivot not in pivots:
                pivots[pivot] = column
                break
            column ^= pivots[pivot]
    return len(pivots)


def count_deep_hole_cosets(evaluation, modulus):
    field_size = 1 << (modulus.bit_length() - 1)
    codewords = [
        tuple(multiply(scalar, coord, modulus) for coord in evaluation)
        for scalar in range(field_size)
    ]
    count = 0
    for a, b, c in product(range(field_size), repeat=3):
        count += all(
            binary_rank((u, a ^ v, b ^ w, c ^ x)) >= 3 for u, v, w, x in codewords
        )
    return count


def main():
    cases = (
        (0b10011, (1, 2, 4, 8), {2: 150, 3: 40, 5: 1, 7: 15}, 25, True),
        (0b100101, (1, 2, 4, 8), {2: 220, 3: 20, 7: 15}, 10, True),
        (0b10000011, (1, 2, 4, 16), {2: 280, 7: 15}, 0, False),
        (0b110000111, (1, 2, 4, 16), {2: 280, 7: 15}, 0, False),
        (0b1000010001, (1, 2, 4, 8), {2: 256, 3: 8, 7: 15}, 4, False),
        (0b1000010001, (1, 2, 4, 16), {2: 280, 7: 15}, 0, False),
    )
    for modulus, evaluation, expected_profile, expected_h, check_all_cosets in cases:
        degree = modulus.bit_length() - 1
        field_size = 1 << degree
        # Any reducible polynomial has a monic factor of degree at most half.
        assert all(polynomial_remainder(modulus, d)
                   for d in range(2, 1 << (degree // 2 + 1)))
        space = {binary_combination(evaluation, mask) for mask in range(16)}
        assert len(space) == 16 and evaluation[0] == 1
        profile = intersection_profile(evaluation, modulus)
        assert profile == expected_profile
        assert sum(comb(j, 2) * count for j, count in profile.items()) == comb(35, 2)
        h = hyperbolic_relations(evaluation, modulus)
        assert h == expected_h
        e = any(alpha not in (0, 1) and power(alpha, 3, modulus) == 1
                and all(multiply(alpha, element, modulus) in space for element in space)
                for alpha in space)
        assert profile[5] == e
        excess = sum((j - 1) * count for j, count in profile.items())
        assert excess == 370 - 2 * h + 4 * e
        projective_holes = field_size**2 + field_size + 1 - 35 * (field_size + 1) + excess
        if check_all_cosets:
            cosets = count_deep_hole_cosets(evaluation, modulus)
            assert cosets == (field_size - 1) * projective_holes
            print(f"  Direct rank check: {cosets} of {field_size**3} cosets", flush=True)
        print(f"m={degree}, basis={evaluation}, h={h}, excess={excess}, "
              f"projective complement={projective_holes}")
    field_size = 32
    lower_numerator = field_size**3 - 35 * field_size**2 + 202 * field_size - 168
    assert lower_numerator == 8 * 403


if __name__ == "__main__":
    main()
