#!/usr/bin/env python3
"""Exact arithmetic checks for the additive-syndrome attempt."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def check_difference_counts(labels, add, subtract, zero):
    short_sums = [zero, *labels]
    short_sums.extend(add(a, b) for a, b in combinations(labels, 2))
    if len(set(short_sums)) != len(short_sums):
        return False

    differences = Counter(subtract(a, b) for a, b in permutations(labels, 2))
    involutive = sum(count for d, count in differences.items() if add(d, d) == zero)
    paths = sum(
        subtract(b, a) == subtract(c, b)
        for a, b, c in permutations(labels, 3)
    )
    n = len(labels)
    energy = sum(count * count for count in differences.values())
    assert paths <= 2 * n
    assert energy == n * (n - 1) + involutive + 2 * paths
    return True


def check_small_groups():
    feasible = 0
    for moduli in [(m,) for m in range(2, 24)] + [(2, 2, 2, 2), (2, 2, 3)]:
        elements = list(product(*(range(m) for m in moduli)))
        zero = elements[0]

        def add(a, b):
            return tuple((x + y) % m for x, y, m in zip(a, b, moduli))

        def subtract(a, b):
            return tuple((x - y) % m for x, y, m in zip(a, b, moduli))

        for n in range(2, 6):
            for labels in combinations(elements[1:], n):
                feasible += check_difference_counts(labels, add, subtract, zero)
    return feasible


def check_small_sumsets():
    triggers = 0
    for m in range(2, 23):
        pairs = [{i, (-i) % m} for i in range(1, m // 2 + 1)]
        for choices in product((False, True), repeat=len(pairs)):
            b = {0}
            for include, pair in zip(choices, pairs):
                if include:
                    b.update(pair)
            twice = {(x + y) % m for x in b for y in b}
            four_times = {(x + y) % m for x in twice for y in twice}
            if len(four_times) < 2 * len(b):
                assert twice == four_times
                triggers += 1
    return triggers


def check_scalar_bound():
    checks = 0
    for n in (40, 41, 64, 100, 200):
        for numerator in range(20, 41):
            mean_real = Fraction(numerator, 40)
            normalized = (n * mean_real**2 - 1) / (n - 1)
            assert ((1 + mean_real) / 2)**n <= normalized**4
            checks += 1
    return checks


def count_fibers(labels, moduli):
    counts = Counter({(0, 0): 1})
    m, p = moduli
    for a, b in labels:
        shifted = {((x + a) % m, (y + b) % p): count for (x, y), count in counts.items()}
        counts.update(shifted)
    return counts


def check_fiber_bounds():
    cases = 0
    for p in (43, 61, 101):
        primitive_root = next(
            g for g in range(2, p) if len({pow(g, i, p) for i in range(p - 1)}) == p - 1
        )
        constructions = [
            ((p, p), [(i, i * i % p) for i in range(1, p)]),
            ((p - 1, p), [(i, (pow(primitive_root, i, p) - 1) % p) for i in range(1, p - 1)]),
        ]
        for (m, p), labels in constructions:
            n = len(labels)
            differences = Counter(
                ((a - c) % m, (b - d) % p)
                for (a, b), (c, d) in permutations(labels, 2)
            )
            assert len(differences) == n * (n - 1)
            counts = count_fibers(labels, (m, p))
            assert sum(counts.values()) == 2**n
            peak = Fraction(max(counts.values()), 2**n)
            assert Fraction(1, m * p) <= peak
            excess = max(0, peak - Fraction(1, n * (n - 1)))
            assert excess**2 <= Fraction(3, 4)**n
            cases += 1

    labels = [(i, i * i % 7) for i in range(1, 7)]
    counts = count_fibers(labels, (7, 7))
    extended = Counter()
    for bits in product((0, 1), repeat=7):
        x = sum(bit * a for bit, (a, _) in zip(bits, labels)) % 7
        y = sum(bit * b for bit, (_, b) in zip(bits, labels)) % 7
        extended[x, y, bits[-1]] += 1
    assert max(extended.values()) == max(counts.values())
    assert all(extended[x, y, z] == counts[x, y] for x, y in counts for z in (0, 1))
    assert all(extended[x, y, 2] == 0 for x, y in counts)
    return cases + 1


if __name__ == "__main__":
    print(f"Admissible small label sets checked: {check_small_groups()}")
    print(f"Small sumset hypothesis checks: {check_small_sumsets()}")
    print(f"Scalar rational inequalities checked: {check_scalar_bound()}")
    print(f"Exact fiber distributions checked: {check_fiber_bounds()}")
