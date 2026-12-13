"""Exact finite checks for the high-insertion, two-defect calculation."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations


@cache
def genuine_positions(n, mask):
    """Mask sites are one-based. Output positions are zero-based."""
    return tuple(
        2 * (site - 1) - sum(defect < site for defect in mask)
        for site in range(1, n + 1)
    )


def compatible_outputs(word, n, mask, omitted=None):
    positions = genuine_positions(n, mask)
    fixed = sum(
        ((word >> site) & 1) << pos
        for site, pos in enumerate(positions)
        if pos != omitted
    )
    free = [
        pos for pos in range(2 * n - len(mask))
        if pos != omitted and pos not in positions
    ]
    outputs = [fixed]
    for pos in free:
        outputs += [out | (1 << pos) for out in outputs]
    return outputs


@cache
def prime_exponents(value):
    exponents = Counter()
    prime = 2
    while value > 1:
        while value % prime == 0:
            exponents[prime] += 1
            value //= prime
        prime += 1
    return exponents


def add_phi(terms, count, weight):
    for prime, exponent in prime_exponents(count).items():
        terms[prime] += count * exponent * weight


@cache
def entropy_coefficients(word, n, first_bit_only):
    """Store coefficients of log_2(prime) as exact rationals."""
    linear = defaultdict(Fraction)
    quadratic = defaultdict(Fraction)
    for k in (1, 2):
        if k > n:
            continue
        counts = defaultdict(lambda: [0, 0])
        for mask in combinations(range(1, n + 1), k):
            for out in compatible_outputs(word, n, mask):
                counts[out][int(1 in mask)] += 1
        weight = Fraction(1, 2 ** (n - k))
        for left, right in counts.values():
            pieces = [(left + right, 1)]
            if first_bit_only:
                pieces.extend([(left, -1), (right, -1)])
            for count, sign in pieces:
                if k == 1:
                    add_phi(linear, count, sign * weight)
                scale = 1 if k == 2 else -(n - 1)
                add_phi(quadratic, count, scale * sign * weight)
    return linear, quadratic


def classes(word, n, column, edge):
    counts = defaultdict(lambda: [0, 0, 0])
    for mask in combinations(range(1, n + 1), 2):
        positions = genuine_positions(n, mask)
        group = 0
        if column in positions:
            site = positions.index(column) + 1
            assert site in (edge, edge + 1)
            group = site - edge + 1
        for out in compatible_outputs(word, n, mask, column):
            counts[out][group] += 1
    return counts


def output_flip(n, edge, column):
    allowed = defaultdict(set)
    for mask in combinations(range(1, n + 1), 2):
        for site, pos in enumerate(genuine_positions(n, mask), 1):
            allowed[pos].add(site <= edge)
    flip = 0
    for pos, sides in allowed.items():
        if pos != column:
            assert len(sides) == 1
            if True in sides:
                flip |= 1 << pos
    return flip


def power_term(value):
    return value ** value if value else 1


def check_coefficients(max_n):
    checks = 0
    for n in range(1, max_n + 1):
        reference = entropy_coefficients(0, n, True)[0]
        for word in range(2 ** n):
            first = entropy_coefficients(word, n, True)[0]
            assert first == reference
            total = entropy_coefficients(word, n, False)[1]
            chain = defaultdict(Fraction)
            for start in range(n):
                remaining = entropy_coefficients(word >> start, n - start, True)[1]
                for prime, value in remaining.items():
                    chain[prime] += value
            assert all(total.get(p, 0) == chain.get(p, 0) for p in total.keys() | chain.keys())
            checks += 2
    return checks


def check_pairs(max_n):
    pair_checks = 0
    count_checks = 0
    for n in range(2, max_n + 1):
        for edge in range(1, n):
            column = 2 * edge - 2
            flip = output_flip(n, edge, column)
            total_candidates = 0
            both_masks = 0
            trials = 0
            for word in range(2 ** n):
                if ((word >> (edge - 1)) ^ (word >> edge)) & 1:
                    continue
                matched = classes(word, n, column, edge)
                split = classes(word ^ ((1 << edge) - 1), n, column, edge)
                assert len(matched) == len(split)
                for out, triple in matched.items():
                    assert split[out ^ flip] == triple
                    free, left, right = triple
                    numerator = power_term(free + left + right) * power_term(free)
                    denominator = power_term(free + left) * power_term(free + right)
                    assert numerator >= denominator
                    assert (numerator > denominator) == bool(left and right)
                    pair_checks += 1
                if edge >= 3:
                    reference, alternate = (edge, edge + 1), (edge - 2, edge - 1)
                    positions = genuine_positions(n, alternate)
                    for out in compatible_outputs(word, n, reference, column):
                        total_candidates += sum(matched[out])
                        compatible = all(
                            ((word >> site) & 1) == ((out >> pos) & 1)
                            for site, pos in enumerate(positions)
                            if pos != column
                        )
                        both_masks += compatible
                        trials += 1
            if edge >= 3:
                assert trials == 2 ** (2 * n - 3)
                assert 16 * both_masks >= trials
                assert total_candidates < 272 * trials
                count_checks += 3
    return pair_checks, count_checks


def check_displacements(max_n):
    checks = 0
    for n in range(4, max_n + 1):
        for edge in range(3, n):
            reference = genuine_positions(n, (edge, edge + 1))
            for u, v in combinations(range(1, n + 1), 2):
                candidate = genuine_positions(n, (u, v))
                assert sum(abs(x - y) for x, y in zip(reference, candidate)) == (
                    abs(edge - u) + abs(edge + 1 - v)
                )
                checks += 1
    return checks


if __name__ == "__main__":
    coefficients = check_coefficients(7)
    pairings, counts = check_pairs(7)
    displacements = check_displacements(25)
    print(f"{coefficients:,} coefficient checks through n=7")
    print(f"{pairings:,} pairing checks and {counts:,} count bounds through n=7")
    print(f"{displacements:,} displacement checks through n=25")
    print(f"{coefficients + pairings + counts + displacements:,} exact checks passed")
