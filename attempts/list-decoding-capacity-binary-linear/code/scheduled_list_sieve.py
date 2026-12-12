"""Small exact checks for the list-decoding subspace sieve. Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod


def vectors(q, r):
    return list(product(range(q), repeat=r))


def apply(matrix, x, q):
    return tuple(sum(a*b for a, b in zip(row, x)) % q for row in matrix)


def witness_counts(q, r, n):
    """Scalar prime fields. Compare actual center search with type counting."""
    rows = vectors(q, r)
    words = vectors(q, n)
    zero = words[0]

    def distance(x, y):
        return sum(a != b for a, b in zip(x, y))

    distances = {x: [distance(x, y) for y in words] for x in words}
    counts = Counter()
    for cols in product(words[1:], repeat=r):
        # Use the generated span cardinality, independent of the type test.
        if len({apply(tuple(zip(*cols)), x, q) for x in rows}) != q**r:
            continue
        radius = min(map(max, zip(*(distances[c] for c in cols + (zero,)))))
        counts[radius] += 1

    types = Counter()
    for seq in combinations_with_replacement(rows, n):
        mult = Counter(seq)
        if any(not any(apply(mult, x, q)) for x in rows[1:]):
            continue
        # Split identical rows by center symbol, retaining all distance vectors.
        totals = {(0,) * (r+1)}
        for row, count in mult.items():
            choices = {tuple(count - split.count(a) for a in row + (0,))
                       for split in combinations_with_replacement(range(q), count)}
            totals = {tuple(a+b for a, b in zip(old, increment))
                      for old in totals for increment in choices}
        radius = min(map(max, totals))
        types[radius] += factorial(n) // prod(factorial(c) for c in mult.values())
    assert types == counts and sum(counts.values()) == prod(q**n-q**i for i in range(r))
    print(f"q={q} r={r} n={n}: exact-radius histogram {dict(sorted(counts.items()))}")


def cost_stabilizers(q, r):
    rows = vectors(q, r)

    def cost(x):
        return r+1 - max(Counter(x + (0,)).values())

    costs = {x: cost(x) for x in rows}
    # A map preserving cost is injective since only zero has cost zero.
    total = sum(all(costs[apply(matrix, x, q)] == costs[x] for x in rows[1:])
                for matrix in product(rows, repeat=r))
    assert total == (q-1)*factorial(r+1)
    print(f"q={q} r={r}: {total} cost symmetries")


def check_entropy():
    """Every pair of nonzero maps on F_2^2 with joint image F_2^2."""
    rows = vectors(2, 2)
    weights = [2, 1, 1, 1]  # triple cost tilt z=1/2
    images = [tuple(apply(matrix, x, 2) for x in rows)
              for matrix in product(rows, repeat=2)][1:]
    cases = 0
    for left, right in product(images, repeat=2):
        counts = Counter()
        for (x, a), (y, b) in product(zip(left, weights), zip(right, weights)):
            counts[tuple(i ^ j for i, j in zip(x, y))] += a*b
        if len(counts) != 4:
            continue
        # Equalize total masses at 25. Higher entropy means smaller product.
        assert prod(x**x for x in counts.values()) < prod((5*x)**(5*x) for x in weights)
        cases += 1
    assert cases == 36 + 108 + 54  # 36 invertible pairs, 108 mixed, 54 rank-one
    print(cases, "strict entropy comparisons")


def check_sieve():
    planes = sorted({frozenset((0, x, y, x ^ y))
                     for x, y in combinations(range(1, 16), 2)}, key=sorted)
    assert len(planes) == 35
    # Every family on at most four planes of F_2^4. Direct subfamilies
    # have size at most two. Test the ordered stopped expansion separately.
    @lru_cache(None)
    def independent(pair):
        return len(planes[pair[0]] & planes[pair[1]]) == 1

    def expand(family, selected=()):
        if not family:
            return (-1)**len(selected), 0
        x, *rest = family
        value, stopped = expand(rest, selected)
        extended = selected + (x,)
        if len(extended) > 2 or (selected and not independent(extended)):
            return value, stopped + 1
        extra, cost = expand(rest, extended)
        return value + extra, stopped + cost

    checked = 0
    for size in range(5):
        for family in combinations(range(len(planes)), size):
            direct = sum(independent(pair) for pair in combinations(family, 2))
            value, stopped = expand(family)
            assert value == 1-size+direct
            assert abs(value - int(size == 0)) <= stopped
            assert stopped <= size*(size-1)-2*direct+direct*(size-2)
            checked += 1
    print(checked, "stopped families")


def check_plane():
    # Clear denominators in the derivative comparison with z=x^3.
    def multiply(a, b):
        c = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return c

    left = multiply([4, 0, 0, 6], [1, 0, 0, 0, 3])
    right = multiply([0, 6], [1, 0, 0, 4, 0, 0, 3])
    assert [x-y for x, y in zip(left, right)] == [4, -6, 0, 6, -12, 0, 0, 0]


if __name__ == "__main__":
    for args in [(2, 2, 5), (2, 3, 5), (3, 2, 3), (3, 3, 3)]:
        witness_counts(*args)
        cost_stabilizers(*args[:2])
    check_plane()
    check_entropy()
    check_sieve()
