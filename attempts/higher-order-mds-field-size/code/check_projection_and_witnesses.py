"""Check the finite witnesses and replay the characteristic-two collision family."""
from collections import defaultdict
from itertools import combinations


def binary_field(q, polynomial):
    def multiply(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            a <<= 1
            if a & q:
                a ^= polynomial
            b >>= 1
        return out

    inverses = [0] + [
        next(b for b in range(1, q) if multiply(a, b) == 1)
        for a in range(1, q)
    ]
    return multiply, inverses


FRAME = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]


def check_arc(q, additional, polynomial=None):
    if polynomial is None:
        multiply = lambda a, b: (a * b) % q
        subtract = lambda a, b: (a - b) % q
        inverses = [0] + [pow(a, -1, q) for a in range(1, q)]
    else:
        multiply, inverses = binary_field(q, polynomial)
        subtract = lambda a, b: a ^ b

    def cross(a, b):
        return tuple(
            subtract(multiply(a[i - 2], b[i - 1]), multiply(a[i - 1], b[i - 2]))
            for i in range(3)
        )

    points = FRAME + [(x, y, 1) for x, y in additional]
    for a, b, c in combinations(points, 3):
        # Pair every homogeneous cross product with the remaining point.
        assert cross(cross(a, b), cross(a, c)) != (0, 0, 0)
    secants = [(frozenset((a, b)), cross(a, b)) for a, b in combinations(points, 2)]
    seen = set()
    for (ab, first), (cd, second) in combinations(secants, 2):
        if ab & cd:
            continue
        intersection = cross(first, second)
        scale = inverses[next(x for x in intersection if x)]
        point = tuple(multiply(x, scale) for x in intersection)
        assert point not in seen
        seen.add(point)
    assert len(seen) == 3 * len(list(combinations(points, 4)))


def check_binary_projection(q, polynomial):
    multiply, inv = binary_field(q, polynomial)

    def square(x):
        return multiply(x, x)

    def trace(x):
        result = 0
        for _ in range(q.bit_length() - 1):
            result ^= x
            x = square(x)
        return result

    for ratio in range(2, q):
        choices = [
            a for a in range(1, q)
            if square(a) != ratio and square(square(a)) != ratio
            and trace(ratio ^ a) == 0
            and trace(multiply(1 ^ a, inv[ratio])) == 1
        ]
        assert choices
        s = inv[choices[0]]
        t = multiply(ratio, s)
        r = multiply(s, t) ^ 1
        for delta in range(q):
            if trace(delta) == 0:
                continue

            def kmul(left, right):
                a, b = left
                c, d = right
                bd = multiply(b, d)
                return multiply(a, c) ^ multiply(delta, bd), multiply(a, d) ^ multiply(b, c) ^ bd

            def y(x):
                return multiply(square(x), x), x

            hits = defaultdict(list)
            for total in (s, t):
                for left in range(q):
                    right = left ^ total
                    if left >= right:
                        continue
                    x1, x2 = square(left), square(right)
                    y1, y2 = y(left), y(right)
                    scale = inv[x1 ^ x2]
                    slope = tuple(multiply(u ^ v, scale) for u, v in zip(y1, y2))
                    shifted = kmul(slope, (r ^ x1, 1))
                    ordinate = tuple(u ^ v for u, v in zip(y1, shifted))
                    hits[ordinate].append((total, left, right))

            forbidden = [pairs for pairs in hits.values() if len(pairs) >= 3]
            assert len(forbidden) == q // 8
            for pairs in forbidden:
                assert [total for total, _, _ in pairs] == [s, s, t]
                assert len({x for _, left, right in pairs for x in (left, right)}) == 6
    return (q - 2) * (q // 2)


if __name__ == "__main__":
    check_arc(11, [(2, 3), (7, 4)])
    check_arc(23, [(2, 3), (6, 4), (19, 18)])
    check_arc(32, [(2, 3), (4, 8), (17, 21), (27, 24)], polynomial=37)
    check_arc(61, [(2, 3), (9, 36), (27, 55), (40, 58), (43, 48)])
    cases = sum(check_binary_projection(q, polynomial) for q, polynomial in
                [(16, 19), (32, 37), (64, 67)])
    print(f"Verified four finite witnesses and {cases} quadratic-projection tests.")
