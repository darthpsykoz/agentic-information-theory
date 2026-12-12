"""Exact small checks for the low-syndrome converse. Run with Python 3.10+."""
from itertools import combinations, product
from fractions import Fraction


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return tuple(pivots.values())


def span(rows):
    words = [0]
    for row in rows:
        words += [v ^ row for v in words]
    return set(words)


def orth(v, rows):
    return all((v & row).bit_count() % 2 == 0 for row in rows)


def subspaces(n):
    """All subspaces once, via binary reduced row echelon form."""
    for size in range(n + 1):
        for pivots in combinations(range(n), size):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p + 1, n) if j not in pivots]
            for mask in range(1 << len(free)):
                rows = [1 << p for p in pivots]
                for b, (i, j) in enumerate(free):
                    if mask >> b & 1:
                        rows[i] |= 1 << j
                yield tuple(rows)


def projection(n, x, z, low, test_words):
    """Rows x detect Z errors. Shorten X errors to the retained coordinates."""
    high = ((1 << n) - 1) ^ low
    a = len(basis(v & low for v in x))
    t = len(z) - len(basis(v & high for v in z))
    h = low.bit_count() - a - t
    k = n - len(x) - len(z)
    assert 0 <= h <= k
    keep = high
    selected = low
    for i in range(n):
        bit = 1 << i
        if keep & bit and len(basis(v & (selected | bit) for v in x)) > a:
            keep ^= bit
            selected |= bit
            a += 1
    assert a == len(x)
    checks = basis(v & keep for v in z)
    assert len(checks) == len(z) - t
    assert keep.bit_count() - len(checks) == k - h
    if test_words:
        words = {v for v in range(1, 1 << n) if not v & ~keep and orth(v, checks)}
        assert len(words) + 1 == 1 << (k - h)
        assert not words & span(x)
        assert all(orth(v, z) for v in words)
        cycles = {v for v in range(1 << n) if not v & high and orth(v, x)}
        assert len(cycles & span(z)) == 1 << t
        assert len(cycles) == 1 << (t + h)
    return t, h


def css_tests():
    n = 5
    spaces = list(subspaces(n))
    assert len(spaces) == 374
    count = 0
    mixed = 0
    for x in spaces:
        for z in spaces:
            if all(orth(v, x) for v in z):
                for low in range(1 << n):
                    t, h = projection(n, x, z, low, True)
                    count += 1
                    mixed += int(t > 0 and h > 0)
    assert (count, mixed) == (184608, 45747)
    print("five-qubit CSS projections", count, "with both t,h positive", mixed)

    # Four-by-four square torus. Omit the origin star and one plaquette.
    def edge(i, j, direction):
        return 1 << (2 * (4 * (i % 4) + j % 4) + direction)

    stars, faces = [], []
    for i, j in product(range(4), repeat=2):
        common = edge(i, j, 0) | edge(i, j, 1)
        stars.append(common | edge(i - 1, j, 0) | edge(i, j - 1, 1))
        faces.append(common | edge(i, j + 1, 0) | edge(i + 1, j, 1))
    assert all(orth(v, faces) for v in stars)
    assert len(basis(stars)) == len(basis(faces)) == 15
    low = ((1 << 32) - 1) ^ stars[0]
    assert all(sum(bool(v >> j & 1) for v in stars[1:]) == 2
               for j in range(32) if low >> j & 1)
    assert projection(32, stars[1:], faces[1:], low, False) == (12, 2)
    print("torus: 28 edges, 12 stabilizer dimensions, 2 logical dimensions")


# Local Paulis are two-bit integers, with I=0, X=1, Z=2, Y=3.
def support(v, n):
    return [i for i in range(n) if v >> (2 * i) & 3]


def symp(v, u):
    mask = 0x5555555555555555
    return (((v >> 1 & u) ^ (u >> 1 & v)) & mask).bit_count() % 2


def pivot_tests():
    # The perfect five-qubit code with two single-site ancillas.
    # Conjugate by two CNOTs from different ancillas into the same qubit.
    n = 7
    rows = [sum("IXZY".index(p) << (2 * i) for i, p in enumerate(word))
            for word in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ", "IIIIIX", "IIIIIIX")]
    for i in (5, 6):
        rows = [v ^ ((v >> (2 * i)) & 1) ^ ((v & 2) << (2 * i)) for v in rows]
    assert len(basis(rows)) == 6 and all(not symp(u, v) for u in rows for v in rows)
    original = span(rows)
    logicals = {v for v in range(1 << (2 * n))
                if v not in original and not any(symp(v, u) for u in rows)}
    assert min(len(support(v, n)) for v in logicals) == 3
    candidates = []
    for i, p in product(range(n), (1, 2, 3)):
        v = p << (2 * i)
        syndrome = [j for j, u in enumerate(rows) if symp(u, v)]
        if len(syndrome) == 1:
            candidates.append((i, v, syndrome[0]))
    costs = [1, 4, 3, 1, 2, 5, 7]
    checked = 0
    for size in range(1, len(rows) + 1):
        for group in combinations(candidates, size):
            sites, _, indices = map(set, zip(*group))
            if len(sites) != size or len(indices) != size:
                continue
            mask = sum(3 << (2 * i) for i in sites)
            reduced = [v & ~mask for j, v in enumerate(rows) if j not in indices]
            assert len(basis(reduced)) == len(reduced)
            assert all(not symp(u, v) for u in reduced for v in reduced)
            new_costs = {j: costs[j] + sum(costs[i] for i, _, a in group
                                           if j in support(rows[a], n))
                         for j in range(n) if j not in sites}
            assert sum(new_costs.values()) <= (1 + max(len(support(v, n)) for v in rows)) * sum(costs)
            trivial = span(reduced)
            for v in range(1 << (2 * n)):
                if v & mask or any(symp(v, u) for u in reduced):
                    continue
                lifted = v
                for _, p, a in group:
                    if symp(rows[a], v):
                        lifted ^= p
                assert not any(symp(lifted, u) for u in rows)
                assert (lifted in logicals) == (v not in trivial)
                assert sum(costs[i] for i in support(lifted, n)) <= sum(
                    new_costs[i] for i in support(v, n))
                checked += 1
    assert checked == 3956
    assert any(len(set(i for i, _, _ in g)) == 2 and
                           len(set(a for _, _, a in g)) == 2
                           for g in combinations(candidates, 2))
    print("weighted Pauli lifts", checked)


def constants():
    for w in range(4, 501):
        rate = Fraction((w - 4) * (w - 2), w * w + 2)
        assert (6 + Fraction(6, w - 2)) * rate == (w - 4) * (1 - rate)
        assert 1 - rate == Fraction(6 * (w - 1), w * w + 2)
        assert rate < Fraction(w - 3, w + 1)
        assert Fraction(w - 3, w + 2) < 1 - Fraction(3, w)
    print("rational rate identities and comparisons for 4 <= w <= 500")


if __name__ == "__main__":
    css_tests()
    pivot_tests()
    constants()
