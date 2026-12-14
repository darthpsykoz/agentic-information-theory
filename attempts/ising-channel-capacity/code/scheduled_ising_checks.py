"""Exact finite checks for the Ising two-stay argument. Run with Python 3.9+."""
from collections import Counter
from fractions import Fraction
from itertools import product


def choices(x):
    return [(i,) if i == j else (0, 1) for i, j in zip(x, x[1:])]


def edited_path(start, n, stays):
    x = [start]
    for t in range(1, n + 1):
        x.append(x[-1] if t in stays else 1 - x[-1])
    return x


def check_forcing(limit):
    paths = 0
    for n in range(1, limit + 1):
        for x in product(range(2), repeat=n + 1):
            opts = choices(x)
            paths += 1
            if any(all((start ^ (t % 2)) in o for t, o in enumerate(opts))
                   for start in range(2)):
                assert sum(len(o) == 1 for o in opts) <= 1
    return paths


def histogram(x, m):
    """Sum of length m+1 output laws, in units 2^(-m-1)."""
    counts = Counter()
    opts = choices(x)
    for t in range(len(opts) - m):
        part = opts[t:t + m + 1]
        weight = 2 ** sum(len(o) == 1 for o in part)
        for y in product(*part):
            counts[y] += weight
    return counts


def check_windows(limit):
    cases = 0
    for m in range(limit + 1):
        h = 2 * (m // 2 + 1)
        n = 2 * m + 1 + h
        for start in range(2):
            old = edited_path(start, n, ())
            new = edited_path(start, n, (m + 1, m + 1 + h))
            assert old[-1] == new[-1]
            assert sum(len(o) == 1 for o in choices(new)) == 2
            assert histogram(old, m) == histogram(new, m)
            cases += 1
    return cases


def check_density():
    # Tiny version of (3) with three groups of two even sites.
    groups = ((2, 4), (6, 8), (10, 12))
    n = 12
    for start in range(2):
        weights = Counter()
        for left, right in zip(groups, groups[1:]):
            for i, j in product(left, right):
                path = edited_path(start, n, (i, j))
                assert path[-1] == start
                weights.update(product(*choices(path)))
        second = 0
        for y in product(range(2), repeat=n):
            s = 1 - 2 * start  # sign of the first forced bit, with sign(1)=1
            means = [Fraction(sum(2*y[i-1]-1 for i in g), 2) for g in groups]
            g = sum(s*(a-b)-a*b for a, b in zip(means, means[1:])) / 2
            assert 1 + g == Fraction(4 * weights[y], 8)
            second += g*g
        assert second <= 3 * 2**n

    for a in range(2, 25):
        m = a*a
        w = [Fraction(6*t*(m-t), m*(m*m-1)) for t in range(m+1)]
        assert sum(w) == 1
        assert sum((v-u)**2 for u, v in zip(w, w[1:])) == Fraction(12, m*(m*m-1))


def check_rectangle():
    # Two lanes traversing four phases. Extra excursion 0 -> 8 -> 9 -> 3
    # has two stays and a flip. Edges 0 -> 5 and 4 -> 1 change lanes with one stay.
    labels = [0, 1, 0, 1, 1, 0, 1, 0, 0, 0]
    phase = [0, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    vertices = range(10)
    edges = {(i, (i // 4)*4 + (i+1) % 4) for i in range(8)}
    edges.update({(0, 8), (8, 9), (9, 3), (0, 5), (4, 1)})
    assert all((phase[i]+1) % 4 == phase[j] for i, j in edges)

    def paths(word):
        pairs = {(i, i) for i in vertices}
        for y in word:
            pairs = {(i, k) for i, j in pairs for u, k in edges
                     if j == u and (labels[j] != labels[k] or labels[k] == y)}
        return pairs

    # Each middle segment permits a lane switch from the specified
    # starting phase and lane, using only the ordinary cycle otherwise.
    middle = []
    for phase0 in range(4):
        for lane in range(2):
            segment = [0]*4
            segment[-phase0 % 4] = lane
            assert (phase0+4*lane, phase0+4*(1-lane)) in paths(segment)
            middle.extend(segment)
    side = [0, 1]*12
    pairs = paths(side + middle + side)
    for c in range(4):
        block = {(i, j) for i, j in pairs if phase[i] == c}
        rows, cols = {i for i, j in block}, {j for i, j in block}
        assert block and all(phase[j] == c for j in cols)
        assert block == set(product(rows, cols))
    assert len(pairs) < sum(phase[i] == phase[j] for i, j in product(vertices, repeat=2))
    return len(pairs)


if __name__ == '__main__':
    print("alternating-output test, input paths", check_forcing(13))
    print("unchanged window histograms", check_windows(12))
    check_density()
    print("density and weight identities passed")
    print("period-four rectangle test, pairs", check_rectangle())
