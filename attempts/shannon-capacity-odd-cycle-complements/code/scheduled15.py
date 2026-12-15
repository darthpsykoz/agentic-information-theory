"""Exact checks for the 2026-12-15 odd-cycle complement construction."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def require(condition, witness):
    if not condition:
        raise ValueError(witness)


# Leaf indices counted from zero. The default walk folds at the upper end.
REVERSE = {5: {4, 6}, 6: {1, 5, 8, 12}}


# (width, coefficients indexed by star count, lower endpoint in 10^-15 units)
TABLE = {
    5: (10, {0: 353, 1: 64, 2: 136}, 2000221507373933),
    6: (14, {0: 3601, 1: 1400, 3: 1248}, 2000010171313901),
    7: (20, {0: 205401, 1: 55300, 2: 22120, 4: 40256}, 2000000110450941),
    8: (26, {0: 8361401, 1: 2991140, 3: 413760, 5: 1545472}, 2000000001349853),
}


def construction(k, materialize=False):
    @lru_cache(None)
    def width(m):
        return 1 if m >= k else width(m + 1) + width(2 * m)

    def letter(m, x, i):
        def fold(y):
            return y if y <= 2*k else 2*k - y % 2
        if i in REVERSE.get(k, ()):
            return 2*k + 1 - fold(2*m + 1 - x)
        return fold(x)

    def branches(m, x, i):
        for z in (0, 1):
            yield (m+1, x+2*z, i), (2*m, 2*x-z, i+width(m+1))

    def extreme(t):
        return t[1] in (1, 2*t[0])

    # Count ordinary words missing both neighbors of zero.
    @lru_cache(None)
    def misses(m, x, i):
        if m >= k:
            return int(letter(m, x, i) not in (1, 2*k))
        return sum(misses(*a)*misses(*b) for a, b in branches(m, x, i))

    def counts(m, x, i):
        if m >= k:
            return Counter({0: 1})
        out = Counter()
        for a, b in branches(m, x, i):
            require(extreme(a) != extreme(b), (a, b))
            if extreme(b):
                a, b = b, a
            fail = misses(*b)
            for j, n in counts(*a).items():
                out[j] += n * fail
            hit = 2**(width(b[0])-1) - fail
            if a[0] >= k:
                out[0] += hit
            else:
                out[width(2*a[0])] += hit * 2**(width(a[0]+1)-1)
        return out

    r = width(1)
    poly = counts(1, 1, 0) + counts(1, 2, 0) + Counter({0: 1})
    require(sum(n * 2**j for j, n in poly.items()) == 2**r + 1, k)
    if not materialize:
        return r, poly

    # Independently generate the actual lists. -1 means a free coordinate.
    @lru_cache(None)
    def ordinary(m, x, i):
        if m >= k:
            return [(letter(m, x, i),)]
        return [u+v for a, b in branches(m, x, i)
                for u, v in product(ordinary(*a), ordinary(*b))]

    def patterns(m, x, i, covered):
        if m >= k:
            yield from ordinary(m, x, i)
        elif covered:
            y = 3 if x == 1 else 2*m
            for w in ordinary(m+1, y, i):
                yield w + (-1,)*width(2*m)
        else:
            for a, b in branches(m, x, i):
                left = extreme(a)
                e, t = (a, b) if left else (b, a)
                for w in ordinary(*t):
                    for v in patterns(*e, 1 in w or 2*k in w):
                        yield v+w if left else w+v

    rows = [(0,)*r] + list(patterns(1, 1, 0, False)) + list(patterns(1, 2, 0, False))
    require(Counter(w.count(-1) for w in rows) == poly, k)
    q = 2*k+1
    masks = [[0]*q for _ in range(r)]
    for j, w in enumerate(rows):
        require(len(w) == r and all(-1 <= x < q for x in w), w)
        for i, x in enumerate(w):
            if x != -1:
                masks[i][x] |= 1 << j
    for j, w in enumerate(rows):
        covered = 1 << j
        for i, x in enumerate(w):
            if x != -1:
                covered |= masks[i][x-1] | masks[i][(x+1) % q]
        require(covered == (1 << len(rows))-1, (k, j, w))
    print(f"q={q}: {len(rows)} patterns, {len(rows)*(len(rows)-1)//2} pairs")
    return r, poly


def check_ratio():
    # Stop both trees at 300. A leaf of side j represents width_k(j)
    # in the full tree for any k >= 300.
    def histogram(root):
        v = Counter({root: 1})
        for m in range(root, 300):
            n = v.pop(m, 0)
            v[m+1] += n
            v[2*m] += n
        return v

    a, b = histogram(1), histogram(4)
    total = 0
    prefixes = []
    for j in range(300, 599):
        total += 800*b[j] - 159*a[j]
        prefixes.append((total, j))
    require(min(prefixes) == (396558, 450), min(prefixes))
    print("299 prefix differences positive, minimum", min(prefixes))


def check_expansions(m, b, c, diagonal=False):
    # Relax injectivity between nonconsecutive levels, as in the proof.
    def adjacent(u, v):
        return abs(u[0]-v[0]) == 1 or abs(u[1]-v[1]) == 1

    def boundary(u):
        return u[0] in (1, 2*b) or u[1] in (1, 2*c)

    grid = list(product(range(1, 2*b+1), range(1, 2*c+1)))
    pairs = [e for e in combinations(grid, 2) if adjacent(*e)]
    ends = {e for e in pairs if all(map(boundary, e))}
    targets = ends
    if diagonal:
        ends = {e for e in ends if {u[0] for u in e} == {1, 2*b}
                and e[0][1] % 2 != e[1][1] % 2}
    reach = ends
    for step in range(1, 2*m):
        candidates = targets if step == 2*m-1 else pairs
        reach = {e for e in candidates if any(
            all(adjacent(u, v) for u in e for v in f) for f in reach)}
    return bool(reach)


def main():
    check_ratio()
    for m in range(1, 4):
        for b, c in [(m+1, 2*m), (m+2, m+2), (m+1, 2*m+1)]:
            require(check_expansions(m, b, c) == (b == m+1 and c == 2*m), (m, b, c))
        # Opposite parity corners starting on the two vertical sides.
        require(check_expansions(m, m+1, m+1, diagonal=True), m)
    print("12 expansion tests passed")
    for k in range(3, 13):
        r, poly = construction(k, k <= 6)
        weight = sum(j*n*2**j for j, n in poly.items())
        if k >= 5:
            require(weight > 2**r, k)
        print(k, r, dict(sorted(poly.items())), weight)
        if k in TABLE:
            width, expected, a = TABLE[k]
            require((r, poly) == (width, expected), k)

            def residual(x):
                return x**r - sum(n*x**j for j, n in poly.items())

            unit = 10**15
            b = a+1
            require(residual(Fraction(a, unit)) < 0 < residual(Fraction(b, unit)), k)
            print(f"root between {a}/{unit} and {b}/{unit}")


if __name__ == "__main__":
    main()
