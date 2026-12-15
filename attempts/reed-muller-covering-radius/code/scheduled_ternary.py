"""Exact checks for the signed triple reduction. Python 3, standard library."""
from itertools import combinations, product
from random import Random


def walsh(values):
    a = list(values)
    n = len(a)
    assert n and not n & (n - 1)
    step = 1
    while step < n:
        for start in range(0, n, 2 * step):
            for i in range(start, start + step):
                a[i], a[i + step] = a[i] + a[i + step], a[i] - a[i + step]
        step *= 2
    return a


def centered(x):
    return (x + 1) % 3 - 1


def products(d):
    """Unnormalized XOR convolution square and signed unordered triple sums."""
    n = len(d)
    m = sum(x*x for x in d)
    h = walsh(d)
    s = walsh(x*x for x in h)
    t = walsh(x**3 for x in h)
    t = [x - n*(3*m - 2)*y for x, y in zip(t, d)]
    assert all(x % n == 0 for x in s)
    assert all(x % (6*n) == 0 for x in t)
    return [x//n for x in s], [x//(6*n) for x in t]


def magnitude_bounds(d):
    """Return least possible Walsh magnitudes, or None for invalid pair sums.

    General formula for powers of two n >= 4, specializing to n = 2048.
    """
    n = len(d)
    assert n >= 4 and set(d) <= {-1, 0, 1}
    s, t = products(d)
    if s[0] % 3 != 1 or any(x % 3 for x in s[1:]):
        return None
    signs = [centered(n*x) for x in walsh(d)]
    assert 0 not in signs
    odd = signs.count(-1) % 2
    m = s[0]
    # W = centered(n) * n * (4 D^3 - 3 D) mod 27. The even-weight lift is 4*r.
    coeff = (centered(n)*n//4) % 27
    r = [(coeff*((12*m - 11)*x - 3*y) + 13) % 27 - 13
         for x, y in zip(d, t)]
    return [abs(4*x) if not odd else 54 - abs(4*x) for x in r]


def reaches(d, peak):
    assert 0 <= peak <= 54
    a = magnitude_bounds(d)
    return a is not None and max(a) <= peak and sum(x*x for x in a) == len(d)**2


def check(signs):
    w = walsh(signs)
    d = [centered(x) for x in w]
    a = magnitude_bounds(d)
    assert a == [abs((x + 54) % 108 - 54) for x in w]
    peak = max(map(abs, w))
    assert (sum(x*x for x in a) == len(w)**2) == (peak <= 54)
    return peak, d


def main():
    for x in range(27):
        if x % 3:
            assert (4*x**3 - 3*x - centered(x)) % 27 == 0
    # Claim 2, including the sign fixed at a support point.
    for x, t in product((-1, 0, 1), range(9)):
        r = ((12*256 - 11)*x - 3*t + 13) % 27 - 13
        if x:
            assert (abs(r) == 4) == (t == 2*x % 9)
        else:
            assert (abs(r) == 12) == (t in (4, 5))
    # Claim 3, possible counts under the earlier hyperplane inequality.
    counts = [u for u in range(22, 1025) if (1152-u) % 4 == 0]
    assert min(counts) == 24
    assert min(u for u in counts if 128 + 15*u >= 512) == 28
    for d in product((-1, 0, 1), repeat=8):
        s, t = products(d)
        explicit = [0]*8
        for i, j, k in combinations(range(8), 3):
            explicit[i ^ j ^ k] += d[i]*d[j]*d[k]
        assert t == explicit
        assert s == [sum(d[j]*d[i ^ j] for j in range(8)) for i in range(8)]
        assert reaches(d, 54) == all(x % 3 for x in walsh(d))
    print("All 6561 length-eight ternary inputs passed")
    rng = Random(110997)
    for dim in range(2, 12):
        for _ in range(20):
            check([rng.choice((-1, 1)) for _ in range(1 << dim)])
    print("200 seeded sign vectors passed")

    # Kavut and Yucel, arXiv:0808.0684, p. 9, 3-DSBF (absolute indicator 32).
    table = ("125425D30A398F36508C06817BEE122E250D973314F976AED58A3EA9120DA4FE"
             "0E4D4575C42DD0426365EBA7FC5F45BE9B2F336981B5E1863618F49474F6FE00")
    f = [1 - 2*int(bit) for bit in format(int(table, 16), '0512b')]
    peak, d = check(f)
    assert peak == 28 and reaches(d, 28) and not reaches(d, 27)
    g = [a*b for a in (1, 1, 1, -1) for b in f]
    peak, d = check(g)
    assert peak == 56 and not reaches(d, 54)
    print("Published example and bent extension have nonlinearities 242 and 996")
    g[0] *= -1
    peak, d = check(g)
    assert peak >= 54 and reaches(d, 54) == (peak == 54)
    assert check([1]*2048)[0] == 2048
    print("Odd-weight perturbation and constant function passed")


if __name__ == "__main__":
    main()
