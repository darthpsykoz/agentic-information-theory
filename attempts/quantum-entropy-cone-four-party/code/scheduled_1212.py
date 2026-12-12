"""Exact checks for the two extension tests. Run with Python 3, no dependencies."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def subsets(s):
    return [''.join(t) for k in range(1, len(s) + 1) for t in combinations(s, k)]


def check_information():
    # Independent formal cut variables for a pure XYBCDE state.
    sites = "XYBCDE"
    keys = subsets("XYBCD")
    for key in keys:
        def s(t):
            assert len(t) == len(set(t))
            cut = set(t) if 'E' not in t else set(sites) - set(t)
            return int(set(key) == cut)

        def i(x, y, z=""):
            return s(x+z) + s(y+z) - s(z) - s(x+y+z)

        a, b, m = s("XY"), s("B"), i("XY", "B")
        delta = i("XY", "B", "C") + i("XY", "B", "D") + i("C", "D")
        g = delta - m
        errors = []
        for u, v in ("XY", "YX"):
            err = i(u, "BCDE") + g - 2*i(u, "B") + i(v, "B")
            terms = (i(v, "B", u+"C") + i(v, "B", u+"D")
                     + i(u, "C", "B") + i(u, "D", "B")
                     + i("C", "D", u) + i(u, "E", "CD"))
            assert err == terms
            errors.append(err)
        assert 2*errors[0] + errors[1] == i("X", "BCDE") + 2*a + 3*g - 3*i("X", "B")
        assert sum(errors) == 2*(a+g) - i("X", "B") - i("Y", "B")
        assert i("B", "CDE", "X") == 2*b - i("X", "B") - i("Y", "B")

    for ray in [(3,3,2,2,4,3,3,3,3,4,4,4,3,3,2),
                (3,3,3,3,4,4,4,4,4,6,5,5,5,5,2)]:
        h = dict(zip(subsets("ABCD"), ray))
        h[""] = 0
        for a, b in ("AB", "BA"):
            def s(t):
                return h[''.join(sorted(t))]
            m = i(a, b)
            delta = i(a, b, "C") + i(a, b, "D") + i("C", "D")
            assert (m, delta, 2*s(a)+3*(delta-m)) == (2, 0, 0)
            assert (s(a+b), s(a+"C"), s(b+"C"), s(a+b+"C")) == (
                4, 1+s("C"), 1+s("C"), 2+s("C"))
    print("31 cut coefficients and both orientations of both rays passed")


def intersection(k):
    n = k**3
    return F(k*comb(n-k, k-1), comb(n, k))


def check_law():
    # Accumulate P(C,D,A,B) in units of the uniform product mass on C,D.
    k, n = 2, 8
    labels = tuple(range(n))
    sets = list(combinations(labels, k))
    junk = -1
    outcomes = labels + (junk,)
    joint = defaultdict(F)
    r = intersection(k)
    for c, d in product(sets, repeat=2):
        common = set(c).intersection(d)
        f = F(len(common) == 1) / r
        density = 1 + (f-1)/(4*k)
        assert 0 <= density <= 2
        joint[c,d,junk,junk] += (2-density)/4
        for x in labels:
            joint[c,d,x,junk] += (F(x in c, k)+F(x in d, k))/8
            joint[c,d,junk,x] += (F(x in c, k)+F(x in d, k))/8
        for x, y in product(labels, repeat=2):
            u = F((x in c and y in d)+(x in d and y in c), k*k)
            if x != y:
                u += F((x in c and y in c)+(x in d and y in d), k*k)
                u += F(1,n*n) - F(k-1,k*n*(n-1))
            else:
                u += F(1,n*n)
                if x in common:
                    u += f/k
            joint[c,d,x,y] += u/16
    assert min(joint.values()) >= 0
    diag = Counter()
    for c, d in product(sets, repeat=2):
        assert sum(joint[c,d,x,y] for x,y in product(outcomes, repeat=2)) == 1
        for x in labels:
            diag[x] += joint[c,d,x,x] / len(sets)**2
    for c in sets:
        def mu(x):
            return F(1,2) if x == junk else (F(x in c,k)+F(1,n))/4
        for x,y in product(outcomes, repeat=2):
            target = len(sets)*mu(x)*mu(y)
            assert sum(joint[c,d,x,y] for d in sets) == target
            assert sum(joint[d,c,x,y] for d in sets) == target
    p = F(1,16*k)+F(3,16*n)
    assert all(diag[x] == p/n for x in labels)
    print(f"{len(joint)} atoms checked, independent C,D and both Markov conditions, p={p}")


def check_parameters():
    for k in range(2, 101):
        n = k**3
        r = intersection(k)
        assert r >= F(1,k)*(1-F((k-1)**2,n-1)) >= F(1,2*k)
        assert 1 + (1/r-1)/(4*k) <= 2
        assert F(1,n*n) >= F(k-1,k*n*(n-1))
    # For the two-of-three construction, enumerate the six key choices
    # against each fixed test. A mismatched basis has flat overlaps.
    for d in (2, 4, 8, 16, 256):
        keys = list(product(combinations(range(3), 2), range(2)))
        for t, b in keys:
            p = sum(F(1, d**(2-(b == c)*len(set(t)&set(u)))) for u,c in keys)/6
            assert p == (1+F(2,d)+F(3,d*d))/6
    print("99 intersection bounds and 30 basis tests passed")


if __name__ == "__main__":
    check_information()
    check_law()
    check_parameters()
