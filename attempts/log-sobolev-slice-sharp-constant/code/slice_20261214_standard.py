"""Exact finite checks for the standard slice LSI. Run with Python >= 3.9."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, isqrt, prod
from random import Random

from slice_reveal import add_log


def log_term(terms, scale, ratio):
    if scale:
        add_log(terms, scale, ratio.numerator, ratio.denominator)


def stage(weights, sites, r, sums, factor):
    """Square weights keep the unprojected Hellinger energy rational."""
    m, mass = len(sites), sum(weights.values())
    q = F(r, m)
    v = q * (1 - q)
    cnt = {i: sum(w for s, w in weights.items() if i in s) for i in sites}
    b = sum((F(t, mass) - q)**2 for t in cnt.values()) / m
    # Check R - B/((m-1)^2 V) - E[F_next] + F = 0 as a rational
    # constant plus a formal linear combination of logarithms of primes.
    terms = defaultdict(F)
    offset = -b * m / (m - 1) / v  # multiplied by m(m-1)
    for i, j in combinations(sites, 2):
        both = sum(w for s, w in weights.items() if i in s and j in s)
        for a in (0, 1):
            for c in (0, 1):
                u = cnt[i] if a else mass - cnt[i]
                w = cnt[j] if c else mass - cnt[j]
                d = r if a else m - r
                e = r if c else m - r
                h = e - (a == c)
                cell = ((mass - cnt[i] - cnt[j] + both, cnt[j] - both),
                        (cnt[i] - both, both))[a][c]
                p = F(cell, mass)
                z = F(u*w*m*h, mass**2 * e * (m-1))
                offset += 2 * (z - p)
                if not p:
                    continue
                log_term(terms, 2*p, p/z)
                # Next-site KL in each reveal order versus its updated reference.
                log_term(terms, -p, F(cell*(m-1), u*h))
                log_term(terms, -p, F(cell*(m-1), w*(d-(a == c))))
                log_term(terms, p, F(u*m, mass*d))
                log_term(terms, p, F(w*m, mass*e))
    assert offset == 0 and not any(terms.values())
    edge = 0
    for s, w in weights.items():
        for i in s:
            for j in sites-s:
                if i < j:
                    edge += (isqrt(w) - isqrt(weights[(s-{i}) | {j}]))**2
    y = F(edge, mass*m*m)
    assert b <= 2*y
    sums[r] += factor * mass * y


def check(n, k, roots):
    sites = frozenset(range(n))
    weights = {s: x*x for s, x in roots.items()}
    # Full energy by unordered pairs of states, independent of stage().
    energy = F(sum((roots[s]-roots[t])**2 for s, t in combinations(roots, 2)
                   if len(s-t) == 1), n)
    count = 0
    for m in range(2, n+1):
        sums = defaultdict(F)
        for sub in combinations(sites, m):
            unseen = frozenset(sub)
            groups = defaultdict(dict)
            for s, w in weights.items():
                groups[s-unseen][s & unseen] = w
            for exposed, group in groups.items():
                r = k - len(exposed)
                if 0 < r < m:
                    stage(group, unseen, r, sums, F(1, comb(n, m)))
                    count += 1
        for r in range(1, m):
            prob = F(comb(k-1, r-1)*comb(n-k-1, m-r-1), comb(n-2, m-2))
            assert sums[r] == energy * F(m-1, m*(n-1)) * prob
    return count


def benchmark(n, k):
    """Check the exact weighted sum of g for the edge-biased reveal."""
    terms = defaultdict(F)
    add_log(terms, -F(n, k*(n-k)), comb(n, k), 1)
    for m in range(2, n+1):
        inv = comp = F(0)
        for r in range(max(1, m-n+k), min(m-1, k)+1):
            prob = F(comb(k-1, r-1)*comb(n-k-1, m-r-1), comb(n-2, m-2))
            scale = prob * F(m-1, m*(n-1))
            add_log(terms, scale*m/(m-r), m, r)
            add_log(terms, scale*m/r, m, m-r)
            inv += prob*m/r
            comp += prob*m/(m-r)
        assert inv <= F(2*n, k) and comp <= F(2*n, n-k)
    assert not any(terms.values())


def balanced(a, colors):
    # Point-mass recursion, using log(multinomial) in prime coordinates.
    terms = defaultdict(F)
    n = a * colors
    for i in range(1, n+1):
        add_log(terms, -1, i, 1)
    for i in range(1, a+1):
        add_log(terms, colors, i, 1)
    for j in range(2, colors+1):
        # Factor the binomial via the product, avoiding large trial divisors.
        for i in range(1, a+1):
            add_log(terms, 1, (j-1)*a+i, i)
    assert not any(terms.values())


def three_colors():
    """Check (4) and equality in (6) for conditioned product laws."""
    cases = 0
    for word in ("012", "0012", "00112", "000112", "001122"):
        m = len(word)
        words = sorted(set(permutations(map(int, word))))
        colors = range(3)
        for length in range(1, m):
            rows = [(1, 2, 3)] * length + [(3, 1, 2)] * (m-length)
            roots = {s: prod(row[c] for row, c in zip(rows, s)) for s in words}
            mass = sum(w*w for w in roots.values())
            counts = [word.count(str(c)) for c in colors]
            marg = [[sum(w*w for s, w in roots.items() if s[i] == c)
                     for c in colors] for i in range(m)]
            b = sum((F(row[c], mass)-F(counts[c], m))**2 / counts[c]
                    for row in marg for c in colors)
            constant = -b * m / (m-1)
            terms = defaultdict(F)
            for i, j in permutations(range(m), 2):
                cells = defaultdict(int)
                cross = defaultdict(int)
                for s, root in roots.items():
                    t = list(s)
                    t[i], t[j] = t[j], t[i]
                    cells[s[i], s[j]] += root**2
                    cross[s[i], s[j]] += root*roots[tuple(t)]
                for (a, c), w in cells.items():
                    # Exact Cauchy-Schwarz equality on each pair of fibers.
                    assert cross[a, c]**2 == w*cells[c, a]
                    u, v = marg[i][a], marg[j][c]
                    remaining = counts[c] - (a == c)
                    p = F(w, mass)
                    z = F(u*v*m*remaining, mass**2*(m-1)*counts[c])
                    constant += z - p
                    log_term(terms, p, p/z)
                    log_term(terms, -p, F(w*(m-1), u*remaining))
                    log_term(terms, p, F(v*m, mass*counts[c]))
            assert constant == 0 and not any(terms.values())
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rng = Random(121419)
    count = laws = benchmarks = 0
    for n in range(2, 8):
        for k in range(1, n//2+1):
            states = list(map(frozenset, combinations(range(n), k)))
            for roots in (
                dict.fromkeys(states, 1),
                {s: 1000 + (s == states[0]) for s in states},
                {s: rng.randrange(1, 51) for s in states},
                {s: 1000 if s in (states[0], states[-1]) else 1 for s in states},
            ):
                count += check(n, k, roots)
                laws += 1
    for n in range(2, 37):
        for k in range(1, n//2+1):
            benchmark(n, k)
            benchmarks += 1
    for a in range(1, 21):
        for colors in range(2, 22):
            balanced(a, colors)
    print(f"Passed: {laws} laws, {count} conditional slices, "
          f"{benchmarks} benchmarks, 400 balanced compositions, "
          f"{three_colors()} three-color laws")
