"""Bound five-message triple costs at p=1/9, hence the separating prefactor."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb

TRIPLES = list(combinations(range(5), 3))


def lower(k, n):
    # Store normalized scores.  Stop charging once the spread exceeds k.
    states = [(0,) + s for s in combinations_with_replacement(range(k + 1), 4)]
    index = {s: i for i, s in enumerate(states)}
    dead = len(states)
    actions = []
    for s in states:
        choices = set()
        for mask in range(1, 32, 2):
            inc = [(mask >> j) & 1 for j in range(5)]
            charge = sum(1 << (3*k - sum(s[i] for i in t))
                         for t in TRIPLES if sum(inc[i] for i in t) in (0, 3))
            children = []
            for bit in (0, 1):
                u = sorted(d + (b ^ bit) for d, b in zip(s, inc))
                j = index.get(tuple(d-u[0] for d in u), dead)
                children.append((j, 3-3*u[0]))
            choices.add((charge, *sorted(children)))
        actions.append(sorted(choices))
    # After r rounds the value (excluding initial 2) is in units
    # 1 / (10 * 2^(3k) * 6^r).  The child multiplier is (4/3) * 8^(-min).
    v = [0] * (dead+1)
    den = 1
    for _ in range(n):
        den *= 6
        v = [min(c*den + (v[i] << a) + (v[j] << b)
                 for c, (i, a), (j, b) in choices) for choices in actions] + [0]
    return 2 + Q(v[0], (10*den) << (3*k))


def upper(n):
    # Split 13|245. Count paths with absolute scores, so no rescaling at ties.
    paths = {(0,)*5: 1}
    cost = Q(2)
    for t in range(n):
        nxt = defaultdict(int)
        charge = 0
        for (a,b,c,d,e), count in paths.items():
            charge += count << (3*t-b-d-e)
            nxt[tuple(sorted((a+1,b,c+1,d,e)))] += count
            nxt[tuple(sorted((a,b+1,c,d+1,e+1)))] += count
        cost += Q(charge, 10 * 6**t)
        paths = nxt
    assert sum(paths.values()) == 1 << n
    # Upper bracket for 2^(-3/5).
    r = Q(659754, 1000000)
    assert r**5 > Q(1, 8)
    ratio = Q(4, 3) * (r**2 + r**3)
    assert ratio < 1
    return cost + ratio**n / (10*(1-ratio))


@lru_cache(None)
def direct(scores, depth):
    """Minimize the terminal sum of triple means on absolute scores."""
    if depth == 0:
        return sum(Q(1, 5 << sum(scores[i] for i in t)) for t in TRIPLES)
    return Q(4, 3) * min(
        sum(direct(tuple(sorted(d + (((m >> i) & 1) ^ bit)
                                for i, d in enumerate(scores))), depth-1)
            for bit in (0, 1))
        for m in range(32))


def check():
    # Prefix proportions for the continuation rule. Beyond 10, each
    # additional five ranks add two A labels.
    for k in range(4, 11):
        a = sum(i % 5 in (1, 4) for i in range(1, k+1))
        assert 8*a >= 3*k and 5*(a-1) <= 2*(k-1)
    # Exhaustively check the two 'bad triple' majorizations for small M.
    for m in range(4, 16):
        for t in combinations(range(1, m+1), 3):
            if len({i % 5 in (1, 4) for i in t}) == 1:
                for k, w in enumerate((3,5,7,9), 1):
                    assert 3*sum(i <= k for i in t) <= w
    # At uniform scores the first charge is exactly 1/10.
    assert lower(2, 1) == Q(21, 10)
    # For two steps all reachable children have spread at most two.
    assert lower(2, 2) == lower(3, 2)
    assert len(TRIPLES) == comb(5, 3)
    # Spread cannot exceed depth, so no truncation here.
    for n in range(1, 7):
        assert direct((0,)*5, n) == lower(n, n)



if __name__ == '__main__':
    check()
    lo = lower(22, 300)
    hi = upper(320)
    # Triple prefactor per unit geometric mass is 7/6.
    assert lo <= hi
    print("Lower bound for c D_5 and upper bound for c D_5^sep, in millionths:")
    bounds = (int(lo * Q(7, 6) * 10**6), -((-hi * Q(7, 6) * 10**6) // 1))
    assert bounds == (3616647, 3616682)
    print(*bounds)
