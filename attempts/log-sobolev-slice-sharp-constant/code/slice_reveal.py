"""Exact finite checks for the slice reveal argument. Run with Python >= 3.9."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random


@lru_cache(None)
def factors(x):
    """Encode log(x) as a formal sum of prime logs for integer x > 0."""
    assert x > 0
    result = []
    d = 2
    while d * d <= x:
        while x % d == 0:
            result.append(d)
            x //= d
        d += 1
    if x > 1:
        result.append(x)
    return result


def add_log(terms, scale, a, b):
    for prime in factors(a):
        terms[prime] += scale
    for prime in factors(b):
        terms[prime] -= scale


def check_stage(weights, sites, r, chain, energy, prob):
    """Weights here are unnormalized, prob averages over subsets of sites."""
    m, total = len(sites), sum(weights.values())
    q = F(r, m)
    counts = {i: sum(w for x, w in weights.items() if i in x) for i in sites}
    p = {i: F(counts[i], total) for i in sites}
    var = {i: p[i] * (1-p[i]) for i in sites}
    b = sum((p[i]-q)**2 for i in sites) / m
    # Use rational clipping thresholds to test the flux decomposition.
    y = {i: min((1+q)/2, max(q/2, p[i])) for i in sites}
    odds = {i: y[i]/(1-y[i]) for i in sites}
    u = {i: odds[i]-q/(1-q) for i in sites}
    v = {i: 1/odds[i]-(1-q)/q for i in sites}
    post = residual = flux = product = centered = 0
    for i in sites:
        a = counts[i]
        add_log(chain, prob*a/m, a*m, total*r)
        add_log(chain, prob*(total-a)/m, (total-a)*m, total*(m-r))
        for j in sites:
            joint = sum(w for x, w in weights.items() if i in x and j in x)
            cov = F(joint, total)-p[i]*p[j]
            centered += cov*v[i]*u[j]
            if i == j:
                continue
            residual += (cov + var[i]/(m-1))**2 / var[i]
            post += p[i]*(F(joint, a)-F(r-1, m-1))**2
            post += (1-p[i])*(F(counts[j]-joint, total-a)-F(r, m-1))**2
            ratio = odds[i]/odds[j]
            flux += F(counts[j]-joint, total)*(ratio-1)
            product += p[j]*(1-p[i])*(ratio-1)
    assert product <= 0 and product-flux == centered
    assert post == (1-F(1, (m-1)**2))*b*m*(m-1) + residual
    for x, w in weights.items():
        for i in x:
            for j in sites-x:
                other = weights[(x-{i}) | {j}]
                add_log(energy, prob*w/m, w, other)


def check(n, k, weights):
    # All entropy and energy identities multiplied through by total weight.
    sites = frozenset(range(n))
    chain, full = defaultdict(F), defaultdict(F)
    total = sum(weights.values())
    for x, w in weights.items():
        add_log(chain, -w, w*comb(n, k), total)
        for i in x:
            for j in sites-x:
                add_log(full, F(w, n), w, weights[(x-{i}) | {j}])
    stages = 0
    for m in range(2, n+1):
        energies = defaultdict(lambda: defaultdict(F))
        for subset in combinations(sites, m):
            unseen = frozenset(subset)
            groups = defaultdict(dict)
            for x, w in weights.items():
                groups[x-unseen][x & unseen] = w
            for prefix, group in groups.items():
                r = k-len(prefix)
                if 0 < r < m:
                    check_stage(group, unseen, r, chain, energies[r], F(1, comb(n, m)))
                    stages += 1
        for r in range(1, m):
            mass = F(comb(k-1, r-1)*comb(n-k-1, m-r-1), comb(n-2, m-2))
            for prime in full.keys() | energies[r].keys():
                assert energies[r][prime] == full[prime]*F(m-1, n-1)*mass
    assert not any(chain.values())
    for prefix in combinations(sites, k-1):
        values = [weights[frozenset(prefix) | {i}] for i in sites.difference(prefix)]
        size, mass = len(values), sum(values)
        for w in values:
            add_log(full, -F(size*w-mass, n), size*w, mass)
    assert not any(full.values())
    return stages


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    rng = Random(61212)
    stages = laws = 0
    for n in range(2, 9):
        for k in range(1, n//2+1):
            states = list(map(frozenset, combinations(range(n), k)))
            for weights in (
                {x: 1 for x in states},
                {x: 1000 + (x == states[0]) for x in states},
                {x: rng.randrange(1, 201) for x in states},
                {x: 10000 if x in (states[0], states[-1]) else 1 for x in states},
            ):
                stages += check(n, k, weights)
                laws += 1
    print(f"Passed: {laws} laws, {stages} nontrivial conditional slices")
