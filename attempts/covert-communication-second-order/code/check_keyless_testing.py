"""Exact finite checks for the keyless testing argument, then floating diagnostics."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, exp, log, pi, prod, sqrt
from statistics import NormalDist

Q0 = (F(1, 2), F(1, 4), F(1, 4))
RATIO = (0, 1, 3)
Q1 = tuple(p * u for p, u in zip(Q0, RATIO))
M = 4


def histograms(n):
    for z in combinations_with_replacement(range(3), n):
        yield z, comb(n, z.count(0)) * comb(n - z.count(0), z.count(1))


def check_histogram(n, w):
    supports = tuple(combinations(range(n), w))
    overlap = Counter(len(set(s).intersection(range(w))) for s in supports)
    for b in (2, 5, 25):
        direct = F(sum(count * b**k for k, count in overlap.items()), len(supports))
        assert direct == sum(F((b - 1)**i * comb(w, i)**2, comb(n, i))
                             for i in range(w + 1))

    # Form the cutoff subprobability by convolving the two histograms.
    sub = Counter()
    for active, ways in histograms(w):
        if prod(RATIO[i] for i in active) > M:
            continue
        mass = ways * prod(Q1[i] for i in active)
        for idle, count in histograms(n - w):
            sub[tuple(sorted(active + idle))] += mass * count * prod(Q0[i] for i in idle)
    r = sum(sub.values())
    assert 0 < r <= 1
    cases = 0
    for z, multiplicity in histograms(n):
        mass = multiplicity * prod(Q0[i] for i in z)
        g = prod(1 + F(w, n) * (RATIO[i] - 1) for i in z)
        likelihoods = Counter(prod(RATIO[z[i]] for i in support) for support in supports)
        total = len(supports)
        fixed = F(sum(v * k for v, k in likelihoods.items() if v <= M), total)
        assert mass * fixed == sub[z]

        for lam in (F(1), F(2, 3), F(5, 4)):
            # Use a rational floor in place of 1/sqrt(w) for this pointwise check.
            gap = abs(r * g - lam)
            floor = F(1, 4)
            d = min(F(1), max(floor, gap))
            cutoff = M * d
            mu = F(sum(v * k for v, k in likelihoods.items() if v <= cutoff), total)
            var = (F(sum(v*v*k for v, k in likelihoods.items() if v <= cutoff), total)
                   - mu**2) / M
            assert 0 <= mu <= fixed
            assert 0 <= var <= d * mu

            # Independently enumerate the iid support samples via likelihood multiplicities.
            loss = centered = noise2 = F(0)
            for values in product(likelihoods, repeat=M):
                p = F(prod(likelihoods[v] for v in values), total**M)
                y = F(sum(values), M)
                noise = F(sum(v for v in values if v <= cutoff), M) - mu
                noise2 += p * noise**2
                loss += p * max(0, lam - y)
                centered += p * max(0, lam - r*g - noise)
            assert var == noise2
            assert loss <= centered + abs(mu - r*g)
            increase = max(0, centered - max(0, lam - r*g))
            if gap >= floor:
                assert increase * gap <= var
            else:
                assert increase**2 <= var
            cases += 1
    return cases


def diagnostics():
    normal = NormalDist()
    # Independently maximize TV over thresholds by ternary search.
    def metric(s, r, md):
        def loss(t):
            return normal.cdf(t) - r * normal.cdf(t - s)
        if md:
            return loss(normal.inv_cdf(0.9))
        lo, hi = -16., 16.
        for _ in range(110):
            left, right = (2*lo + hi)/3, (lo + 2*hi)/3
            if loss(left) < loss(right):
                lo = left
            else:
                hi = right
        return loss((lo + hi)/2)

    cases = 0
    for md, s, a in product((False, True), (0.6, 1.4, 2.2), (0.2, 0.5, 0.8)):
        t = normal.inv_cdf(0.9) if md else s/2 - log(a)/s
        step = 1e-5
        ds = (metric(s+step, a, md) - metric(s-step, a, md))/(2*step)
        dr = (metric(s, a+step, md) - metric(s, a-step, md))/(2*step)
        assert abs(ds - a*normal.pdf(t-s)) < 1e-8
        assert abs(dr + normal.cdf(t-s)) < 1e-8
        cases += 1
    print(f"Floating point: {cases} Gaussian derivative pairs")

    # At the TV floor, integrate the derivative to avoid tail cancellation.
    for a in (0.2, 0.5, 0.8):
        h = -log(a)
        ratios = []
        for scale in (8, 16, 24):
            s = h / scale
            steps = 20000
            j = 0.
            for i in range(steps):
                v = (i + 0.5) * s / steps
                j += exp(-0.5 * (h/v - v/2)**2)
            j *= a * s / steps / sqrt(2*pi)
            ratios.append(-2 * log(j) / scale**2)
        print(f"Floating point: a={a}, scaled log J =", *(f"{v:.5f}" for v in ratios))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    count = sum(check_histogram(n, w) for n in range(2, 8)
                for w in range(1, min(n, 3) + 1))
    print(f"Exact: {count} histogram and threshold cases")
    diagnostics()
