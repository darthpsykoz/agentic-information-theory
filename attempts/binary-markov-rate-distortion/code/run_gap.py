"""Exact consistency tests for the alternating-run repair, Python 3.9+."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod

p, d, root, r = Q(19, 200), Q(1, 122), Q(9, 10), Q(33, 400)
L, K, h = 4, 1, 1
z = 1 - 2*d
assert root**2 == 1 - 2*p and r**2 == root**2*d*(1-d)/z**2
cosine = p/(2*r)
u, v = ((1+root**2+sign*2*root/z)/(4*r) for sign in (1, -1))
assert u*v == cosine**2 - 1
identity = (1, 0, 0, 1)
swap = (0, 1, 1, 0)
zero = (0, 0, 0, 0)
cache = lru_cache(None)


def times(m, n):
    a, b, c, e = m
    f, g, i, j = n
    return a*f+b*i, a*g+b*j, c*f+e*i, c*g+e*j


def scale(k, a):
    return tuple(k*x for x in a)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


@cache
def run(n):
    s, c = Q(0), Q(1)
    a = (u, cosine, cosine, v)
    m = a
    for j in range(n):
        s, c = cosine*s+c, cosine*c+(cosine**2-1)*s
        if j:
            m = times(times(m, swap), a)
    assert m == (u*s, c, c, v*s)
    repaired = m if n < L else ((K+abs(s))/p, 0, 0, 0)
    return m, repaired, add(repaired, scale(-1, m))


def source(y):
    return Q(1, 2)*prod(p if a != b else 1-p for a, b in zip(y, y[1:]))


def transform(values, crossover):
    """Tensor power by pairs in lexicographic order."""
    a = list(values)
    step = 1
    while step < len(a):
        for i in range(len(a)):
            if not i & step:
                j = i+step
                change = crossover*(a[j]-a[i])
                a[i] += change
                a[j] -= change
        step *= 2
    return a


@cache
def core(n, phase):
    words = list(product((0, 1), repeat=n))
    f = [prod((1-d)/z if b == (phase ^ (i % 2)) else -d/z
              for i, b in enumerate(y)) for y in words]
    moment = sum(source(y)*a*a for y, a in zip(words, f))
    g = [source(y)*a/moment for y, a in zip(words, f)]
    values = transform(g, -d/z)
    assert transform(values, d) == g and max(map(abs, values)) == 1
    return dict(zip(words, values))


@cache
def H(y):
    if y[-1] != (y[0] ^ ((len(y)-1) % 2)):
        return 0
    return core(len(y)-2, 1-y[0])[y[1:-1]]


@cache
def grouped(y):
    if not y:
        return identity
    cuts = [j for j in range(1, len(y)) if y[j] == y[j-1]] + [len(y)]
    total = times(run(cuts[0])[1], grouped(y[cuts[0]:]))
    for j in cuts[1:]:
        if j >= L:
            total = add(total, scale(H(y[:j]), times(run(j)[2], grouped(y[j:]))))
    return total


@cache
def expanded(y, previous=None):
    """Sum over intervals by sites in the original fixed basis."""
    if not y:
        return identity
    left = swap if y[0] else identity
    a = times(times(left, run(1)[0]), left)
    total = times(a, expanded(y[1:], y[0]))
    if previous is None or previous == y[0]:
        for j in range(L, len(y)+1):
            if j < len(y) and y[j] != y[j-1]:
                continue
            right = swap if y[j-1] else identity
            tile = times(times(left, run(j)[2]), right)
            total = add(total, scale(H(y[:j]), times(tile, expanded(y[j:], y[j-1]))))
    return total


def single_factor(y, start, end):
    # For cluster tests below all tiles have length 4.
    if (start and y[start-1] != y[start]) or (end < len(y) and y[end-1] != y[end]):
        return zero
    left = swap if y[start] else identity
    right = swap if y[end-1] else identity
    return scale(H(y[start:end]), times(times(left, run(end-start)[2]), right))


@cache
def plain(y):
    if not y:
        return identity
    rot = swap if y[0] else identity
    return times(times(times(rot, run(1)[0]), rot), plain(y[1:]))


def check():
    # The unshifted cutoff at four can already fail on a shorter word.
    p0, d0 = Q(9, 50), Q(1, 26)
    prior = [Q(1, 2)*prod(p0 if a != b else 1-p0 for a, b in zip(y, y[1:]))
             for y in product((0, 1), repeat=3)]
    assert transform(prior, -d0/(1-2*d0))[2] == -Q(121, 45000)
    count = 0
    for n in range(1, 13):
        words = list(product((0, 1), repeat=n))
        base = []
        for y in words:
            mass = sum(grouped(y))
            assert mass > 0 and mass == sum(expanded(y)), (y, mass, sum(expanded(y)))
            base.append(sum(plain(y))*r**n/2)
            count += 1
        assert transform(base, d) == list(map(source, words))
    # Two disjoint clusters. Check factorization before and after expectation.
    terms = [[], [], []]
    for y in words:
        a, b = single_factor(y, 0, 4), single_factor(y, 8, 12)
        terms[0].append(sum(times(a, plain(y[4:])))*r**12/2)
        terms[1].append(sum(times(plain(y[:8]), b))*r**12/2)
        terms[2].append(sum(times(times(a, plain(y[4:8])), b))*r**12/2)
    assert sum(terms[0])*sum(terms[1]) == sum(terms[2])
    for y, (a, b, c) in zip(words, zip(*(transform(t, d) for t in terms))):
        assert a*b == c*source(y)
    print(f"{count} word checks and {len(words)} cluster factorizations passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
