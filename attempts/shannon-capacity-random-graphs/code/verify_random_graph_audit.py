"""Independent exact finite checks for the random-graph sampling audit."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial


def check_arrays():
    # Every four-word unordered code on three letters. Enumerate all eight
    # possible graphs and integrate out private padding analytically.
    edges = {pair: 1 << i for i, pair in enumerate(combinations(range(3), 2))}
    masks = [0] * 8
    count = 0
    for k in (2, 3):
        for words in combinations(product(range(3), repeat=k), 4):
            tests = []
            for x, y in combinations(words, 2):
                mask = 0
                for a, b in zip(x, y):
                    if a != b:
                        mask |= edges[min(a, b), max(a, b)]
                tests.append(mask)
            for graph in range(8):
                masks[graph] = 1
                for test in tests:
                    masks[graph] *= ((2**k - 2**test.bit_count())
                                     if graph & test == test else 2**k)
            exact = F(sum(masks), 8 * 2**(6*k))
            original = F(sum(all(g & t != t for t in tests)
                             for g in range(8)), 8)
            assert original <= exact
            # Check the product estimate using the ordered conditional
            # lower bounds on failure, with rational arithmetic.
            bound = F(1)
            ordered_delta = 0
            for j, test in enumerate(tests):
                overlaps = [(test & t).bit_count() for t in tests[:j] if test & t]
                weight = sum(2**r for r in overlaps)
                bound *= 1 - F(1, 2**k) + F(weight, 2**(2*k))
                ordered_delta += 2*weight
            assert exact <= bound
            incidences = [sum(bool(t & e) for t in tests) for e in edges.values()]
            assert ordered_delta >= sum(d*(d-1) for d in incidences)
            # Disjoint-row and shared-row collision counts before inflation
            # by conditioning on distinct rows. Work in integer counts.
            for s in range(1, k+1):
                maximum = max(max(Counter(tuple(x[j] for j in subset)
                                          for x in words).values())
                              for subset in combinations(range(k), s))
                coeff = comb(k, s)**2 * factorial(s) * 2**s
                for i, test in enumerate(tests):
                    indices = list(combinations(range(4), 2))
                    for shared in (0, 1):
                        n = sum((test & t).bit_count() >= s
                                for j, t in enumerate(tests)
                                if len(set(indices[i]) & set(indices[j])) == shared)
                        assert n <= 2 * coeff * maximum**(2-shared)
            count += 1
    print(count, "four-word arrays passed all eight graph checks")


def check_constants():
    D = 10**6
    assert 8**4 == 2**12
    assert 12 + F(128, D) < 13
    assert 144*144*2*F(1, D) + 1296*4*13**2*F(1, D**2) + 1296*4*32*F(1, D**4) < 1
    for k in range(1, 257):
        assert k**8 <= 36**4 * 2**k
        assert (D**k * factorial(k))**4 * 2**(k*(k+1)) >= (18*k*2**k)**4
        for s in range(1, k+1):
            assert s*(2*k-s+1) >= s*(k+1)
            if s > 1:
                assert 2*k-s*(2*k-s+1) <= 2-2*k
    print("D = 10^6 rational budget and exponent checks through length 256 passed")


def check_polynomials():
    # Finite analogue of the incidence obstruction, over a prime field.
    words = [tuple((a+b*j+c*j*j) % 7 for j in range(5))
             for a, b, c in product(range(7), repeat=3)]
    words = [x for x in words if len(set(x)) == 5]
    for subset in combinations(range(5), 3):
        assert len({tuple(x[j] for j in subset) for x in words}) == len(words)
    for x, y in combinations(words, 2):
        assert sum(a != b for a, b in zip(x, y)) >= 3
        bits = {tuple(sorted((a, b))) for a, b in zip(x, y) if a != b}
        assert len(bits) >= 2
    print(len(words), "injective length-five polynomial rows passed")


if __name__ == "__main__":
    check_constants()
    check_arrays()
    check_polynomials()
