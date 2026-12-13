"""Exact small checks for the stopped inclusion-exclusion argument. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def span(xs):
    out = {0}
    for x in xs:
        out |= {y ^ x for y in out}
    return out


def subsets(xs):
    for b in range(len(xs) + 1):
        yield from combinations(xs, b)


def stop(labels):
    # Accumulate coefficients for all tests on the indexed hit set at once.
    # Labels may coincide in a quotient. Indices remain distinct.
    ids = tuple(range(len(labels)))
    p = F(39, 500)
    coeff = Counter()
    pgf = budget = tv_budget = 0
    for T in subsets(ids):
        b = len(T)
        U = span(labels[i] for i in T)
        if len(U) != 2**b:
            continue
        extra = sum(v in U for v in labels) - b
        for A in subsets(T):
            coeff[A] += (-1)**(b-len(A))
        pgf += (-p)**b
        budget += extra*p**(b+1)
        tv_budget += extra*2**(b+1)
    coeff[ids] -= 1
    assert sum(map(abs, coeff.values())) <= tv_budget
    assert abs(pgf - (1-p)**len(ids)) <= budget


def marked(q, m, n, t):
    # Compare the complete marked output law, including the identity of each hit.
    words = list(product(range(q), repeat=n))
    K = [x for x in words if sum(map(bool, x)) <= t]
    reps = [x for x in product(range(q), repeat=m)
            if any(x) and next(a for a in x if a) == 1]
    N = len(reps)
    a = F(len(K), len(words))
    obs = Counter()
    for rows in product(words, repeat=m):
        outputs = [tuple(sum(u*v for u, v in zip(x, col)) % q for col in zip(*rows))
                   for x in reps]
        obs[tuple((i, y) for i, y in enumerate(outputs) if y in K)] += 1
    tv = 1 - sum(min(F(c, len(words)**m), F(1, len(words))**len(z)*(1-a)**(N-len(z)))
                 for z, c in obs.items())
    returns = []
    for b in range(2, m+1):
        good = sum(tuple(sum(col) % q for col in zip(*xs)) in K
                   for xs in product(K, repeat=b))
        returns.append(F(good, len(K)**b))
    rho = max(returns)
    budget = sum(comb(N,b)*(2*a)**b*2*((q**b-1)//(q-1)-b)*(rho+a)
                 for b in range(2,m+1))
    assert 0 < tv <= budget
    return tv


def planted(n, t, j, b):
    # Condition on j+1 circuit hits, then b independent extension hits.
    K = [x for x in range(2**n) if x.bit_count() <= t]
    def add(xs):
        out = 0
        for x in xs:
            out ^= x
        return out

    def ret(l):
        return F(sum(add(xs) in K for xs in product(K, repeat=l)), len(K)**l)

    P = [ret(l) for l in range(j+b+1)]
    for h in range((j+1)//2+1):
        for l in range(1, b+1):
            if h+l < 2:
                continue
            both = sum(add(xs[:j]) in K and add(xs[:h]+xs[j:j+l]) in K
                       for xs in product(K, repeat=j+b))
            assert F(both, len(K)**(j+b)) <= P[j-h]*P[h+l]
    assert all(P[l] >= P[l+1] for l in range(1,j+b))
    assert min(P) >= F(len(K), 2**n)


def log_upper(x):
    # x >= 1. Bound the remaining atanh series by a geometric series.
    z = (x-1)/(x+1)
    return 2*(sum(z**i/i for i in range(1,30,2)) + z**31/(31*(1-z*z)))


def constants():
    p, beta, s = F(39,500), F(27,25), F(1001,1000)
    cost = s*log_upper(1/(1-p))
    assert beta*(1-2*p+cost) < 1
    assert beta*(1+cost) < F(117,100)
    assert beta*(2*p+s*(1+log_upper(2/s))) < 2
    # exp(2000 F(1/10)), where F is the entropy difference in the proof.
    assert (F(10)**434 * F(10,9)**3906 *
            F(3,20)**300 * F(17,20)**1700 / (3**300 * 2**340)) > 1


if __name__ == "__main__":
    constants()
    for hits in subsets(tuple(range(1,8))):
        stop(hits)
    for hits in subsets((1,1,2,2,3,3)):
        stop(hits)
    for args in [(2,3,3,1),(2,3,4,1),(2,2,7,1),(3,2,3,1)]:
        print(args, "marked TV", marked(*args))
    for j in range(2,6):
        planted(3, 1, j, 2)
    print("All exact checks passed.")
