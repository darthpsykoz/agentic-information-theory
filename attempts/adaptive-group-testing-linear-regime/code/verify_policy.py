"""Independent check of the explicit non-nested 8-state policy ("policy Q") found by bounded_memory_dp.py.

Two independent computations, neither of which imports bounded_memory_dp.py:
  (1) EXACT: the 8 structural states, transition probabilities computed by brute-force enumeration
      of the hidden bits of the involved items, in exact rational arithmetic (Fractions); the long-run
      tests/item is 1/(pi . r) for the stationary law pi of the chain.
  (2) MONTE CARLO with real hidden bits: run the policy on N real items, infer statuses only through
      the generic OR-test logic, ASSERT every inferred status equals the truth, and count tests.

Policy Q (a,b,c,... are real items; "fresh" = untested or returned to the pool):
  E    (nothing active)                    : test 3 fresh.             -   -> E,  +  -> T
  P    ({a,b})                             : test 3 fresh.             -   -> P,  +  -> PT
  T    ({a,b,c})                           : test {a, fresh}.          -   -> P,  +  -> TD
  PT   ({a,b}, {c,d,e} disjoint)           : test {a}.                 any -> T
  TD   ({a,d}, {a,b,c})                    : test {b, fresh}.          -   -> S,  +  -> TDE
  S    ({a,d}, {a,c})  star, centre a      : test {d, fresh}.          -   -> E,  +  -> Pa
  Pa   ({c,a}, {a,d}, {d,f}) path c-a-d-f  : test {c}.                 -   -> P,  +  -> S
  TDE  ({a,d}, {b,e}, {a,b,c})             : test {d}.                 -   -> P,  +  -> TD
Usage: python3 verify_policy.py [p_num p_den] [N_montecarlo]
"""
import sys, random, itertools
from fractions import Fraction


def classify(cons):
    """cons: list of frozensets (minimal antichain).  Return (type, test set of ACTIVE items, #fresh)."""
    sizes = sorted(len(c) for c in cons)
    if not cons:
        return 'E', set(), 3
    if sizes == [2]:
        return 'P', set(), 3
    if sizes == [3]:
        a = min(cons[0])
        return 'T', {a}, 1
    if sizes == [2, 3]:
        P = [c for c in cons if len(c) == 2][0]
        T = [c for c in cons if len(c) == 3][0]
        if not (P & T):
            return 'PT', {min(P)}, 0
        if len(P & T) == 1:
            b = min(T - P)
            return 'TD', {b}, 1
    if sizes == [2, 2]:
        A, B = cons
        if len(A & B) == 1:
            a = next(iter(A & B))
            d = min(A - {a})
            return 'S', {d}, 1
    if sizes == [2, 2, 2]:
        deg = {}
        for c in cons:
            for x in c:
                deg[x] = deg.get(x, 0) + 1
        if sorted(deg.values()) == [1, 1, 2, 2]:  # path on 4 vertices
            leaf = min(x for x in deg if deg[x] == 1)
            return 'Pa', {leaf}, 0
    if sizes == [2, 2, 3]:
        Ps = [c for c in cons if len(c) == 2]
        T = [c for c in cons if len(c) == 3][0]
        if not (Ps[0] & Ps[1]) and all(len(P & T) == 1 for P in Ps):
            d = min(Ps[0] - T)
            return 'TDE', {d}, 0
    raise ValueError(f"unexpected state {cons}")


def update(cons, test, outcome):
    """Generic OR-test inference.  Returns (new minimal constraints, zeros, ones)."""
    zeros, ones = set(), set()
    cons = [frozenset(c) for c in cons]
    if outcome == 0:
        zeros |= set(test)
        cons = [c - zeros for c in cons]
    else:
        cons = cons + [frozenset(test)]
    while True:
        new1 = {next(iter(c)) for c in cons if len(c) == 1}
        assert all(len(c) > 0 for c in cons)
        if not new1:
            break
        ones |= new1
        cons = [c for c in cons if not (c & ones)]
    cons = list(set(cons))
    cons = [c for c in cons if not any(d < c for d in cons)]
    return cons, zeros, ones


# ---------- (2) Monte Carlo with real bits ----------
def montecarlo(p, N, seed=1):
    rng = random.Random(seed)
    bits = [1 if rng.random() < p else 0 for _ in range(N)]
    pool = list(range(N - 1, -1, -1))  # stack of fresh items
    cons, tests, decided = [], 0, {}
    while True:
        typ, S, j = classify(cons)
        if len(pool) < j:
            break
        F = [pool.pop() for _ in range(j)]
        test = set(S) | set(F)
        y = int(any(bits[i] for i in test))
        tests += 1
        before = set().union(*cons) if cons else set()
        cons, zeros, ones = update(cons, test, y)
        for i in zeros:
            assert bits[i] == 0, "wrong zero inference"
            decided[i] = 0
        for i in ones:
            assert bits[i] == 1, "wrong one inference"
            decided[i] = 1
        after = set().union(*cons) if cons else set()
        for i in (before | set(F)) - after - zeros - ones:
            pool.append(i)  # returned to the pool (independent Bern(p) again)
    # finish: test leftover active and pool items individually
    left = (set().union(*cons) if cons else set()) | set(pool)
    for i in left:
        tests += 1
        decided[i] = bits[i]
    assert len(decided) == N and all(decided[i] == bits[i] for i in range(N))
    return tests / N


# ---------- (1) exact chain ----------
REP = {  # representative constraint sets for each type (items 0..)
    'E': [], 'P': [{0, 1}], 'T': [{0, 1, 2}], 'PT': [{0, 1}, {2, 3, 4}],
    'TD': [{0, 3}, {0, 1, 2}], 'S': [{0, 3}, {0, 2}], 'Pa': [{2, 0}, {0, 3}, {3, 5}],
    'TDE': [{0, 3}, {1, 4}, {0, 1, 2}],
}


def exact(p):
    q = 1 - p
    types = list(REP)
    P = {t: {} for t in types}
    r = {}
    for t in types:
        cons = [frozenset(c) for c in REP[t]]
        typ, S, j = classify(cons)
        assert typ == t
        F = [100 + i for i in range(j)]
        test = set(S) | set(F)
        items = sorted(set().union(*cons) | set(F)) if cons or F else []
        tot = Fraction(0)
        dist = {}
        res = Fraction(0)
        for xs in itertools.product((0, 1), repeat=len(items)):
            x = dict(zip(items, xs))
            if not all(any(x[i] for i in c) for c in cons):
                continue
            w = Fraction(1)
            for v in xs:
                w *= p if v else q
            tot += w
            y = int(any(x[i] for i in test))
            nc, zeros, ones = update(cons, test, y)
            t2 = classify(nc)[0]
            dist[t2] = dist.get(t2, 0) + w
            res += w * (len(zeros) + len(ones))
        for t2 in dist:
            P[t][t2] = dist[t2] / tot
        r[t] = res / tot
    # stationary distribution by exact Gaussian elimination
    n = len(types)
    A = [[(P[types[j]].get(types[i], 0) - (1 if i == j else 0)) for j in range(n)] for i in range(n)]
    A[-1] = [Fraction(1)] * n
    b = [Fraction(0)] * (n - 1) + [Fraction(1)]
    M = [row[:] + [bb] for row, bb in zip(A, b)]
    for col in range(n):
        piv = next(i for i in range(col, n) if M[i][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        for i in range(n):
            if i != col and M[i][col] != 0:
                f = M[i][col] / M[col][col]
                M[i] = [a - f * c for a, c in zip(M[i], M[col])]
    pi = {types[i]: M[i][n] / M[i][i] for i in range(n)}
    return 1 / sum(pi[t] * r[t] for t in types), pi, P, r


if __name__ == '__main__':
    pn, pd = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (1, 4)
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 200000
    p = Fraction(pn, pd)
    c, pi, P, r = exact(p)
    q = 1 - p
    pair = (2 - q * q) / (1 + q)
    print(f"p = {p}: policy Q tests/item = {c} = {float(c):.10f}")
    print(f"   pairwise (2-q^2)/(1+q) = {pair} = {float(pair):.10f};  Q - pair = {float(c - pair):+.3e}")
    print("   stationary law:", {t: str(v) for t, v in pi.items()})
    mc = montecarlo(float(p), N)
    print(f"   Monte Carlo, N={N} real items, all statuses inferred correctly: tests/item = {mc:.5f}")
