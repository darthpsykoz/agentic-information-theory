"""Independent checker for a zero-error noiseless-BMC protocol produced by bmc_raw_policy.cpp.

Usage: python3 bmc_verify_policy.py T policy.txt

The policy maps a knowledge state S (set of input pairs consistent with the common output,
restricted to the party's own connected block) to listen-sets (A over Alice inputs, B over
Bob inputs).  For every input pair (x, y) we simulate:
    S <- connected block of the current consistent set containing (x, y)
    while S is not terminal:  Z = [x in A] * [y in B];  S <- S & (A x B) if Z else S - (A x B)
Alice's knowledge is the row of x in S (rows of distinct blocks are disjoint), Bob's the
column of y.  'terminal' = tau constant on every row and column of S, i.e. both parties know
tau.  The checker asserts that every simulated pair ends with BOTH parties' knowledge sets
giving the TRUE tau(x, y), and reports the exact average number of rounds.
Pair index p = i * nY + j as in bmc_gen.py.
"""
import sys
from fractions import Fraction
from bmc_tree import build

T = int(sys.argv[1])
Xs, Ys, P, TAU = build(T)
nX, nY = len(Xs), len(Ys)
assert P == [(i, j) for i in range(nX) for j in range(nY)]
idx = {p: k for k, p in enumerate(P)}
lines = open(sys.argv[2]).read().split('\n')
head = lines[0].split()
assert head[0] == 'g' and head[2] == 'exact', head
policy = {}
for ln in lines[1:]:
    if not ln.strip(): continue
    s, a, b = (int(t, 16) for t in ln.split())
    S = frozenset(P[k] for k in range(len(P)) if s >> k & 1)
    A = {i for i in range(nX) if a >> i & 1}; B = {j for j in range(nY) if b >> j & 1}
    assert policy.get(S, (A, B)) == (A, B)
    policy[S] = (A, B)

def block(S, p):
    rows, cols = {p[0]}, {p[1]}; grown = True
    while grown:
        grown = False
        for (i, j) in S:
            if (i in rows or j in cols) and not (i in rows and j in cols):
                rows.add(i); cols.add(j); grown = True
    return frozenset(q for q in S if q[0] in rows)

def terminal(S):
    for i in {q[0] for q in S}:
        if len({TAU[q] for q in S if q[0] == i}) > 1: return False
    for j in {q[1] for q in S}:
        if len({TAU[q] for q in S if q[1] == j}) > 1: return False
    return True

total = 0
for p in P:
    x, y = p
    S = block(frozenset(P), p); rounds = 0
    while not terminal(S):
        A, B = policy[S]
        z = (x in A) and (y in B)
        S = frozenset(q for q in S if ((q[0] in A) and (q[1] in B)) == z)
        S = block(S, p); rounds += 1
        assert rounds < 50
    alice = {TAU[q] for q in S if q[0] == x}; bob = {TAU[q] for q in S if q[1] == y}
    assert alice == {TAU[p]} and bob == {TAU[p]}, (p, alice, bob)
    total += rounds
print(f"T={T}: all {len(P)} pairs correct for both parties; total rounds {total}; "
      f"E[rounds] = {Fraction(total, len(P))} = {total/len(P):.6f}; policy states {len(policy)}")
