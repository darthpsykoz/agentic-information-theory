"""Numerical checks for
attempts/secure-network-coding-general-wiretap/2026-12-12-claude-opus-5-5-source-taps-single-sink.md

Part A (Claim 1): for random unit-capacity DAGs with one sink and random wiretap
families made of source out-edges, build the linear code of Claim 1 over F_p
(p = 1000003) and check exactly (modular rank computations) that
  * the rate equals U := min_Z maxflow(G - Z), computed independently by networkx,
  * the sink decodes M with zero error,
  * col(B_Z) is contained in col(C_Z) for every Z (perfect secrecy, uniform key).
Part B (Claim 3): for the 4-participant path access structure network,
  * an exact rational Shannon-inequality certificate for H(X2)+H(X3) >= 3H(S)
    modulo the decoding/secrecy constraint terms (so it survives weak secrecy),
  * an exhaustive check of a binary rate-2/3 code (zero error, perfect secrecy).

Run: python3 source_taps_single_sink.py     (seed 20261212, 300 random instances)
"""
import itertools
import random
from collections import Counter
from fractions import Fraction

import networkx as nx
from scipy.optimize import linprog

P = 1000003


def _reduce(rows, ncol, p=P):
    M = [list(r) for r in rows]
    pivcols, r = [], 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [(v * inv) % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        pivcols.append(c)
        r += 1
        if r == len(M):
            break
    return M, pivcols


def rank_mod(vectors):
    """rank of a list of equal-length vectors over F_P"""
    vectors = [v for v in vectors]
    if not vectors or not vectors[0]:
        return 0
    return len(_reduce(vectors, len(vectors[0]))[1])


def nullspace_mod(rows, ncol):
    M, pivcols = _reduce(rows, ncol)
    basis = []
    for fc in [c for c in range(ncol) if c not in pivcols]:
        x = [0] * ncol
        x[fc] = 1
        for i, pc in enumerate(pivcols):
            x[pc] = (-M[i][fc]) % P
        basis.append(x)
    return basis


def apply(T, x):
    return [sum(a * b for a, b in zip(row, x)) % P for row in T]


def maxflow(V, edges, removed, s, t):
    G = nx.DiGraph()
    G.add_nodes_from(range(V))
    for idx, (u, v) in enumerate(edges):
        if idx in removed:
            continue
        if G.has_edge(u, v):
            G[u][v]['capacity'] += 1
        else:
            G.add_edge(u, v, capacity=1)
    return nx.maximum_flow_value(G, s, t)


def random_instance(rng):
    V = rng.randint(4, 8)
    s, t = 0, V - 1
    N = rng.randint(2, 6)
    edges = [(s, rng.randint(1, V - 1)) for _ in range(N)]  # source out-edges = indices 0..N-1
    for _ in range(rng.randint(V, 3 * V)):
        u = rng.randint(1, V - 2)
        edges.append((u, rng.randint(u + 1, V - 1)))
    fam = [frozenset(i for i in range(N) if rng.random() < 0.4) for _ in range(rng.randint(1, 5))]
    return V, s, t, N, edges, fam


def part_A(trials=300, seed=20261212):
    rng = random.Random(seed)
    stats = dict(checked=0, beats_universal=0, zero_flow=0)
    for _ in range(trials):
        V, s, t, N, edges, fam = random_instance(rng)
        F_true = maxflow(V, edges, set(), s, t)
        U = min(maxflow(V, edges, set(Z), s, t) for Z in fam)
        if F_true == 0:
            stats['zero_flow'] += 1
            continue
        kern = {i: [1 if j == i else 0 for j in range(N)] for i in range(N)}
        for idx in sorted(range(N, len(edges)), key=lambda i: edges[i][0]):  # nodes are topologically numbered
            u = edges[idx][0]
            vec = [0] * N
            for jdx, (a, b) in enumerate(edges):
                if b == u:
                    c = rng.randrange(P)
                    vec = [(x + c * y) % P for x, y in zip(vec, kern[jdx])]
            kern[idx] = vec
        T = [kern[i] for i, (a, b) in enumerate(edges) if b == t]
        F = rank_mod(T)
        assert F == F_true, (F, F_true)
        sd = F - U                                   # key image dimension at the sink
        Wcols = [[rng.randrange(P) for _ in range(N)] for _ in range(sd)]
        TW = [apply(T, w) for w in Wcols]            # generators of S
        # Q = {x : T x in S}: nullspace of [T | -TW] projected on x
        big = [T[i] + [(-tw[i]) % P for tw in TW] for i in range(len(T))]
        Q = [vec[:N] for vec in nullspace_mod(big, N + sd)]
        B = [[rng.randrange(P) for _ in range(N)] for _ in range(U)]
        TB = [apply(T, b) for b in B]
        TQ = [apply(T, q) for q in Q]
        dec_ok = rank_mod(TB) == U and rank_mod(TB + TQ) == U + rank_mod(TQ)
        sec_ok = all(rank_mod([[q[i] for i in sorted(Z)] for q in Q] + [[b[i] for i in sorted(Z)] for b in B])
                     == rank_mod([[q[i] for i in sorted(Z)] for q in Q]) for Z in fam if Z)
        assert dec_ok and sec_ok, ('construction failed', edges, fam)
        stats['checked'] += 1
        if U > max(0, F - max(len(Z) for Z in fam)):
            stats['beats_universal'] += 1
    return stats


# ---------------- Part B: path access structure on 4 participants ----------------
NV = 5  # index 0 = secret S, 1..4 = shares X1..X4
SUBSETS = [frozenset(c) for r in range(1, NV + 1) for c in itertools.combinations(range(NV), r)]
POS = {A: i for i, A in enumerate(SUBSETS)}


def lin(*terms):
    v = [0] * len(SUBSETS)
    for c, A in terms:
        A = frozenset(A)
        if A:
            v[POS[A]] += c
    return v


ALL = frozenset(range(NV))
ELEM = [lin((1, ALL), (-1, ALL - {i})) for i in range(NV)]
for i, j in itertools.combinations(range(NV), 2):
    rest = [k for k in range(NV) if k not in (i, j)]
    for r in range(len(rest) + 1):
        for K in itertools.combinations(rest, r):
            K = frozenset(K)
            ELEM.append(lin((1, K | {i}), (1, K | {j}), (-1, K | {i, j}), (-1, K)))
AUTH = [frozenset(x) for x in ({1, 2}, {2, 3}, {3, 4})]
FORB = [frozenset(x) for x in ({1, 3}, {1, 4}, {2, 4})]
CONS = [lin((1, A | {0}), (-1, A)) for A in AUTH]                    # H(S | X_A)
CONS += [lin((1, {0}), (1, B), (-1, B | {0})) for B in FORB]         # I(S ; X_B)


def part_B_lp():
    obj = lin((1, {2}), (1, {3}))
    A_eq = CONS + [lin((1, {0}))]
    b_eq = [0] * len(CONS) + [1]
    res = linprog(obj, A_ub=[[-x for x in e] for e in ELEM], b_ub=[0] * len(ELEM),
                  A_eq=A_eq, b_eq=b_eq, bounds=[(None, None)] * len(SUBSETS), method='highs')
    lam = [Fraction(-x).limit_denominator(64) for x in res.ineqlin.marginals]
    mu = [Fraction(x).limit_denominator(64) for x in res.eqlin.marginals]
    rhs = [Fraction(0)] * len(SUBSETS)
    for coef, row in list(zip(lam, ELEM)) + list(zip(mu, A_eq)):
        for i, x in enumerate(row):
            rhs[i] += coef * x
    exact = rhs == [Fraction(x) for x in obj] and all(l >= 0 for l in lam)
    return res.fun, exact, mu, sum(1 for l in lam if l)


def shares(a, b, r, rp, u, up):
    return {1: (r, b ^ up), 2: (a ^ r, u, up), 3: (r, a ^ rp, b ^ u), 4: (rp, u)}


def part_B_code():
    ok_dec = ok_sec = True
    for A in AUTH:
        seen = {}
        for a, b, *k in itertools.product((0, 1), repeat=6):
            view = tuple(shares(a, b, *k)[i] for i in sorted(A))
            if seen.setdefault(view, (a, b)) != (a, b):
                ok_dec = False
    for B in FORB:
        dists = {frozenset(Counter(tuple(shares(a, b, *k)[i] for i in sorted(B))
                                   for k in itertools.product((0, 1), repeat=4)).items())
                 for a, b in itertools.product((0, 1), repeat=2)}
        ok_sec &= len(dists) == 1
    maxshare = max(len(v) for v in shares(0, 0, 0, 0, 0, 0).values())
    return ok_dec, ok_sec, maxshare


if __name__ == '__main__':
    print('Part A:', part_A())
    val, exact, mu, nz = part_B_lp()
    print('Part B LP: min H(X2)+H(X3) s.t. H(S)=1 =', val, '| exact rational certificate:', exact,
          '| nonzero elemental multipliers:', nz)
    print('  multipliers on [H(S|X12), H(S|X23), H(S|X34), I(S;X13), I(S;X14), I(S;X24), H(S)]:',
          [str(m) for m in mu])
    print('Part B code (zero error, perfect secrecy, max share bits for 2-bit secret):', part_B_code())
