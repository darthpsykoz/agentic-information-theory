#!/usr/bin/env python3
"""Mixed rank-(3,5) one-shot check (attempt 2026-12-12-claude-opus-5-5).

Question: is there a code of 16 words in G x H (strong product) with
minrk_{F_2}(G) <= 3 and minrk_{F_p}(H) <= 5 for an odd prime p?  A yes answer,
padded with two isolated vertices on the G side, would give Theta <= 5 on both sides
and alpha >= 16 + 2*5 = 26 > 25, i.e. strict supermultiplicativity at threshold 5.

Reduction (proved in the attempt file): such a code exists iff some integer weighting
w >= 0 of the 28 antiflags of PG(2,2) with sum(w) = 16 has minrk_{F_p}(F_{3,2}[w]) <= 5,
where F_{3,2}[w] is the blow-up of the mutual-incidence graph by independent sets.
Since alpha <= minrank, every such w has w(I) <= 5 on every independent set I.

Steps
  0. exhaustively show R_{3,2}(k) <= 3k for k <= 4 and R_{3,2}(5) <= 16;
  1. enumerate all weightings w with sum 16, max weight WMAX, w(I) <= 5 for all 904
     maximal independent sets I of F_{3,2}, up to the 336-element group
     GL(3,2) x (point/line duality)   [exact, exhaustive branch and bound];
  2. for each orbit representative and each prime p in PRIMES, decide by exhaustive
     backtracking whether minrk_{F_p}(F_{3,2}[w]) <= 5   [exact];
  3. for each orbit, a tabu search finds an independent set in H x H, re-verified
     exactly (rigorous lower bound on alpha(H x H), hence on Theta(H));
  4. (--square) MILP value of alpha(H_5 x H_5) (HiGHS, floating point; slow).
Usage: python3 verify_rank3_rank5_mixed.py [WMAX] [--square]
Defaults: WMAX = 16 (no restriction; weights are bounded by 5 anyway), PRIMES = 3,5,7,11.
"""
import itertools
import os
import sys
import time

import networkx as nx
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_rank3_oneshot_ip import antiflags, alpha_bruteforce  # noqa: E402

K, M = 5, 16
PRIMES = [3, 5, 7, 11]


def group_perms(AF):
    idx = {v: i for i, v in enumerate(AF)}
    app = lambda A, v: tuple(sum(A[i][j] * v[j] for j in range(3)) % 2 for i in range(3))
    mats = [[list(B[0:3]), list(B[3:6]), list(B[6:9])] for B in itertools.product(range(2), repeat=9)]
    mul = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(3)) % 2 for j in range(3)] for i in range(3)]
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    perms = []
    for A in mats:
        inv = next((B for B in mats if mul(A, B) == I3), None)
        if inv is None:
            continue
        Bt = [[inv[j][i] for j in range(3)] for i in range(3)]   # inverse transpose
        perms.append([idx[(app(A, x), app(Bt, h))] for (x, h) in AF])
        perms.append([idx[(app(Bt, h), app(A, x))] for (x, h) in AF])  # duality
    return perms


def enumerate_weightings(F, MIS, wmax, K=5, M=16):
    n = len(F)
    memb = [[i for i, I in enumerate(MIS) if v in I] for v in range(n)]
    part = []
    for v in range(n + 1):
        R = list(range(v, n)); P = []
        while R:
            Q = []
            for u in R:
                if all(not F[u, x] for x in Q):
                    Q.append(u)
            R = [u for u in R if u not in Q]
            P.append((len(Q), [i for i, I in enumerate(MIS) if set(Q) <= I]))
        part.append(P)
    cnt = [0] * len(MIS)
    w = [0] * n
    found = []

    def rec(v, total):
        if total == M:
            found.append(tuple(w)); return
        if v == n:
            return
        b = total
        for q, Is in part[v]:          # each independent class Q can still take
            b += min(K - max(cnt[i] for i in Is), wmax * q)   # <= K - (weight already in any MIS containing Q)
            if b >= M:
                break
        if b < M:
            return
        for a in range(min(wmax, M - total), 0, -1):
            if all(cnt[i] + a <= K for i in memb[v]):
                for i in memb[v]:
                    cnt[i] += a
                w[v] = a
                rec(v + 1, total + a)
                w[v] = 0
                for i in memb[v]:
                    cnt[i] -= a
        rec(v + 1, total)
    rec(0, 0)
    return found


def blowup(F, w):
    lab = [v for v in range(len(w)) for _ in range(w[v])]
    m = len(lab)
    return [[bool(F[lab[i], lab[j]]) for j in range(m)] for i in range(m)], lab


def proj_vecs(support, r, p):
    out = []
    for v in itertools.product(range(p), repeat=len(support)):
        if any(v) and next(x for x in v if x) == 1:
            w = [0] * r
            for t, val in zip(support, v):
                w[t] = val
            out.append(tuple(w))
    return out


def dot(a, b, p):
    return sum(x * y for x, y in zip(a, b)) % p


def minrank_at_most(adj, r, p):
    """Exhaustive search for x_i, h_i in F_p^r with x_i.h_i != 0 and x_i.h_j = 0 for
    distinct nonadjacent i, j.  Requires an independent set I of size r (alpha >= r);
    then WLOG x_I = h_I = standard basis (GL_r action and per-vertex scaling), and every
    other vertex has x_v, h_v supported on the coordinates of its I-neighbours."""
    n = len(adj)
    I = next((c for c in itertools.combinations(range(n), r)
              if all(not adj[a][b] for a, b in itertools.combinations(c, 2))), None)
    if I is None:
        return None
    lab = {}
    for t, v in enumerate(I):
        e = tuple(int(s == t) for s in range(r)); lab[v] = (e, e)
    dom = {}
    for v in range(n):
        if v in I:
            continue
        vecs = proj_vecs([t for t, u in enumerate(I) if adj[v][u]], r, p)
        dom[v] = [(x, h) for x in vecs for h in vecs if dot(x, h, p)]

    def rec(doms, asg):
        if not doms:
            return asg
        v = min(doms, key=lambda u: len(doms[u]))
        for (x, h) in doms[v]:
            nd = {}
            for u, D in doms.items():
                if u == v:
                    continue
                if not adj[v][u]:
                    D = [(y, g) for (y, g) in D if dot(x, g, p) == 0 and dot(y, h, p) == 0]
                    if not D:
                        break
                nd[u] = D
            else:
                res = rec(nd, {**asg, v: (x, h)})
                if res is not None:
                    return res
        return None
    res = rec(dom, {})
    if res is None:
        return None
    lab.update(res)
    # exact re-verification of the fitting matrix
    for i in range(n):
        assert dot(lab[i][0], lab[i][1], p) != 0
        for j in range(n):
            if i != j and not adj[i][j]:
                assert dot(lab[i][0], lab[j][1], p) == 0
    return lab


def square_code(H, iters=30000, seeds=3):
    """Randomized tabu search for a large independent set in H x H (strong square).
    Only the returned set matters: it is re-verified exactly, so it is a rigorous lower
    bound alpha(H x H) >= len(set) and hence Theta(H) >= sqrt(len(set))."""
    import random
    m = len(H)
    close = lambda a, b: a == b or H[a][b]
    N = m * m
    nb = [[j for j in range(N) if j != i and close(i // m, j // m) and close(i % m, j % m)]
          for i in range(N)]
    best = set()
    for seed in range(seeds):
        rnd = random.Random(seed)
        S = set(); conf = [0] * N; tabu = {}
        for it in range(iters):
            free = [v for v in range(N) if v not in S and conf[v] == 0]
            if free:
                v = rnd.choice(free); S.add(v)
                for u in nb[v]:
                    conf[u] += 1
            else:
                one = [v for v in range(N) if v not in S and conf[v] == 1 and tabu.get(v, -1) < it]
                if one and rnd.random() < 0.9:
                    v = rnd.choice(one)
                    u = next(x for x in nb[v] if x in S)
                    S.discard(u); tabu[u] = it + 7
                    for x in nb[u]:
                        conf[x] -= 1
                    S.add(v)
                    for x in nb[v]:
                        conf[x] += 1
                elif S:
                    u = rnd.choice(sorted(S)); S.discard(u); tabu[u] = it + 7
                    for x in nb[u]:
                        conf[x] -= 1
            if len(S) > len(best):
                best = set(S)
    for i, j in itertools.combinations(best, 2):       # exact verification
        a, b = divmod(i, m); c, d = divmod(j, m)
        assert not (close(a, c) and close(b, d))
    return sorted(divmod(v, m) for v in best)


def square_alpha(H):
    from scipy.optimize import Bounds, LinearConstraint, milp
    m = len(H)
    cl = list(nx.find_cliques(nx.from_numpy_array(np.array(H, dtype=int))))
    rows = []
    for C1 in cl:
        for C2 in cl:
            r = np.zeros(m * m)
            for a in C1:
                for b in C2:
                    r[a * m + b] = 1
            rows.append(r)
    res = milp(-np.ones(m * m), constraints=LinearConstraint(np.array(rows), -np.inf, 1),
               integrality=np.ones(m * m), bounds=Bounds(0, 1))
    code = [(i // m, i % m) for i in range(m * m) if round(res.x[i])]
    close = lambda a, b: a == b or H[a][b]
    for (a, b), (c, d) in itertools.combinations(code, 2):
        assert not (close(a, c) and close(b, d))
    return -res.fun, len(code), res.message


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    wmax = int(args[0]) if args else M
    AF, F = antiflags(3, 2)
    n = len(AF)
    MIS = [frozenset(I) for I in nx.find_cliques(nx.complement(nx.from_numpy_array(F.astype(int))))]
    assert len(MIS) == 904
    perms = group_perms(AF)
    assert len(perms) == 336
    for k, m in [(1, 4), (2, 7), (3, 10), (4, 13), (5, 17)]:
        t0 = time.time()
        none = enumerate_weightings(F, MIS, m, K=k, M=m)
        assert not none
        print(f"no weighting with sum {m} and alpha <= {k}: R_(3,2)({k}) <= {m - 1} "
              f"[{time.time() - t0:.1f}s]")
    t0 = time.time()
    found = enumerate_weightings(F, MIS, wmax)
    invs = []
    for pm in perms:
        ip = [0] * n
        for i, j in enumerate(pm):
            ip[j] = i
        invs.append(ip)
    orbits = sorted({min(tuple(w[ip[i]] for i in range(n)) for ip in invs) for w in found})
    print(f"weightings with sum {M}, max weight {wmax}, alpha <= {K}: {len(found)} "
          f"({len(orbits)} orbits) [{time.time() - t0:.1f}s]")
    for w in orbits:
        H, lab = blowup(F, w)
        a = alpha_bruteforce(H)
        assert a <= K
        prof = sorted(x for x in w if x)
        res = {p: minrank_at_most(H, K, p) is not None for p in PRIMES}
        sq = square_code(H)
        print(f"  orbit weights {prof}: alpha = {a}, alpha(H x H) >= {len(sq)} (verified), "
              + ", ".join(f"minrk_F{p} <= 5: {res[p]}" for p in PRIMES))
        if max(w) == 1:
            print("    square code:", sq)
    if '--square' in sys.argv:
        binary = [w for w in orbits if max(w) == 1]
        for w in binary:
            H, _ = blowup(F, w)
            print("alpha(H x H) for binary orbit:", square_alpha(H))


if __name__ == '__main__':
    main()
