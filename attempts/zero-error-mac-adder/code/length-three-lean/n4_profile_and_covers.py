#!/usr/bin/env python3
r"""Length-4 profile f(k) = max{|T| : (S,T) UD, |S| = k} and clique-cover certificates.

Words of {0,1}^4 are integers 0..15 (bit i = coordinate i). (S,T) is uniquely decodable iff
the base-3 sums tern(s)+tern(t) are distinct. For fixed S, a UD partner T is an independent set
of the graph G_S on 16 vertices with t ~ u iff tern(u)-tern(t) in D(S)\{0}, D(S) = tern(S)-tern(S).

Output 1: f(3), f(4), f(5), f(6) by exact branch and bound over all S of those sizes.
Output 2: for the minimal configurations (|S|,|T|) = (3,13), (4,10), (5,7) needed for
M(4) <= 36 (every pair with |S| <= |T| and |S||T| >= 37 contains one, using f(5) <= 6 to
reduce (6,7) to (5,7)), whether G_S has a clique cover with at most 12, 9, 6 cliques, and how
often the fixed-order greedy cover already suffices. A clique cover of size c proves alpha <= c,
so these covers are kernel-checkable certificates for a Lean proof of M(4) <= 36.
Runtime about 2 minutes (pure Python).
"""
import itertools

n = 4
N = 1 << n
TERN = [sum(3**i * ((k >> i) & 1) for i in range(n)) for k in range(N)]


def graph(S):
    D = {TERN[a] - TERN[b] for a in S for b in S if a != b}
    adj = [0] * N
    for t in range(N):
        for u in range(N):
            if t != u and (TERN[u] - TERN[t]) in D:
                adj[t] |= 1 << u
    return adj


def alpha(adj):
    best = 0

    def rec(c, size):
        nonlocal best
        if c == 0:
            best = max(best, size)
            return
        if size + bin(c).count("1") <= best:
            return
        v = (c & -c).bit_length() - 1
        rec(c & ~adj[v] & ~(1 << v), size + 1)
        rec(c & ~(1 << v), size)

    rec((1 << N) - 1, 0)
    return best


def greedy_cover(adj):
    unc = set(range(N))
    cl = []
    while unc:
        v = min(unc)
        c = [v]
        for u in range(N):
            if u in unc and u not in c and all(adj[u] >> w & 1 for w in c):
                c.append(u)
        cl.append(c)
        unc -= set(c)
    return cl


def min_cover(adj, limit):
    cliques = []
    for size in range(1, 6):
        for comb in itertools.combinations(range(N), size):
            if all(adj[a] >> b & 1 for a, b in itertools.combinations(comb, 2)):
                cliques.append(sum(1 << x for x in comb))
    found = None

    def rec(unc, k, used):
        nonlocal found
        if unc == 0:
            found = list(used)
            return True
        if k == 0:
            return False
        v = (unc & -unc).bit_length() - 1
        for c in cliques:
            if c >> v & 1:
                used.append(c)
                if rec(unc & ~c, k - 1, used):
                    return True
                used.pop()
        return False

    rec((1 << N) - 1, limit, [])
    return found


if __name__ == "__main__":
    prof = {}
    for k in (3, 4, 5, 6):
        prof[k] = max(alpha(graph(S)) for S in itertools.combinations(range(N), k))
    print("f(k) at n=4:", prof)
    assert prof == {3: 10, 4: 9, 5: 6, 6: 6}
    bound = {3: 12, 4: 9, 5: 6}
    for k, b in bound.items():
        tot = greedy_bad = cover_bad = 0
        for S in itertools.combinations(range(N), k):
            adj = graph(S)
            tot += 1
            if len(greedy_cover(adj)) > b:
                greedy_bad += 1
                if min_cover(adj, b) is None:
                    cover_bad += 1
        print(f"|S|={k}: {tot} sets, greedy cover > {b}: {greedy_bad}, no cover <= {b}: {cover_bad}")
        assert cover_bad == 0
