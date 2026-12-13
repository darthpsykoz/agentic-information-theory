"""Check of the weight-5 profile criterion (Claim 3) and its corollary (Claim 4) of
attempts/normality-binary-linear-codes/2026-12-12-claude-opus-5-5-half-flip-lean-and-weight5-profile.md.

Codes are given by parity-check columns (ints in F_2^r).  For a coordinate i,
D (all columns) and D_{-i} (column i deleted) are coset-weight functions computed by BFS;
i is unacceptable iff max_s D(s) + D_{-i}(s) >= 2R+2 (Claim 2).

For every weight-5 codeword with support S and every i in S we also evaluate the profile
criterion: with D_O the coset-weight function of the columns outside S,
  i unacceptable  <=>  exists s with D_O(s) == R-1 and D_O(s + nu_p) >= R-2+|p|
                       for every nonzero p subset of S \\ {i}   (nu_p = sum of columns in p),
and the corollary: if C restricted to S is not all of F_2^S then every i in S is acceptable.
Usage: python3 check_w5_profile.py   (seed 2026, parameters in __main__)
"""
import itertools
import random

INF = 10 ** 9


def bfs(cols, r):
    D = [INF] * (1 << r)
    D[0] = 0
    q = [0]
    for u in q:
        for h in cols:
            v = u ^ h
            if D[v] == INF:
                D[v] = D[u] + 1
                q.append(v)
    return D


def weight5_supports(cols, n):
    return [S for S in itertools.combinations(range(n), 5)
            if cols[S[0]] ^ cols[S[1]] ^ cols[S[2]] ^ cols[S[3]] ^ cols[S[4]] == 0]


def outside_metric(cols, n, S, r):
    # C|_S = F_2^S  <=>  for each j in S some outside combination has syndrome cols[j]
    DO = bfs([cols[k] for k in range(n) if k not in S], r)
    return all(DO[cols[j]] < INF for j in S), DO


def analyse(cols, r):
    n = len(cols)
    D = bfs(cols, r)
    R = max(D)
    if R >= INF:
        return None
    unacc = {}
    for i in range(n):
        Dm = bfs([cols[k] for k in range(n) if k != i], r)
        unacc[i] = max(D[s] + Dm[s] for s in range(1 << r)) >= 2 * R + 2
    stats = dict(pairs=0, mismatches=0, unacc_on_w5=0, nonfull=0, nonfull_unacc=0, two_unacc=0)
    for S in weight5_supports(cols, n):
        full, DO = outside_metric(cols, n, S, r)
        if not full:
            stats['nonfull'] += 1
            stats['nonfull_unacc'] += sum(unacc[i] for i in S)
        if sum(unacc[i] for i in S) >= 2:
            stats['two_unacc'] += 1
        for i in S:
            rest = [j for j in S if j != i]
            subsets = []
            for m in range(1, 5):
                for p in itertools.combinations(rest, m):
                    nu = 0
                    for j in p:
                        nu ^= cols[j]
                    subsets.append((nu, m))
            crit = any(DO[s] == R - 1 and all(DO[s ^ nu] >= R - 2 + m for nu, m in subsets)
                       for s in range(1 << r))
            stats['pairs'] += 1
            stats['unacc_on_w5'] += unacc[i]
            if crit != unacc[i]:
                stats['mismatches'] += 1
    return R, stats


def report(name, cols, r):
    R, st = analyse(cols, r)
    print(name, 'R=%d' % R, st)


if __name__ == '__main__':
    # Explicit examples from 2026-12-01-gemini-4-neon-search-and-structure.md (Claim 5)
    report('[13,6,3] gemini', [0x3a, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x51, 0x25,
                               0x73, 0x71, 0x58], 7)
    report('[17,7,5] gemini', [0x013, 0x0b2, 0x2f3, 0x279, 0x335, 0x16a, 0x19d, 0x040, 0x027,
                               0x100, 0x006, 0x0a3, 0x215, 0x224, 0x0bf, 0x3f0, 0x207], 10)
    # Graham-Sloane [10,5] R=2 code (codex 2026-12-11 product construction, t=1, w=5):
    # block column v=(1111,0); outside columns all nonzero (p,q), p in {0,e1..e4}, q in {0,e5}.
    outside = [(p | q) for p in [0, 1, 2, 4, 8] for q in [0, 16] if p | q]
    report('[10,5] Graham-Sloane', [15] + outside, 5)
    # Random codes containing a weight-5 word: H = [c1..c4, c1+..+c4, identity, random]
    random.seed(2026)
    tot = dict(codes=0, pairs=0, mismatches=0, unacc_on_w5=0, nonfull=0, nonfull_unacc=0,
               two_unacc=0)
    for trial in range(3000):
        r = random.choice([6, 7, 8])
        n = random.randint(r + 4, r + 7)
        c4 = [random.randrange(1, 1 << r) for _ in range(4)]
        c5 = c4[0] ^ c4[1] ^ c4[2] ^ c4[3]
        if c5 == 0:
            continue
        cols = c4 + [c5] + [1 << t for t in range(r)] + \
            [random.randrange(1, 1 << r) for _ in range(n - 5 - r)]
        res = analyse(cols, r)
        if res is None:
            continue
        tot['codes'] += 1
        for k, v in res[1].items():
            tot[k] += v
    print('random (seed 2026, 3000 trials, r in {6,7,8}, n in [r+4, r+7]):', tot)
