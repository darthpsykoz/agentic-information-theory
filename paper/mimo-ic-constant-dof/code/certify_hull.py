#!/usr/bin/env python3
"""Rigorous two-sided certification of the per-user DoF value d(K, M, N).

Notation (as in the manuscript).  A pair (x, y) of integers, 0 <= x <= M,
0 <= y <= N, is *attainable* if for generic cross links H_ji (i != j) there are
subspaces V_i (dim x) of C^M and W_j (dim y) of C^N with H_ji V_i in W_j.
f is the lower convex envelope of the attainable pairs on [0, M] and
d = max{x in [0, M] : x + f(x) <= N}.

Two rigorous certificates are computed, both in exact integer/rational
arithmetic (no floating point anywhere):

  * Lower bound d_lo <= d.  (x, y) is certified attainable if the Jacobian
    map  (da_i, db_j) -> ((H_ji)_LR da_i - db_j (H_ji)_UL)_{i != j}  has full row
    rank K(K-1)x(N-y) at an integer point (Proposition 3(3) of the manuscript).  The
    rank is computed modulo the Mersenne prime p = 2^61 - 1 with exact Python
    integers.  Full rank mod p implies full rank over Q, so each "attainable"
    verdict is a proof.  Certified points can only *raise* the computed hull
    relative to the true one, hence d_lo <= d.  (Random integer points are
    drawn from a seeded generator; a failure to certify is never used as
    evidence of non-attainability.)

  * Upper bound d <= d_hi.  Every attainable (x, y) with 0 < x and y < N obeys
    the dimension count  x(M-x) + y(N-y) >= (K-1) x (N-y)  (Proposition 3(2)
    of the manuscript).  The lower hull of all pairs passing this count lies below f,
    hence d <= d_hi.

If d_lo == d_hi the value d is certified exactly.

Usage:
    python3 certify_hull.py            # Table II rows, full envelope search (a few min)
    python3 certify_hull.py --large    # Table II rows (4,19,50), (4,13,34), (5,4,15), (4,17,9),
                                       # (4,11,21), (5,16,31)
    python3 certify_hull.py --k3 10    # K = 3, 1 <= M, N <= 10 vs Wang-Gou-Jafar
    python3 certify_hull.py --r1 6     # K = 4, 5 Regime-1 check vs WSJ d*, M < N <= KM, M <= 6
    python3 certify_hull.py --ly 20    # K = 4, 5, all Regime-1 (M, N) with M, N <= 20 vs the
                                       # Liu-Yang quantity bound d^Quan (IEEE TSP 2016, eq. (12))
    python3 certify_hull.py --window 60  # K = 4, 5, Regime-1 (M, N), max(M, N) <= 60, outside the
                                       # WSJ small-ratio range gamma <= (K-1)/(K(K-2)), vs d^Quan
"""
import random
import sys
from fractions import Fraction as Fr
from math import ceil

PR = (1 << 61) - 1
RNG = random.Random(20261213)
TRIALS = 3


def rank_mod(rows, p=PR):
    pivots = {}
    r = 0
    for row in rows:
        row = {c: v % p for c, v in row.items() if v % p}
        while row:
            c = min(row)
            if c in pivots:
                prow = pivots[c]
                f = row[c]
                for cc, vv in prow.items():
                    nv = (row.get(cc, 0) - f * vv) % p
                    if nv:
                        row[cc] = nv
                    else:
                        row.pop(cc, None)
            else:
                inv = pow(row[c], p - 2, p)
                row = {cc: (vv * inv) % p for cc, vv in row.items()}
                pivots[c] = row
                r += 1
                break
    return r


def jacobian_full_rank(K, M, N, x, y):
    nV = (M - x) * x
    nW = (N - y) * y

    def ia(i, a, b):
        return i * nV + a * x + b

    def ib(j, a, b):
        return K * nV + j * nW + a * y + b

    rows = []
    for j in range(K):
        for i in range(K):
            if i == j:
                continue
            UL = [[RNG.randrange(1, 1 << 20) for _ in range(x)] for _ in range(y)]
            LR = [[RNG.randrange(1, 1 << 20) for _ in range(M - x)] for _ in range(N - y)]
            for r in range(N - y):
                for c in range(x):
                    row = {}
                    for t in range(M - x):
                        row[ia(i, t, c)] = LR[r][t]
                    for s in range(y):
                        row[ib(j, r, s)] = -UL[s][c]
                    rows.append(row)
    return rank_mod(rows) == len(rows)


def count_ok(K, M, N, x, y):
    """Necessary dimension count (always true on the trivial pairs)."""
    if x == 0 or y >= N:
        return True
    return x * (M - x) + y * (N - y) >= (K - 1) * x * (N - y)


_cert = {}


def certified_attainable(K, M, N, x, y):
    key = (K, M, N, x, y)
    if key not in _cert:
        if x == 0 or y >= N:
            _cert[key] = True
        elif not count_ok(K, M, N, x, y):
            _cert[key] = False
        else:
            _cert[key] = any(jacobian_full_rank(K, M, N, x, y) for _ in range(TRIALS))
    return _cert[key]


def lower_hull(points):
    pts = sorted(set(points))
    h = []
    for p in pts:
        if h and h[-1][0] == p[0]:
            continue  # sorted: keep smallest y for each x
        while len(h) >= 2:
            (x1, y1), (x2, y2) = h[-2], h[-1]
            if (y2 - y1) * (p[0] - x1) >= (p[1] - y1) * (x2 - x1):
                h.pop()
            else:
                break
        h.append(p)
    return h


def d_from_hull(h, N):
    best = Fr(0)
    for (x1, y1), (x2, y2) in zip(h, h[1:]):
        if x2 + y2 <= N:
            best = Fr(x2)
            continue
        if x1 + y1 <= N:
            s = Fr(y2 - y1, x2 - x1)
            best = x1 + (N - x1 - y1) / (1 + s)
        break
    return best


def certify(K, M, N):
    # upper hull data: least certified-attainable y for each x (binary search is
    # valid because attainability is monotone in y; a non-certified point is
    # simply treated as unknown, which only raises the hull)
    up = []
    for x in range(M + 1):
        lo, hi = 0, N
        while lo < hi:
            mid = (lo + hi) // 2
            if certified_attainable(K, M, N, x, mid):
                hi = mid
            else:
                lo = mid + 1
        up.append((x, lo))
    h_lo = lower_hull(up)            # hull of certified points  -> d_lo
    cnt = [(x, y) for x in range(M + 1) for y in range(N + 1) if count_ok(K, M, N, x, y)]
    h_hi = lower_hull(cnt)           # hull of count-feasible points -> d_hi
    return d_from_hull(h_lo, N), d_from_hull(h_hi, N), h_lo


def wgj3(M, N):
    M, N = min(M, N), max(M, N)
    if M == N:
        return Fr(M, 2)
    kap = ceil(Fr(M, N - M))
    return min(Fr(M) / (2 - Fr(1, kap)), Fr(N) / (2 + Fr(1, kap)))


def dstar(K, M, N):
    M, N = min(M, N), max(M, N)
    g = Fr(M, N)
    if g <= Fr(1, K):
        return Fr(M)
    if g <= Fr(1, K - 1):
        return Fr(N, K)
    if g <= Fr(K, K * K - K - 1):
        return Fr((K - 1) * M, K)
    return Fr((K - 1) * N, K * K - K - 1)


def liu_yang_quan(K, M, N):
    """Liu-Yang quantity bound (IEEE TSP 64(22), 2016, eqs. (12)-(13); arXiv:1309.6727v2),
    specialized to G = K cells and one user per cell: M transmit (base-station) antennas,
    N receive antennas.  Returns None outside their Region II (= Regime 1 here)."""
    G, g = K, Fr(M, N)
    cb_prev = Fr(0)                       # Region II-B: (C^B_{n-1}, C^B_n]
    for _ in range(500):
        denom = G - 1 - cb_prev
        if denom <= 0:
            break
        cb = 1 / denom
        if cb <= cb_prev:
            break
        if cb_prev < g <= cb:
            return min(M / (1 + cb_prev), N / (1 + 1 / cb))
        cb_prev = cb
    ca_prev = None                        # Region II-A: [C^A_n, C^A_{n-1})
    for _ in range(500):
        ca = Fr(G - 1) if ca_prev is None else (G - 1) - 1 / ca_prev
        if ca <= 0 or (ca_prev is not None and ca >= ca_prev):
            break
        if g >= ca and (ca_prev is None or g < ca_prev):
            return min(M / (1 + ca), N if ca_prev is None else N / (1 + 1 / ca_prev))
        ca_prev = ca
    return None


TABLE = [(2, 3, 5), (2, 5, 3), (3, 2, 3), (3, 3, 5), (3, 5, 9), (3, 7, 10),
         (4, 2, 3), (4, 2, 7), (4, 3, 8), (4, 8, 21), (4, 11, 29), (4, 29, 11)]


def certify_points(K, M, N, pts):
    """Fast variant for large cases: certify only the listed candidate vertices.
    The lower hull of {(0,0)} U {certified listed points} U {(x,N)} is >= f, so it
    still gives a rigorous lower bound d_lo; d_hi is computed as in certify()."""
    ok = [(0, 0)] + [(x, N) for x in range(M + 1)]
    for (x, y) in pts:
        if certified_attainable(K, M, N, x, y):
            ok.append((x, y))
        else:
            print("  not certified:", (x, y))
    h_lo = lower_hull(ok)
    cnt = [(x, y) for x in range(M + 1) for y in range(N + 1) if count_ok(K, M, N, x, y)]
    return d_from_hull(h_lo, N), d_from_hull(lower_hull(cnt), N), h_lo


LARGE = {(4, 19, 50): [(16, 42), (19, 50)], (4, 13, 34): [(13, 34)],
         (5, 4, 15): [(4, 15)],
         # Regime-2 configurations outside all earlier results (see liu_yang_q.py)
         (4, 17, 9): [(17, 9)], (4, 11, 21): [(11, 21)], (5, 16, 31): [(16, 31)]}


def main():
    if "--large" in sys.argv:
        for (K, M, N), pts in LARGE.items():
            lo, hi, h = certify_points(K, M, N, pts)
            print(f"{K} {M:2d} {N:2d} | {str(lo):>6} {str(hi):>6} | {'yes' if lo == hi else 'no '} | "
                  f"{str(Fr(M*N, M+N)):>7} | {str(Fr(M+N, K+1)):>6} | {h}")
            sys.stdout.flush()
        return
    if "--k3" in sys.argv:
        n = int(sys.argv[sys.argv.index("--k3") + 1])
        bad, exact = [], 0
        for M in range(1, n + 1):
            for N in range(1, n + 1):
                lo, hi, _ = certify(3, M, N)
                if lo != wgj3(M, N):
                    bad.append((M, N, lo, wgj3(M, N)))
                exact += lo == hi
        print(f"K=3, M,N<={n}: certified d_lo != WGJ value in {len(bad)} cases {bad}; "
              f"two-sided exact in {exact}/{n*n}")
        return
    if "--r1" in sys.argv:
        n = int(sys.argv[sys.argv.index("--r1") + 1])
        bad, tot = [], 0
        for K in (4, 5):
            for M in range(1, n + 1):
                for N in range(M + 1, K * M + 1):
                    if Fr(M, N) <= Fr(K - 1, K * (K - 2)):
                        tot += 1
                        lo, hi, _ = certify(K, M, N)
                        if lo != dstar(K, M, N):
                            bad.append((K, M, N, lo, dstar(K, M, N)))
                        print(f"  K={K} M={M} N={N}: d_lo={lo} d_hi={hi} d*={dstar(K, M, N)}", flush=True)
        print(f"Regime 1 (K=4,5, M<={n}): {tot} cases, certified d_lo != d* in {len(bad)}: {bad}")
        return
    if "--window" in sys.argv:
        n = int(sys.argv[sys.argv.index("--window") + 1])
        bad, tot = [], 0
        for K in (4, 5):
            for M in range(1, n + 1):
                for N in range(1, n + 1):
                    g = Fr(min(M, N), max(M, N))
                    if Fr(M, N) + Fr(N, M) <= K - 1 or g <= Fr(K - 1, K * (K - 2)):
                        continue
                    q = liu_yang_quan(K, M, N)
                    cnt = [(x, y) for x in range(M + 1) for y in range(N + 1) if count_ok(K, M, N, x, y)]
                    verts = [v for v in lower_hull(cnt) if 0 < v[0] and v[1] < N]
                    lo, hi, h = certify_points(K, M, N, verts)
                    tot += 1
                    if q is None or lo != q or hi != q:
                        bad.append((K, M, N, lo, hi, q))
                    print(f"  K={K} M={M} N={N}: d_lo={lo} d_hi={hi} dQuan={q} hull={h}", flush=True)
        print(f"Regime-1 window (K=4,5, M,N<={n}): {tot} cases, not two-sided = dQuan in {len(bad)}: {bad}")
        return
    if "--ly" in sys.argv:
        n = int(sys.argv[sys.argv.index("--ly") + 1])
        bad, tot = [], 0
        for K in (4, 5):
            for M in range(1, n + 1):
                for N in range(1, n + 1):
                    if Fr(M, N) + Fr(N, M) <= K - 1:
                        continue          # Regime 2: Corollary 1
                    q = liu_yang_quan(K, M, N)
                    tot += 1
                    lo, hi, _ = certify(K, M, N)
                    if q is None or lo != q:
                        bad.append((K, M, N, lo, q))
                    print(f"  K={K} M={M} N={N}: d_lo={lo} d_hi={hi} dQuan={q}", flush=True)
        print(f"Regime 1 (K=4,5, M,N<={n}): {tot} cases, certified d_lo != dQuan in {len(bad)}: {bad}")
        return
    print("K  M  N | d_lo  d_hi | exact | MN/(M+N) | (M+N)/(K+1) | certified hull")
    for (K, M, N) in TABLE:
        lo, hi, h = certify(K, M, N)
        print(f"{K} {M:2d} {N:2d} | {str(lo):>6} {str(hi):>6} | {'yes' if lo == hi else 'no '} | "
              f"{str(Fr(M*N, M+N)):>7} | {str(Fr(M+N, K+1)):>6} | {h}")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
