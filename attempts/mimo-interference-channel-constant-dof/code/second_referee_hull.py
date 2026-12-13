#!/usr/bin/env python3
"""Second-referee, independently written implementation of the hull DoF formula
d(K,M,N) = max{x in [0,M] : x + f(x) <= N},  f = lower convex hull of the
generically attainable (input, interference) dimension pairs (x, y).

Attainability of a uniform pair (x, y), 0 < x <= M, 0 <= y < N.
  I = {(V, W, H_c) : H_ji V_i in W_j for all i != j}  is a vector bundle over
  prod Gr(x,M) x prod Gr(y,N) (fibre: linear, codim K(K-1)x(N-y)), hence
  irreducible and smooth.  pr : I -> H_c is proper, so its image is closed;
  (x,y) is attainable iff pr is dominant iff d(pr) is onto at a generic point.
  Writing V_i = colspan[I_x; a_i], W_j = colspan[I_y; b_j] near coordinate
  subspaces, the containment reads  (H_ji)_LL + (H_ji)_LR a_i - b_j (H_ji)_UL
  - b_j (H_ji)_UR a_i = 0  ((N-y) x x block).  At a_i = b_j = 0 with
  (H_ji)_LL = 0, the differential in (a, b) is
        (da_i, db_j) -> (H_ji)_LR da_i - db_j (H_ji)_UL ,
  and d(pr) is onto iff this map has full row rank K(K-1) x (N-y).
  This module builds that matrix with a *different* index layout from
  referee_hull_check.py (Kronecker form), computes rank mod a 61-bit prime with
  Python integers, and declares
     attainable      if full rank at one random point (rigorous: rank mod p
                     <= rank over Q, so the integer point is a smooth point of
                     I(Q) where pr is submersive),
     not attainable  if rank-deficient at 3 independent random points
                     (Schwartz-Zippel; one-sided error), or if the dimension
                     count K[x(M-x)+y(N-y)] < K(K-1)x(N-y) fails (rigorous).

Usage:
   python3 second_referee_hull.py            # full battery (a few minutes)
"""
import random
import sys
from fractions import Fraction as Fr
from math import ceil

PR = (1 << 61) - 1          # Mersenne prime
RNG = random.Random(20261213)


def rank_mod(rows, ncols, p=PR):
    """Rank of a list of sparse rows (dict col->val) mod p, by elimination."""
    pivots = {}                     # col -> reduced row (dict)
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


def jac_full_rank(K, M, N, x, y):
    """One random trial: is the differential of pr onto?"""
    nV = (M - x) * x
    nW = (N - y) * y
    # unknown index: da_i[a][b] (a < M-x, b < x) ; db_j[a][b] (a < N-y, b < y)
    def ia(i, a, b):
        return i * nV + a * x + b

    def ib(j, a, b):
        return K * nV + j * nW + a * y + b

    rows = []
    for j in range(K):
        for i in range(K):
            if i == j:
                continue
            UL = [[RNG.randrange(PR) for _ in range(x)] for _ in range(y)]
            LR = [[RNG.randrange(PR) for _ in range(M - x)] for _ in range(N - y)]
            # equation (r, c), r < N-y, c < x :
            #   sum_t LR[r][t] da_i[t][c] - sum_s db_j[r][s] UL[s][c] = dH
            for r in range(N - y):
                for c in range(x):
                    row = {}
                    for t in range(M - x):
                        row[ia(i, t, c)] = LR[r][t]
                    for s in range(y):
                        row[ib(j, r, s)] = (-UL[s][c]) % PR
                    rows.append(row)
    return rank_mod(rows, K * (nV + nW)) == len(rows)


_cache = {}


def attainable(K, M, N, x, y):
    key = (K, M, N, x, y)
    if key in _cache:
        return _cache[key]
    if x == 0 or y >= N:
        res = True
    elif K * (x * (M - x) + y * (N - y)) < K * (K - 1) * x * (N - y):
        res = False
    else:
        res = any(jac_full_rank(K, M, N, x, y) for _ in range(3))
    _cache[key] = res
    return res


def gmin(K, M, N, x):
    """min attainable y at input dimension x (attainability is monotone in y)."""
    lo, hi = 0, N          # y = N always attainable
    while lo < hi:
        mid = (lo + hi) // 2
        if attainable(K, M, N, x, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def hull(points):
    pts = sorted(points)
    h = []
    for p in pts:
        while len(h) >= 2:
            (x1, y1), (x2, y2) = h[-2], h[-1]
            # remove h[-1] if it lies on or above segment h[-2] -> p
            if (y2 - y1) * (p[0] - x1) >= (p[1] - y1) * (x2 - x1):
                h.pop()
            else:
                break
        h.append(p)
    return h


def formula(K, M, N):
    pts = [(x, gmin(K, M, N, x)) for x in range(M + 1)]
    h = hull(pts)
    # d = max{x : x + f(x) <= N}; x + f(x) strictly increasing
    best = Fr(0)
    for (x1, y1), (x2, y2) in zip(h, h[1:]):
        if x2 + y2 <= N:
            best = Fr(x2)
            continue
        if x1 + y1 <= N:
            # solve x + y1 + s (x - x1) = N
            s = Fr(y2 - y1, x2 - x1)
            best = x1 + (N - x1 - y1) / (1 + s)
        break
    return best, h


def wgj3(M, N):
    """Wang-Gou-Jafar 3-user per-user DoF (M <= N; symmetric otherwise)."""
    M, N = min(M, N), max(M, N)
    if M == N:
        return Fr(M, 2)
    kap = ceil(Fr(M, N - M))
    return min(Fr(M) / (2 - Fr(1, kap)), Fr(N) / (2 + Fr(1, kap)))


def jf2(M, N):
    return Fr(min(2 * M, 2 * N, max(M, N)), 2)


def dstar(K, M, N):
    """WSJ Definition 1 (M = min, N = max), valid for M/N <= (K-1)/(K(K-2))."""
    M, N = min(M, N), max(M, N)
    g = Fr(M, N)
    if g <= Fr(1, K):
        return Fr(M)
    if g <= Fr(1, K - 1):
        return Fr(N, K)
    if g <= Fr(K, K * K - K - 1):
        return Fr((K - 1) * M, K)
    return Fr((K - 1) * N, K * K - K - 1)


def main():
    fails = []
    # 1. K = 2 and K = 3 exact values
    for M in range(1, 9):
        for N in range(1, 9):
            d2, _ = formula(2, M, N)
            if d2 != jf2(M, N):
                fails.append(("JF", M, N, d2, jf2(M, N)))
            d3, _ = formula(3, M, N)
            if d3 != wgj3(M, N):
                fails.append(("WGJ", M, N, d3, wgj3(M, N)))
    print("K=2,3 (M,N<=8) mismatches:", [f for f in fails if f[0] in ("JF", "WGJ")])

    # 2. structural sanity: monotone in M, N; nonincreasing in K; reciprocity
    vals = {}
    for K in (3, 4, 5):
        for M in range(1, 8):
            for N in range(1, 8):
                vals[(K, M, N)] = formula(K, M, N)[0]
    bad = []
    for (K, M, N), v in vals.items():
        if (K, M + 1, N) in vals and vals[(K, M + 1, N)] < v:
            bad.append(("monoM", K, M, N))
        if (K, M, N + 1) in vals and vals[(K, M, N + 1)] < v:
            bad.append(("monoN", K, M, N))
        if (K + 1, M, N) in vals and vals[(K + 1, M, N)] > v:
            bad.append(("monoK", K, M, N))
        if vals[(K, N, M)] != v:
            bad.append(("recip", K, M, N, v, vals[(K, N, M)]))
        if v > wgj3(M, N):
            bad.append(("aboveWGJ", K, M, N))
        if v < Fr(M * N, M + N):
            bad.append(("belowGMK", K, M, N))
    print("structural violations (K=3..5, M,N<=7):", bad)

    # 3. WSJ Lemma 4 outer bound d <= d* and Thm 4 value in Regime 1
    r1 = []
    for K in (4, 5):
        for M in range(1, 13):
            for N in range(M + 1, 30):
                if Fr(M, N) <= Fr(K - 1, K * (K - 2)) and N <= 3 * M + 12:
                    v = formula(K, M, N)[0]
                    if v != dstar(K, M, N):
                        r1.append((K, M, N, v, dstar(K, M, N)))
    print("Regime-1 d* mismatches (K=4,5):", r1)

    # 4. specific points
    for (K, M, N) in [(4, 2, 3), (4, 3, 8), (4, 5, 13), (4, 7, 18), (4, 8, 21),
                      (4, 11, 29), (4, 19, 50), (4, 13, 34), (5, 4, 15),
                      (5, 15, 4), (4, 6, 16), (3, 7, 10), (6, 3, 7), (4, 29, 11)]:
        v, h = formula(K, M, N)
        print((K, M, N), "d =", v, " decomposition", Fr(M * N, M + N),
              " counting", Fr(M + N, K + 1), " hull", h)
        sys.stdout.flush()


if __name__ == "__main__":
    main()
