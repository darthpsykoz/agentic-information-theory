#!/usr/bin/env python3
"""Referee check of the 'lower convex hull' DoF formula of
2026-12-12-codex-new-r1-a.md against known exact results.

Attainability test.  (x,y) is retained iff, for generic cross links H_ji (i != j),
there are V_i in Gr(x,M), W_j in Gr(y,N) with H_ji V_i subset W_j.  The incidence
variety I = {(V,W,H)} is a vector bundle over a product of Grassmannians, hence
irreducible; (x,y) is generically attainable iff I -> H-space is dominant iff the
differential of the projection is surjective at a generic point of I.  By the
GL(M)^K x GL(N)^K action we may take V_i, W_j = coordinate subspaces and H_ji random
with zero (N-y) x x lower-left block.  Surjectivity <=> the linear map
   (dV_i, dW_j) -> ( dW_j A_ji - C_ji dV_i )_{i != j},
   A_ji = H_ji[:y,:x],  C_ji = H_ji[y:, x:]
has rank K(K-1) x (N-y).  Rank is computed exactly mod a prime p with random
integer entries: FULL rank mod p is a rigorous certificate of attainability (the
integer point is a point of I over Q); rank deficiency on all trials is a
Schwartz-Zippel (probability ~ size/p per trial) certificate of non-attainability.

Usage:  python3 referee_hull_check.py            (runs all comparisons, ~1-3 min)
"""
import sys
import random
from fractions import Fraction as Fr
from math import ceil, gcd
import numpy as np

P = 2147483629  # prime < 2^31; we reduce with Python ints via object arrays for safety
P = 1000003

def rank_mod_p(Mat, p=P):
    A = np.array(Mat, dtype=np.int64) % p
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        if r == rows:
            break
        piv = None
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        piv = r + nz[0]
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        col = A[:, c].copy()
        col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr):
            A[nzr] = (A[nzr] - (col[nzr, None] * A[r][None, :]) % p) % p
        r += 1
    return r

_cache = {}
def attainable(K, M, N, x, y, trials=2, rng=random.Random(12345)):
    """Generic attainability of uniform (x,y)."""
    key = (K, M, N, x, y)
    if key in _cache:
        return _cache[key]
    if x == 0 or y == N:
        _cache[key] = True
        return True
    ncond_per = x * (N - y)
    neq = K * (K - 1) * ncond_per
    nunk = K * (x * (M - x) + y * (N - y))
    if nunk < neq:  # rigorous dimension-count obstruction
        _cache[key] = False
        return False
    res = False
    for _ in range(trials):
        # unknown indexing
        def iV(i, a, b):  # dV_i: (M-x) x x, entry (a,b)
            return i * (x * (M - x)) + a * x + b
        offW = K * x * (M - x)
        def iW(j, a, b):  # dW_j: (N-y) x y
            return offW + j * (y * (N - y)) + a * y + b
        L = np.zeros((neq, nunk), dtype=np.int64)
        row = 0
        for j in range(K):
            for i in range(K):
                if i == j:
                    continue
                A = [[rng.randrange(P) for _ in range(x)] for _ in range(y)]          # y x x
                C = [[rng.randrange(P) for _ in range(M - x)] for _ in range(N - y)]  # (N-y) x (M-x)
                # equation entry (r, c), r < N-y, c < x:
                #   sum_t dW_j[r,t] A[t][c]  -  sum_s C[r][s] dV_i[s,c]
                for r_ in range(N - y):
                    for c in range(x):
                        for t in range(y):
                            L[row, iW(j, r_, t)] = A[t][c]
                        for s in range(M - x):
                            L[row, iV(i, s, c)] = (-C[r_][s]) % P
                        row += 1
        if rank_mod_p(L) == neq:
            res = True
            break
    _cache[key] = res
    return res

def gmin(K, M, N):
    """g(x) = least y with (x,y) attainable, x = 0..M."""
    g = []
    for x in range(M + 1):
        y = 0
        # monotone: attainable in y; binary search
        lo, hi = 0, N
        while lo < hi:
            mid = (lo + hi) // 2
            if attainable(K, M, N, x, mid):
                hi = mid
            else:
                lo = mid + 1
        g.append(lo)
    return g

def lower_hull(pts):
    pts = sorted(pts)
    h = []
    for p in pts:
        while len(h) >= 2:
            (x1, y1), (x2, y2) = h[-2], h[-1]
            if (x2 - x1) * (p[1] - y1) - (y2 - y1) * (p[0] - x1) <= 0:
                h.pop()
            else:
                break
        h.append(p)
    return h

def codex_d(K, M, N):
    g = gmin(K, M, N)
    hull = lower_hull([(x, g[x]) for x in range(M + 1)])
    # d = max x in [0,M] with x + f(x) <= N ; x+f(x) increasing
    best = Fr(0)
    for (a, b), (c, e) in zip(hull, hull[1:]):
        if c + e <= N:
            best = Fr(c)
            continue
        if a + b <= N:
            # a+t + b + s t = N, s = (e-b)/(c-a)
            s = Fr(e - b, c - a)
            t = Fr(N - a - b) / (1 + s)
            best = max(best, a + t)
        break
    if len(hull) == 1:
        best = Fr(0)
    return best, g, hull

def wgj3(MT, MR):
    M, N = min(MT, MR), max(MT, MR)
    if M == N:
        return Fr(M, 2)
    k = ceil(Fr(M, N - M))
    return min(Fr(M) / (2 - Fr(1, k)), Fr(N) / (2 + Fr(1, k)))

def dstar(K, MT, MR):
    """WSJ Def. 1 (spatially normalized, Regime 1, gamma <= (K-1)/(K(K-2)))."""
    M, N = min(MT, MR), max(MT, MR)
    g = Fr(M, N)
    if g <= Fr(1, K): return Fr(M)
    if g <= Fr(1, K - 1): return Fr(N, K)
    if g <= Fr(K, K * K - K - 1): return Fr((K - 1) * M, K)
    if g <= Fr(K - 1, K * (K - 2)): return Fr((K - 1) * N, K * K - K - 1)
    return None

def decomp(M, N):
    return Fr(M * N, M + N)

def main():
    print("== K=3 vs Wang-Gou-Jafar formula (exact converse; achievability spatially normalized) ==")
    bad = 0
    for N in range(1, 11):
        for M in range(1, 11):
            d, g, hull = codex_d(3, M, N)
            w = wgj3(M, N)
            flag = "" if d == w else "  <-- MISMATCH"
            if d != w: bad += 1
            print(f"K=3 M={M} N={N}: codex={d} ({float(d):.4f})  WGJ={w}  hull={hull}{flag}")
    print("K=3 mismatches:", bad)
    print("\n== K=4,5 vs known results (WSJ Def.1 Regime 1 / decomposition in Regime 2 / P3) ==")
    for K in (4, 5):
        for N in range(1, 10):
            for M in range(1, 10):
                d, g, hull = codex_d(K, M, N)
                ds = dstar(K, M, N)
                mn, mx = min(M, N), max(M, N)
                reg2 = (M * M + N * N) <= (K - 1) * M * N
                known = ds if ds is not None else (decomp(M, N) if reg2 else None)
                tag = "Reg1 d*" if ds is not None else ("Reg2 decomp" if reg2 else "gap regime")
                ok = "" if known is None else ("" if d == known else "  <-- MISMATCH")
                print(f"K={K} M={M} N={N}: codex={d} ({float(d):.4f}) [{tag}: {known}] decomp={decomp(M,N)} hull={hull}{ok}")
    print("\n== WSJ Theorem 2 (K=4) proved points outside codex chord range ==")
    for (M, N) in [(3, 8), (8, 21), (5, 13)]:
        d, g, hull = codex_d(4, M, N)
        print(f"K=4 M={M} N={N}: codex={d} ({float(d):.4f}) proven={decomp(M,N)} hull={hull}")

if __name__ == "__main__":
    main()
