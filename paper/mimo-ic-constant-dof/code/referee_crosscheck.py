#!/usr/bin/env python3
"""Independent referee recomputation of d(K,M,N) (convex-hull DoF formula).

Written by the Pass-2 referee (2026-12-13).  Usage:
    python3 referee_crosscheck.py spot          # Table II rows except (4,19,50) (~40 s)
    python3 referee_crosscheck.py sweep 5 9     # K=2..5, M,N<=9 vs Jafar-Fakhereddin (K=2),
                                                # Wang-Gou-Jafar (K=3), Liu-Yang quantity
                                                # bound (Regime 1) and MN/(M+N) (Regime 2)
The (4,19,50) row is checked by certifying the single vertex (16,42) (1536x1536
Jacobian, full rank mod 2^31-1) plus the dimension-count upper hull.

Independent of the manuscript's certify_hull.py: different matrix layout
(column-major index of the unknowns, rows ordered (i,j) instead of (j,i)),
dense numpy elimination modulo a different prime p = 2^31 - 1, different seed.

Attainable(x,y) <=> the linear map
   (a_i, b_j) -> ( b_j U_ji - L_ji a_i )_{i != j},
   U_ji in C^{y x}, L_ji in C^{(N-y) x (M-x)},  a_i in C^{(M-x) x},  b_j in C^{(N-y) x y}
is surjective for generic blocks.  Full rank mod p at an integer point is a
proof of attainability.  Rank deficiency at TR random points is reported as
'probably not attainable' (one-sided Schwartz-Zippel evidence), and the
rigorous dimension count  x(M-x)+y(N-y) >= (K-1)x(N-y)  is used separately.
"""
import sys
import numpy as np
from fractions import Fraction as Fr
from math import ceil

P = 2147483647
rng = np.random.default_rng(777)


def rank_mod(A):
    A = A.copy() % P
    n, m = A.shape
    r = 0
    for c in range(m):
        if r == n:
            break
        piv = np.nonzero(A[r:, c])[0]
        if piv.size == 0:
            continue
        p = r + piv[0]
        if p != r:
            A[[r, p]] = A[[p, r]]
        inv = pow(int(A[r, c]), P - 2, P)
        A[r] = (A[r] * inv) % P
        rows = np.nonzero(A[:, c])[0]
        rows = rows[rows != r]
        if rows.size:
            f = A[rows, c][:, None]
            A[rows] = (A[rows] - (f * A[r][None, :]) % P) % P
        r += 1
    return r


def jac(K, M, N, x, y):
    na = (M - x) * x
    nb = (N - y) * y
    ncol = K * (na + nb)
    rows = []
    for i in range(K):
        for j in range(K):
            if i == j:
                continue
            U = rng.integers(1, 1 << 15, size=(y, x))
            L = rng.integers(1, 1 << 15, size=(N - y, M - x))
            # entry (r,c) of b_j U - L a_i ; a_i[t,c] index, b_j[r,s] index (column-major)
            blk = np.zeros(((N - y) * x, ncol), dtype=np.int64)
            for r in range(N - y):
                for c in range(x):
                    row = r * x + c
                    for t in range(M - x):
                        blk[row, i * na + c * (M - x) + t] = (-L[r, t]) % P
                    for s in range(y):
                        blk[row, K * na + j * nb + s * (N - y) + r] = U[s, c]
            rows.append(blk)
    return np.vstack(rows)


def attainable(K, M, N, x, y, TR=2):
    if x == 0 or y >= N:
        return True
    if x * (M - x) + y * (N - y) < (K - 1) * x * (N - y):
        return False
    for _ in range(TR):
        J = jac(K, M, N, x, y)
        if rank_mod(J) == J.shape[0]:
            return True
    return None  # probably not attainable (heuristic)


def hull(points):
    pts = sorted(points)
    h = []
    for p in pts:
        if h and h[-1][0] == p[0]:
            continue
        while len(h) >= 2:
            (x1, y1), (x2, y2) = h[-2], h[-1]
            if (y2 - y1) * (p[0] - x1) >= (p[1] - y1) * (x2 - x1):
                h.pop()
            else:
                break
        h.append(p)
    return h


def dval(h, N):
    for (x1, y1), (x2, y2) in zip(h, h[1:]):
        if x2 + y2 > N:
            if x1 + y1 > N:
                return Fr(x1)
            return Fr(x1) + Fr(N - x1 - y1) * (x2 - x1) / ((x2 - x1) + (y2 - y1))
    return Fr(h[-1][0])


def formula(K, M, N):
    """Returns (d_cert_lower, d_heuristic, hull_heuristic, d_count_upper)."""
    g_cert, g_heur = [], []
    for x in range(M + 1):
        # smallest certified y (binary search over certified attainability)
        lo, hi = 0, N
        while lo < hi:
            mid = (lo + hi) // 2
            if attainable(K, M, N, x, mid) is True:
                hi = mid
            else:
                lo = mid + 1
        g_cert.append((x, lo))
    h = hull(g_cert)
    cnt = [(x, y) for x in range(M + 1) for y in range(N + 1)
           if x == 0 or y >= N or x * (M - x) + y * (N - y) >= (K - 1) * x * (N - y)]
    return dval(h, N), h, dval(hull(cnt), N)


def wgj(M, N):
    M, N = min(M, N), max(M, N)
    if M == N:
        return Fr(M, 2)
    k = ceil(Fr(M, N - M))
    return min(Fr(M) / (2 - Fr(1, k)), Fr(N) / (2 + Fr(1, k)))


def jf(M, N):
    return Fr(min(2 * M, 2 * N, max(M, N)), 2)


def liu_yang_quan(G, M, N):
    """Liu-Yang (TSP 2016) quantity bound for K=1 user per cell, G cells:
    transmitters M antennas, receivers N antennas.  Returns None outside Region II."""
    g = Fr(M, N)
    # Region II-B: M/N in (C^B_{n-1}, C^B_n], C^B_0 = 0, C^B_n = 1/(G-1-C^B_{n-1})
    cb_prev = Fr(0)
    for _ in range(200):
        denom = G - 1 - cb_prev
        if denom <= 0:
            break
        cb = 1 / denom
        if cb <= cb_prev:
            break
        if cb_prev < g <= cb:
            return min(M / (1 + cb_prev), N / (1 + 1 / cb))
        cb_prev = cb
    # Region II-A: M/N in [C^A_n, C^A_{n-1}), C^A_0 = inf, C^A_n = (G-1) - 1/C^A_{n-1}
    ca_prev = None  # infinity
    for _ in range(200):
        ca = Fr(G - 1) if ca_prev is None else (G - 1) - 1 / ca_prev
        if ca <= 0 or (ca_prev is not None and ca >= ca_prev):
            break
        if g >= ca and (ca_prev is None or g < ca_prev):
            first = M / (1 + ca)
            second = N if ca_prev is None else N / (1 + 1 / ca_prev)
            return min(first, second)
        ca_prev = ca
    return None


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "spot"
    if mode == "spot":
        for (K, M, N) in [(4, 11, 29), (4, 29, 11), (5, 4, 15), (4, 2, 7), (3, 3, 5),
                          (3, 5, 9), (3, 7, 10), (4, 3, 8), (2, 3, 5), (2, 5, 3), (4, 2, 3)]:
            d, h, up = formula(K, M, N)
            print(K, M, N, "d_lo =", d, "d_count_up =", up, "hull", h, flush=True)
    elif mode == "big":
        for (K, M, N) in [(4, 19, 50)]:
            d, h, up = formula(K, M, N)
            print(K, M, N, "d_lo =", d, "d_count_up =", up, "hull", h, flush=True)
    elif mode == "sweep":
        Kmax, Mmax = int(sys.argv[2]), int(sys.argv[3])
        bad = []
        n = 0
        for K in range(2, Kmax + 1):
            for M in range(1, Mmax + 1):
                for N in range(1, Mmax + 1):
                    d, h, up = formula(K, M, N)
                    n += 1
                    ref = None
                    if K == 2:
                        ref = jf(M, N)
                    elif K == 3:
                        ref = wgj(M, N)
                    else:
                        q = liu_yang_quan(K, M, N)
                        if q is not None:
                            ref = q
                        elif Fr(M, N) + Fr(N, M) <= K - 1:
                            ref = Fr(M * N, M + N)
                    tag = "ok" if ref is None or ref == d else "MISMATCH"
                    if tag != "ok":
                        bad.append((K, M, N, d, ref, up))
                    print(K, M, N, d, ref, up, tag, flush=True)
        print("cases", n, "mismatches", bad)
