"""Certified lower bound on C_TD from an order-m Markov input (Claim 6).

LB = sum_z pi(z) [H(Y^n | Z_0=z) - H(Y^{n-1} | Z_0=z)] - P(mismatch) - ERR.
  * transition probabilities are rounded to dyadic rationals j/2^20 (exact in float64);
  * the stationary law pi and the mismatch rate are computed EXACTLY (fractions);
  * the conditional block entropies are evaluated in float64 by exhaustive enumeration
    (nonnegative sums/products only); ERR = 1e-9 dominates the a-priori rounding-error
    bound (n+2)*gamma + summation error ~ 1e-11 derived in the attempt file.
Usage: python3 certify_lb.py P.npy n
"""
import sys
from fractions import Fraction as Fr
import numpy as np
from markov_lb import step_measure

ERR = Fr(1, 10**9)


def dyadic(P):
    p1 = np.round(P[:, 1] * 2**20) / 2**20
    return np.stack([1 - p1, p1], 1)


def exact_stationary(P, m):
    nc = 1 << m
    N = 2 * nc
    p1 = [Fr(int(round(P[c, 1] * 2**20)), 2**20) for c in range(nc)]
    T = [[Fr(0)] * N for _ in range(N)]
    for c in range(nc):
        for s in range(2):
            z = 2 * c + s
            for x in range(2):
                px = p1[c] if x else 1 - p1[c]
                if px == 0:
                    continue
                c2 = ((c << 1) | x) & (nc - 1)
                if s == x:
                    T[z][2 * c2 + s] += px
                else:
                    T[z][2 * c2 + x] += px / 2     # y = s, ball x stays
                    T[z][2 * c2 + s] += px / 2     # y = x, ball s stays
    # solve pi (T - I) = 0, sum pi = 1  (Gaussian elimination on the transpose)
    A = [[T[j][i] - (1 if i == j else 0) for j in range(N)] for i in range(N)]
    A[-1] = [Fr(1)] * N
    b = [Fr(0)] * (N - 1) + [Fr(1)]
    for col in range(N):
        piv = next(r for r in range(col, N) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]; b[col], b[piv] = b[piv], b[col]
        inv = 1 / A[col][col]
        A[col] = [a * inv for a in A[col]]; b[col] *= inv
        for r in range(N):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [a - f * c_ for a, c_ in zip(A[r], A[col])]
                b[r] -= f * b[col]
    pi = b
    # verify exactly
    for i in range(N):
        assert sum(pi[j] * T[j][i] for j in range(N)) == pi[i]
    assert all(p >= 0 for p in pi) and sum(pi) == 1
    mis = sum(pi[2 * c + s] * (p1[c] if s == 0 else 1 - p1[c]) for c in range(nc) for s in range(2))
    return pi, mis


def plogp_sum(p):
    p = p[p > 0]
    return float(-(p * np.log2(p)).sum())


def cond_block_entropy(P, m, n, z, d0):
    """H(Y^n|Z_0=z) - H(Y^{n-1}|Z_0=z) by enumeration; chunked after depth d0."""
    nc = 1 << m
    A = np.zeros((1, nc, 2)); A[0, z >> 1, z & 1] = 1.0
    for t in range(d0):
        A = step_measure(A, P, m).reshape(-1, nc, 2)
    Hn = Hn1 = 0.0
    CH = 64
    for i in range(0, A.shape[0], CH):
        B = A[i:i + CH]
        for t in range(d0, n):
            B = step_measure(B, P, m).reshape(-1, nc, 2)
            if t == n - 2:
                Hn1 += plogp_sum(B.sum((1, 2)))
        Hn += plogp_sum(B.sum((1, 2)))
    return Hn - Hn1


if __name__ == '__main__':
    P = dyadic(np.load(sys.argv[1])); n = int(sys.argv[2])
    m = int(np.log2(P.shape[0]))
    pi, mis = exact_stationary(P, m)
    d0 = max(0, n - 14)
    tot = 0.0
    for z in range(2 * (1 << m)):
        if pi[z] > 0:
            tot += float(pi[z]) * cond_block_entropy(P, m, n, z, d0)
    lb = Fr(tot) - mis - ERR
    print(f"m={m} n={n}: H(Y_n|Y^n-1,Z0) = {tot:.12f}, mismatch = {float(mis):.12f}, "
          f"certified C_TD >= {float(lb):.10f}")
