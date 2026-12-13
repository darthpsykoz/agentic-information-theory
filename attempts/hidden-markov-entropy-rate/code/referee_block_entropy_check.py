"""Filter-free, recursion-free cross-check of the high-noise coefficients c_k(x).

For the binary symmetric HMP (signs; a = 1-2alpha, b = 1-2p, t = b^2) and a block of
length n, the exact Fourier expansion of the block law is
    2^n P(y^n) = 1 + g(y),   g(y) = sum_{S subset [n], |S| even >= 2} b^{|S|} a^{gap(S)} y^S,
where gap({s1<...<s2l}) = (s2-s1)+(s4-s3)+... (E[X^S] for the +-1 Markov chain).
Then  D_n := n ln2 - H(Y^n) [nats] = 2^{-n} sum_y (1+g)ln(1+g)
                                  = 2^{-n} sum_y sum_{k>=2} (-1)^k g^k / (k(k-1))
(sum_y g = 0), and the Birch upper-bound version of F is F_n := D_n - D_{n-1}
= ln2 - H(Y_n | Y^{n-1}), which decreases to F = ln2 - Hbar as n -> infinity.
We compute [t^k] F_n exactly as a polynomial in a (only even powers of b occur) and
compare it with the a-power series of c_k(a^2) from referee_poles_exact.py.
No filter, no predictor moments, no recursion are used here.

Usage: python3 referee_block_entropy_check.py N K series.json
   (series.json written by:  python3 referee_poles_exact.py K' series.json  with K' >= K)
Output: for each n <= N and k <= K the first a-degree at which [t^k]F_n and c_k(a^2) differ.
"""
import json
import sys
from fractions import Fraction
from itertools import combinations

import numpy as np

N = int(sys.argv[1])
K = int(sys.argv[2])
SER = json.load(open(sys.argv[3]))
A = 2 * N + 2  # a-degree cap (exact below this cap)


def gpoly(n, y):
    """g(y) as int64 array [l, d] = coefficient of t^l a^d (|S| = 2l), l <= K, d <= A."""
    G = np.zeros((K + 1, A + 1), dtype=np.int64)
    for l in range(1, min(K, n // 2) + 1):
        for S in combinations(range(n), 2 * l):
            gap = sum(S[2 * r + 1] - S[2 * r] for r in range(l))
            if gap > A:
                continue
            sgn = 1
            for s in S:
                sgn *= y[s]
            G[l, gap] += sgn
    return G


def mul(P, Q):
    R = np.zeros((K + 1, A + 1), dtype=np.int64)
    for l1 in range(K + 1):
        if not P[l1].any():
            continue
        for l2 in range(K + 1 - l1):
            if not Q[l2].any():
                continue
            R[l1 + l2] += np.convolve(P[l1], Q[l2])[: A + 1]
    return R


def D(n):
    """D_n as dict l -> list of Fractions (coefficients in a)."""
    Ssum = {k: np.zeros((K + 1, A + 1), dtype=object) for k in range(2, K + 1)}
    for mask in range(2 ** (n - 1)):  # y_0 = +1 by the symmetry g(y) = g(-y)
        y = [1] + [1 if (mask >> i) & 1 == 0 else -1 for i in range(n - 1)]
        G = gpoly(n, y)
        Gk = G
        for k in range(2, K + 1):
            Gk = mul(Gk, G)
            Ssum[k] += Gk.astype(object)
    out = np.zeros((K + 1, A + 1), dtype=object)
    out[:] = Fraction(0)
    for k in range(2, K + 1):
        out = out + Ssum[k] * Fraction((-1) ** k * 2, k * (k - 1) * 2 ** n)  # factor 2: symmetry
    return out


prev = None
for n in range(2, N + 1):
    Dn = D(n)
    if prev is not None:
        Fn = Dn - prev
        report = []
        for k in range(2, K + 1):
            ser = [Fraction(v) for v in SER[str(k)]]
            target = [Fraction(0)] * (A + 1)
            for e, v in enumerate(ser):
                if 2 * e <= A:
                    target[2 * e] = v
            first = None
            for d in range(A + 1):
                if Fn[k, d] != target[d]:
                    first = d
                    break
            report.append(f"k={k}: agree through a^{(first - 1) if first is not None else A}")
        print(f"n={n}: " + ";  ".join(report), flush=True)
    prev = Dn
