"""BEC check of the flat/harmonic pair (R, K, M) at exact design rate R.

rho(z) = Z^-1 sum_{j=1}^M (1 + 2/(R j)) z^j,   lambda = (1-theta) L_N + theta L_{N+1},
L_N(z) = N^-1 sum_{i=K}^{K+N-1} z^i   (exponent = number of incoming messages).

Prints: N/Z (the sufficient BEC/BMS condition is eps < N/Z), the BEC BP threshold
eps* = inf_{x in (0, 1-R/2]} x / lambda(1 - rho(1-x)) estimated on a log grid (a grid
infimum is an UPPER estimate of eps*), and the method-barrier ceiling
s_cert = q (H_{K+n+1} - H_K) / ln(1 + 1/l), where l = max edge coefficient of lambda and
n = floor(1/l) (Claim 4 of the attempt file: no s above s_cert can be certified by the
flat-telescoping inequality).  Pure numpy, float64; about two minutes on a laptop (grid of 4000 points per row).
"""
import math

import numpy as np


def H(n):
    return float(np.sum(1.0 / np.arange(1, n + 1))) if n > 0 else 0.0


def pair(R, K, M):
    q = 1 - R
    j = np.arange(1, M + 1)
    w = 1 + 2 / (R * j)
    Z = w.sum()
    Jrho = float(np.sum(w / (j + 1))) / Z
    target = Jrho / q
    JL = lambda N: (H(K + N) - H(K)) / N
    lo, hi = 1, 4 * M
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if JL(mid) >= target else (lo, mid)
    N = lo
    th = (JL(N) - target) / (JL(N) - JL(N + 1))
    lam = np.zeros(K + N + 1)          # lam[i] = coefficient of z^i
    lam[K:K + N] += (1 - th) / N
    lam[K:K + N + 1] += th / (N + 1)
    Jlam = float(np.sum(lam / np.arange(1, K + N + 2)))
    rho = np.concatenate([[0.0], w / Z])  # rho[j] = coefficient of z^j
    return q, rho, Z, N, th, lam, 1 - Jrho / Jlam


def poly(c, z):
    return np.polynomial.polynomial.polyval(z, c)


def bec_threshold(rho, lam, R, npts=4000):
    xs = np.geomspace(1e-9, 1 - R / 2, npts)
    best = 1.0
    for x in xs:
        y = 1 - poly(rho, 1 - x)
        lv = poly(lam, y)
        if lv > 0:
            best = min(best, x / lv)
    return best


if __name__ == "__main__":
    R = 0.5
    for K in [1, 3, 22]:
        for M in [10**3, 10**4, 10**5]:
            q, rho, Z, N, th, lam, Rchk = pair(R, K, M)
            l = lam.max()
            n = int(math.floor(1 / l))
            scert = q * (H(K + n + 1) - H(K)) / math.log(1 + 1 / l)
            eps = bec_threshold(rho, lam, R)
            print(f"K={K:2d} M={M:6d} N={N:6d} theta={th:.4f} rate={Rchk:.9f} "
                  f"N/Z={N / Z:.5f} eps_BEC<={eps:.5f} barrier={scert:.5f} q={q}")
