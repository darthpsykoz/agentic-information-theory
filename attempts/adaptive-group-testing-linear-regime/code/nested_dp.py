"""Sobel-Groll nested-procedure DP: optimal expected tests among nested procedures.

G(n): n binomial items; H(m,n): a contaminated set of size m (OR known 1) plus n binomial items.
G(n) = 1 + min_x [q^x G(n-x) + (1-q^x) H(x, n-x)]
H(1,n) = G(n)
H(m,n) = 1 + min_{1<=x<m} [ q^x(1-q^{m-x})/(1-q^m) H(m-x,n) + (1-q^x)/(1-q^m) H(x,n+m-x) ]
Usage: python3 nested_dp.py NMAX MMAX p1 p2 ...   (MMAX caps pool / contaminated-set sizes)
"""
import sys
from math import log2


def nested(N, M, p):
    q = 1 - p
    INF = float('inf')
    G = [0.0] * (N + M + 2)
    # H[m][n] for m<=M, n<=N+M
    H = [[INF] * (N + M + 2) for _ in range(M + 1)]
    # need H(x, n+m-x) with total items n+m. Process by total = m + n.
    for tot in range(0, N + 1):
        # H(m, tot-m) for m=2..min(M,tot), needs H(x, tot-x) with x<m (same total) and H(m-x, tot-m) (smaller total)
        if tot >= 1:
            H[1][tot - 1] = G[tot - 1]
        for m in range(2, min(M, tot) + 1):
            n = tot - m
            best = INF
            qm = q ** m
            for x in range(1, m):
                pn = q ** x * (1 - q ** (m - x)) / (1 - qm)
                pp = (1 - q ** x) / (1 - qm)
                v = 1 + pn * H[m - x][n] + pp * H[x][n + m - x]
                best = min(best, v)
            H[m][n] = best
        if tot >= 1:
            best = INF
            for x in range(1, min(M, tot) + 1):
                v = 1 + q ** x * G[tot - x] + (1 - q ** x) * H[x][tot - x]
                best = min(best, v)
            G[tot] = best
        # H[1][tot] = G[tot] for later use
        H[1][tot] = G[tot]
    return G


def h(p):
    return -p * log2(p) - (1 - p) * log2(1 - p)


if __name__ == '__main__':
    N, M = int(sys.argv[1]), int(sys.argv[2])
    for p in [float(a) for a in sys.argv[3:]]:
        q = 1 - p
        c = (2 - q * q) / (1 + q)
        G = nested(N, M, p)
        slope = (G[N] - G[N - 200]) / 200
        mn = min(G[n] - n * c for n in range(1, N + 1))
        print(f"p={p:.4f} G(N)/N={G[N]/N:.6f} slope={slope:.6f} pair c={c:.6f} "
              f"min_n G(n)-nc={mn:+.6f} h={h(p):.6f}")
