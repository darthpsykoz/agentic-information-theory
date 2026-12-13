"""Referee brute-force check (2026-12-13): for the certified order-m kernel and every x^n
(x_0 = 0), compute D(P_{Y^n|x^n} || Q^n) by explicit output enumeration and compare with
the de Bruijn walk decomposition m - #flips(x_0^m) + sum_t r(x_{t-m-1}^t), r computed by
referee_verify_exact.windows_support.  Also reports max_x D / n against rho(Q).
Usage: python3 referee_bruteforce.py m n
"""
import sys, itertools, math
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from referee_verify_exact import windows_support

m, n = int(sys.argv[1]), int(sys.argv[2])
Lq = np.load(__file__.rsplit('/', 1)[0] + f'/cert/Lq_m{m}.npy')
Q = np.exp2(-Lq.reshape(-1, 2)); Q = Q / Q.sum(axis=1, keepdims=True)
L = -np.log2(Q).reshape(-1)
R = np.zeros(2 ** (m + 2))
for wv, w, f, ys in windows_support(m):
    R[wv] = L[ys].sum() / 2 ** f - (1 if w[m] != w[m + 1] else 0)
maxerr, best = 0.0, -1e9
for xs in itertools.product((0, 1), repeat=n):
    x = (0,) + xs
    outs = {(): 1.0}
    for t in range(1, n + 1):
        new = {}
        for y, p in outs.items():
            if x[t] == x[t - 1]:
                new[y + (x[t],)] = new.get(y + (x[t],), 0) + p
            else:
                for b in (0, 1):
                    new[y + (b,)] = new.get(y + (b,), 0) + p / 2
        outs = new
    D = 0.0
    for y, p in outs.items():
        lq = m  # 2^{-m} for the first m outputs
        for t in range(m, n):
            c = 0
            for j in range(t - m, t):
                c = (c << 1) | y[j]
            lq += L[c * 2 + y[t]]
        D += p * (math.log2(p) + lq)
    flips0 = sum(x[t] != x[t - 1] for t in range(1, m + 1))
    walk = m - flips0
    for t in range(m + 1, n + 1):
        wv = 0
        for j in range(t - m - 1, t + 1):
            wv = (wv << 1) | x[j]
        walk += R[wv]
    maxerr = max(maxerr, abs(D - walk))
    best = max(best, D)
print(f'm={m} n={n}: max |D - walk decomposition| = {maxerr:.2e};  max_x D/n = {best / n:.6f}')
