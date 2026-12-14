"""NON-CERTIFIED numerics for the high-insertion constant of the Conjecture (Section V).

For an m-bit word x let H_k(x) = H(A_1 | Y, X = x, K = k), where K is the number of
missing insertions (emission length 1).  At fixed K the missing-insertion mask is
uniform over the C(m,k) masks with k ones and the inserted bits are fair, so H_k(x) is a
finite count independent of p, and
    g_m(x; q) = sum_k C(m,k) q^k (1-q)^(m-k) H_k(x),   H_0 = 0.
The q^2 coefficient is  lambda_m(x) = C(m,2) H_2(x) - m(m-1) H_1(x), and
    V_m = sum_{j in Z} Cov_U( lambda_m(X_{1:m}), lambda_m(X_{1+j:m+j}) ).
Each lag covariance is computed exactly up to float64 rounding by conditioning on the
overlap of the two windows.  The script also checks that H_1(x) does not depend on x
(so the q^1 coefficient of g_m is input-independent).

This is floating-point arithmetic for a sequence whose limit is only estimated; nothing
printed here is a certified bound.

Run:  python3 vm_numerics.py [MMAX]     (default 12; MMAX = 13 takes a few minutes)
"""
import math
import sys
from itertools import combinations

import numpy as np


def xlog2x(t):
    t = t.astype(np.float64)
    out = np.zeros_like(t)
    nz = t > 0
    out[nz] = t[nz] * np.log2(t[nz])
    return out


def Hk_table(m, k):
    data = []
    for M in combinations(range(m), k):
        Ms = set(M)
        pos, gen = 0, []
        for i in range(m):
            gen.append(pos)
            pos += 1 if i in Ms else 2
        ins = [t for t in range(pos) if t not in gen]
        noise = np.zeros(1, dtype=np.int64)
        for t in ins:
            noise = np.concatenate([noise, noise | (1 << t)])
        data.append((np.array(gen, dtype=np.int64), noise, 0 in Ms))
    denom = math.comb(m, k) * 2 ** (m - k)
    H = np.zeros(1 << m)
    for x in range(1 << (m - 1)):                     # H(x) = H(complement of x)
        bits = np.array([(x >> i) & 1 for i in range(m)], dtype=np.int64)
        keys = np.concatenate([int(np.sum(bits << g)) | nz for g, nz, _ in data])
        lab = np.concatenate([np.full(nz.size, a1, dtype=bool) for _, nz, a1 in data])
        u, inv = np.unique(keys, return_inverse=True)
        n1 = np.bincount(inv, weights=lab.astype(np.float64), minlength=u.size)
        nt = np.bincount(inv, minlength=u.size).astype(np.float64)
        val = (xlog2x(nt) - xlog2x(nt - n1) - xlog2x(n1)).sum() / denom
        H[x] = val
        H[((1 << m) - 1) ^ x] = val
    return H


def V_of(lam, m):
    mu = lam.mean()
    V = float(((lam - mu) ** 2).mean())
    for j in range(1, m):
        # x has bit i = X_{i+1}; overlap o = bits j..m-1 of window 1 = bits 0..m-j-1 of window 2
        A = lam.reshape(1 << (m - j), 1 << j).mean(axis=1)
        B = lam.reshape(1 << j, 1 << (m - j)).mean(axis=0)
        V += 2.0 * (float((A * B).mean()) - mu * mu)
    return V


if __name__ == "__main__":
    MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    print(" m        V_m        (ln 2) V_m    V_m - V_{m-1}   ratio of increments")
    prev, prev_inc = None, None
    for m in range(2, MMAX + 1):
        H1 = Hk_table(m, 1)
        assert np.ptp(H1) < 1e-12, "H_1 depends on the input word"
        H2 = Hk_table(m, 2)
        lam = math.comb(m, 2) * H2 - m * (m - 1) * H1
        V = V_of(lam, m)
        inc = None if prev is None else V - prev
        ratio = None if (inc is None or prev_inc in (None, 0)) else inc / prev_inc
        print(f"{m:2d}   {V:11.6f}   {math.log(2) * V:11.6f}   "
              f"{'' if inc is None else f'{inc:12.6f}'}   {'' if ratio is None else f'{ratio:8.4f}'}",
              flush=True)
        prev, prev_inc = V, inc
