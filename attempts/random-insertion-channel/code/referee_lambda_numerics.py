"""Referee numerics for the high-insertion constant V (Claim 3).

lambda_m(x) = [q^2] g_m(x; q) = C(m,2) H_2(x) - m(m-1) H_1(x), where H_k(x) is
H(A_1 | Y, x, K = k) with K the number of missing insertions (emission length 1).
At fixed K the mask is uniform and the inserted bits are fair, so H_k is a
finite count.  We print
   * an exact check that H_1(x) is the same for all x (multiset of posterior
     counts identical for every input word),
   * s_m = E_U[lambda_m(X_{1:m}) sum_i e_i],  e_i = +-1 for equal/unequal neighbours,
   * V_m = sum_j Cov_U(lambda_m(X_{1:m}), lambda_m(X_{1+j:m+j})),
   * the implied coefficient (ln 2) V_m of q^4.
Floating point (numpy float64).  This is a numerical estimate of a limit, not a
certified bound: V = lim V_m and we only see m <= MMAX.
"""
import math
import sys
from itertools import combinations

import numpy as np

MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 11


def genuine(miss, m):
    pos, out = 0, []
    for i in range(m):
        out.append(pos)
        pos += 1 if i in miss else 2
    return out, pos


def phi(t):
    t = t.astype(np.float64)
    out = np.zeros_like(t)
    nz = t > 0
    out[nz] = t[nz] * np.log2(t[nz])
    return out


def H_k_table(m, k):
    masks = [set(c) for c in combinations(range(m), k)]
    data = []
    for M in masks:
        gen, L = genuine(M, m)
        ins = [p for p in range(L) if p not in gen]
        noise = np.zeros(1, dtype=np.int64)
        for p in ins:
            noise = np.concatenate([noise, noise | (1 << p)])
        data.append((np.array(gen, dtype=np.int64), noise, 0 in M))
    denom = len(masks) * 2 ** (m - k)
    H = np.zeros(1 << m)
    sigs = {}
    for x in range(1 << (m - 1)):          # complement symmetry: H(x) = H(~x)
        keys, lab = [], []
        bits = np.array([(x >> i) & 1 for i in range(m)], dtype=np.int64)
        for gen, noise, a1 in data:
            fixed = int(np.sum(bits << gen))
            keys.append(fixed | noise)
            lab.append(np.full(noise.size, a1, dtype=bool))
        keys = np.concatenate(keys)
        lab = np.concatenate(lab)
        u, inv = np.unique(keys, return_inverse=True)
        n1 = np.bincount(inv, weights=lab.astype(np.float64), minlength=u.size)
        nt = np.bincount(inv, minlength=u.size).astype(np.float64)
        n0 = nt - n1
        val = (phi(nt) - phi(n0) - phi(n1)).sum() / denom
        H[x] = val
        H[((1 << m) - 1) ^ x] = val
        if k == 1:
            sig = tuple(sorted(zip(n0.astype(int).tolist(), n1.astype(int).tolist())))
            sigs.setdefault(sig, 0)
            sigs[sig] += 1
    return H, len(sigs)


def stats(lam, m):
    mu = lam.mean()
    idx = np.arange(1 << m)
    # e_i = +1 if x_i == x_{i+1}
    esum = np.zeros(1 << m)
    for i in range(m - 1):
        esum += np.where(((idx >> i) ^ (idx >> (i + 1))) & 1, -1.0, 1.0)
    s = float((lam * esum).mean())
    V = float(((lam - mu) ** 2).mean())
    for j in range(1, m):
        n = m + j
        allx = np.arange(1 << n, dtype=np.int64)
        a = lam[allx & ((1 << m) - 1)]
        b = lam[(allx >> j) & ((1 << m) - 1)]
        V += 2 * float((a * b).mean() - mu * mu)
    return mu, s, V


if __name__ == "__main__":
    print(" m   #H1-classes   mean(lambda)      s_m          V_m        (ln2) V_m")
    for m in range(2, MMAX + 1):
        H1, ncls = H_k_table(m, 1)
        H2, _ = H_k_table(m, 2)
        lam = math.comb(m, 2) * H2 - m * (m - 1) * H1
        mu, s, V = stats(lam, m)
        print(f"{m:2d}   {ncls:6d}   {mu:14.8f}   {s:11.8f}   {V:11.8f}   {math.log(2) * V:11.8f}", flush=True)
