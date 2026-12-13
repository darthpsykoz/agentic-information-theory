#!/usr/bin/env python3
"""Referee check for attempts/universal-polar-codes-without-chaining/2026-12-12-codex-new-r1-g.md.

Computes EXACT first-level bit-channel entropies H_i(W) = H(U_i | Y^n, U_{<i})
of an n x n binary kernel G for W = BSC(p) and W = BEC(H), H = h(p), and the
first-level compound upper bound  Rbar(G) = 1 - (1/n) sum_i max(H_i(BSC), H_i(BEC)),
which upper-bounds the SC compound rate of G for the pair (codex Claim 1/2 converse).

Exact formulas (U = X G^{-1}, so U_{<=r} is the coset of X modulo span of the
last n-r rows of G):
  * BSC: H(U_{<=r} | Y) = entropy of the distribution of the first r bits of e G^{-1},
    e the i.i.d. Bernoulli(p) noise (posterior over cosets is a shift of the
    noise-coset law).
  * BEC: H(U_{<=r} | Y) = E_E[ rank of rows E of G^{-1} restricted to first r columns ],
    E the erased set; computed via leading-pivot positions of span(rows E).
Then H_i = H(U_{<=i}|Y) - H(U_{<=i-1}|Y).

Also evaluates the codex envelope  sum_r max(F_se, F_ss)(r) - nH  against
(sigma_s - sigma_e) sqrt(n / 2 pi).

Usage: python3 first_level_envelope.py   (parameters fixed below; seed 12345)
Runtime: about a minute for n <= 18.
"""
import math
import numpy as np
from scipy.stats import norm

rng = np.random.default_rng(12345)


def h2(x):
    x = np.clip(x, 1e-300, 1 - 1e-16)
    return -(x * np.log2(x) + (1 - x) * np.log2(1 - x))


def hinv(H):
    lo, hi = 0.0, 0.5
    for _ in range(200):
        mid = (lo + hi) / 2
        if h2(mid) < H:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def gf2_inv(G):
    n = G.shape[0]
    A = np.concatenate([G.copy() % 2, np.eye(n, dtype=np.int64)], axis=1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r, c]:
                piv = r
                break
        if piv is None:
            return None
        A[[c, piv]] = A[[piv, c]]
        for r in range(n):
            if r != c and A[r, c]:
                A[r] ^= A[c]
    return A[:, n:]


def rows_to_int(M):
    # column 0 = most significant bit
    n = M.shape[1]
    w = 1 << np.arange(n - 1, -1, -1)
    return (M * w).sum(axis=1).astype(np.int64)


def bsc_profile(Minv, p):
    """H(U_{<=r}|Y) for r = 0..n under BSC(p)."""
    n = Minv.shape[0]
    rows = rows_to_int(Minv)  # row j of G^{-1}; e G^{-1} = xor of rows j with e_j=1
    N = 1 << n
    u = np.zeros(N, dtype=np.int64)
    wt = np.zeros(N, dtype=np.int64)
    for j in range(n):
        b = 1 << j
        u[b:2 * b] = u[0:b] ^ rows[j]
        wt[b:2 * b] = wt[0:b] + 1
    prob = (p ** wt) * ((1 - p) ** (n - wt))
    out = [0.0]
    for r in range(1, n + 1):
        key = u >> (n - r)
        marg = np.bincount(key, weights=prob, minlength=1 << r)
        marg = marg[marg > 0]
        out.append(float(-(marg * np.log2(marg)).sum()))
    return np.array(out)


def bec_profile(Minv, eps):
    """H(U_{<=r}|Y) = E[#pivots of span(rows E of G^{-1}) in first r columns]."""
    n = Minv.shape[0]
    rows = rows_to_int(Minv)
    N = 1 << n
    E = np.arange(N, dtype=np.int64)
    basis = np.zeros((N, n), dtype=np.int64)  # basis[:, k] has leading bit at column k
    for j in range(n):
        has = (E >> j) & 1 == 1
        v = np.where(has, rows[j], 0).astype(np.int64)
        for k in range(n):
            bit = (v >> (n - 1 - k)) & 1 == 1
            occupied = basis[:, k] != 0
            red = bit & occupied
            v = np.where(red, v ^ basis[:, k], v)
            ins = bit & ~occupied
            basis[:, k] = np.where(ins, v, basis[:, k])
            v = np.where(ins, 0, v)
    sizes = np.array([bin(x).count("1") for x in range(N)])
    prob = (eps ** sizes) * ((1 - eps) ** (n - sizes))
    piv = (basis != 0).astype(float)  # N x n
    cum = np.cumsum(piv, axis=1)  # #pivots in first r columns
    out = [0.0] + [float((prob * cum[:, r - 1]).sum()) for r in range(1, n + 1)]
    return np.array(out)


def first_level(G, H):
    Minv = gf2_inv(G)
    p = hinv(H)
    hb = np.diff(bsc_profile(Minv, p))
    he = np.diff(bec_profile(Minv, H))
    return hb, he


def random_gl(n):
    while True:
        G = rng.integers(0, 2, size=(n, n))
        if gf2_inv(G) is not None:
            return G


def envelope_excess(n, H):
    p = hinv(H)
    C = 1 - H
    ss = math.sqrt(p * (1 - p)) * math.log2((1 - p) / p)
    se = math.sqrt(H * C)
    r = np.arange(0, n)
    Fs = norm.sf((r - n * H) / (ss * math.sqrt(n)))
    Fe = norm.sf((r - n * H) / (se * math.sqrt(n)))
    return float(np.maximum(Fs, Fe).sum() - n * H), (ss - se) * math.sqrt(n / (2 * math.pi)), ss, se


if __name__ == "__main__":
    H = 0.5
    print("== Claim 2 sanity: Arikan kernel and kernel sizes; H =", H)
    G2 = np.array([[1, 0], [1, 1]])
    hb, he = first_level(G2, H)
    print("Arikan G2 BSC", hb.round(6), "BEC", he.round(6),
          "Rbar =", round(1 - np.maximum(hb, he).mean(), 6))
    print()
    print("== Random kernels: exact first-level excess  sum_i max(H_i) - nH  vs envelope")
    print(" n  trials  mean_excess  min_excess  envelope_sum  (ss-se)sqrt(n/2pi)  mean Rbar  C")
    for n in [4, 6, 8, 10, 12, 14, 16, 18]:
        trials = 20 if n <= 12 else (6 if n <= 16 else 2)
        exc = []
        rb = []
        for _ in range(trials):
            G = random_gl(n)
            hb, he = first_level(G, H)
            assert abs(hb.sum() - n * H) < 1e-8 and abs(he.sum() - n * H) < 1e-8
            M = np.maximum(hb, he)
            exc.append(M.sum() - n * H)
            rb.append(1 - M.mean())
        env, lead, ss, se = envelope_excess(n, H)
        print(f"{n:2d} {trials:6d} {np.mean(exc):11.4f} {np.min(exc):11.4f} {env:13.4f}"
              f" {lead:19.4f} {np.mean(rb):10.4f} {1-H}")
    print()
    print("== Envelope formula check at large n (pure Gaussian computation)")
    for n in [100, 1000, 10000, 100000]:
        env, lead, ss, se = envelope_excess(n, H)
        print(f"n={n:6d} envelope excess={env:10.4f}  (ss-se)sqrt(n/2pi)={lead:10.4f}  diff={env-lead:+.4f}")
    print("sigma_s =", ss, " sigma_e =", se)
