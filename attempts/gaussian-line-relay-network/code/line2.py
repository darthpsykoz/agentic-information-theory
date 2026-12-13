#!/usr/bin/env python3
"""Two-relay Gaussian line network S=0 -> R1=1 -> R2=2 -> D=3 with all overheard links.

Companion code for
  attempts/gaussian-line-relay-network/2026-12-12-claude-opus-5-5-pooled-converses.md

Model (unit noise, unit powers; SNRs absorbed into the gains):
  Y1 = g10 X0 + Z1
  Y2 = g20 X0 + g21 X1 + Z2
  Y3 = g30 X0 + g31 X1 + g32 X2 + Z3
Symmetric point: hop SNR a (g10 = g21 = g32 = sqrt a), overheard SNR s (g20 = g30 = g31 = sqrt s).

All rates in NATS unless stated.  Functions:
  cutset(G)        Gaussian cut-set bound (max over 3x3 input correlation, min over 4 cuts)
  df_chain(G)      multi-relay decode-forward, order R1, R2 (Xie-Kumar / Kramer-Gastpar-Gupta)
  df_single(G, k)  decode-forward with only relay k active (other relay silent)
  nnc(G)           noisy network coding, independent Gaussian inputs, Gaussian quantizers
  nnc_single(G,k)  NNC with only relay k active
  df_nnc(G)        R1 decode-forward, R2 quantize (DF/NNC mixture), see attempt file
"""
import itertools
import numpy as np
from scipy.optimize import minimize

RNG = np.random.default_rng(12345)


def sym_gains(a, s):
    G = np.zeros((4, 3))  # rows: receivers 0..3 (row 0 unused), cols: transmitters 0..2
    ra, rs = np.sqrt(a), np.sqrt(s)
    G[1, 0] = ra
    G[2, 0], G[2, 1] = rs, ra
    G[3, 0], G[3, 1], G[3, 2] = rs, rs, ra
    return G


def corr_from_params(t):
    """Unit-diagonal 3x3 PSD matrix from 3 unconstrained params (Cholesky with unit rows)."""
    L = np.zeros((3, 3))
    L[0, 0] = 1.0
    th1 = np.pi * (np.tanh(t[0]) + 1) / 2  # angle in (0, pi)
    L[1, 0], L[1, 1] = np.cos(th1), np.sin(th1)
    th2 = np.pi * (np.tanh(t[1]) + 1) / 2
    ph2 = np.pi * np.tanh(t[2])
    L[2, 0] = np.cos(th2)
    L[2, 1] = np.sin(th2) * np.cos(ph2)
    L[2, 2] = np.sin(th2) * np.sin(ph2)
    return L @ L.T


def cond_cov(K, A, C):
    """Covariance of X_A given X_C for Gaussian X with covariance K."""
    A, C = list(A), list(C)
    KAA = K[np.ix_(A, A)]
    if not C:
        return KAA
    KAC = K[np.ix_(A, C)]
    KCC = K[np.ix_(C, C)]
    return KAA - KAC @ np.linalg.pinv(KCC) @ KAC.T


def mi(G, K, A, B, C, extra_noise=None):
    """I(X_A ; Y_B | X_C) in nats; Y_k = sum_j G[k,j] X_j + Z_k (+ quantization noise).

    extra_noise: dict k -> Q_k, receiver k's observation is Y_k + N(0, Q_k) (quantized version).
    """
    A, B = list(A), list(B)
    if not A or not B:
        return 0.0
    H = G[np.ix_(B, A)]
    KA = cond_cov(K, A, C)
    N = np.eye(len(B))
    if extra_noise:
        for i, k in enumerate(B):
            N[i, i] += extra_noise.get(k, 0.0)
    M = N + H @ KA @ H.T
    return 0.5 * (np.linalg.slogdet(M)[1] - np.linalg.slogdet(N)[1])


CUTS = [(0,), (0, 1), (0, 2), (0, 1, 2)]


def cut_values(G, K):
    vals = []
    for S in CUTS:
        Sc_tx = [j for j in (0, 1, 2) if j not in S]
        Sc_rx = [k for k in (1, 2, 3) if k not in S]
        vals.append(mi(G, K, S, Sc_rx, Sc_tx))
    return vals


def _maxmin(fun_terms, nparam, starts=60, seed=0):
    rng = np.random.default_rng(seed)
    best, bestx = -np.inf, None

    def negmin(x):
        return -min(fun_terms(x))

    for i in range(starts):
        x0 = rng.normal(size=nparam) * (1.5 if i else 0.0)
        r = minimize(negmin, x0, method="Nelder-Mead",
                     options=dict(xatol=1e-10, fatol=1e-13, maxiter=20000, maxfev=40000))
        r = minimize(negmin, r.x, method="Nelder-Mead",
                     options=dict(xatol=1e-12, fatol=1e-15, maxiter=20000, maxfev=40000))
        if -r.fun > best:
            best, bestx = -r.fun, r.x
    return best, bestx


def cutset(G, starts=60):
    return _maxmin(lambda t: cut_values(G, corr_from_params(t)), 3, starts)


def df_chain_terms(G, K):
    return [mi(G, K, [0], [1], [1, 2]),
            mi(G, K, [0, 1], [2], [2]),
            mi(G, K, [0, 1, 2], [3], [])]


def df_chain(G, starts=60):
    return _maxmin(lambda t: df_chain_terms(G, corr_from_params(t)), 3, starts)


def df_single(G, k, starts=30):
    """DF with relay k in {1,2} only; the other relay is silent."""
    def terms(t):
        r = np.tanh(t[0])
        K = np.eye(3)
        K[0, k] = K[k, 0] = r
        other = 3 - k
        K[other, other] = 0.0
        K[0, other] = K[other, 0] = 0.0
        return [mi(G, K, [0], [k], [k]), mi(G, K, [0, k], [3], [])]
    return _maxmin(terms, 1, starts)


def nnc_terms(G, Q, active=(1, 2)):
    """NNC rate terms (independent unit-power Gaussian inputs; silent relays have power 0)."""
    K = np.eye(3)
    for k in (1, 2):
        if k not in active:
            K[k, k] = 0.0
    out = []
    for S in CUTS:
        if any(k in S for k in (1, 2) if k not in active):
            continue
        Sc_tx = [j for j in (0, 1, 2) if j not in S]
        rx = [k for k in active if k not in S] + [3]
        val = mi(G, K, S, rx, Sc_tx, extra_noise={k: Q[k - 1] for k in active})
        pen = sum(0.5 * np.log1p(1.0 / Q[k - 1]) for k in S if k in active)
        out.append(val - pen)
    return out


def nnc(G, active=(1, 2), starts=30):
    def terms(t):
        Q = np.exp(np.clip(np.array([t[0], t[1]]), -30, 30))
        return nnc_terms(G, Q, active)
    return _maxmin(terms, 2, starts)


def df_nnc_terms(G, r01, Q2):
    """R1 decode-forward (X0, X1 correlated with coefficient r01), R2 quantizes (indep. X2).

    Rate = min{ I(X0;Y1|X1),
                I(X0,X1; Yh2, Y3 | X2),
                I(X0,X1,X2; Y3) - I(Y2; Yh2 | X0,X1,X2,Y3) }.
    """
    K = np.eye(3)
    K[0, 1] = K[1, 0] = r01
    en = {2: Q2}
    return [mi(G, K, [0], [1], [1]),
            mi(G, K, [0, 1], [2, 3], [2], extra_noise=en),
            mi(G, K, [0, 1, 2], [3], []) - 0.5 * np.log1p(1.0 / Q2)]


def df_nnc(G, starts=30):
    return _maxmin(lambda t: df_nnc_terms(G, np.tanh(t[0]), np.exp(t[1])), 2, starts)


def best_achievable(G, verbose=False, st=12):
    res = {
        "direct": 0.5 * np.log1p(G[3, 0] ** 2),
        "df_chain": df_chain(G, st)[0],
        "df_R1": df_single(G, 1, st)[0],
        "df_R2": df_single(G, 2, st)[0],
        "nnc_both": nnc(G, starts=st)[0],
        "nnc_R1": nnc(G, (1,), st)[0],
        "nnc_R2": nnc(G, (2,), st)[0],
        "df_nnc": df_nnc(G, st)[0],
    }
    if verbose:
        for k, v in res.items():
            print(f"   {k:9s} {v / np.log(2):.6f} bits")
    return max(res.values()), res


if __name__ == "__main__":
    for a, s in [(1, 1), (0.1, 0.1), (10, 10), (1, 0.25), (4, 1)]:
        G = sym_gains(a, s)
        B, _ = cutset(G)
        print(f"a={a}, s={s}: cut-set {B / np.log(2):.6f} bits;  F(a+2s) = "
              f"{0.5 * np.log2(1 + a + 2 * s):.6f}")
        best_achievable(G, verbose=True)
