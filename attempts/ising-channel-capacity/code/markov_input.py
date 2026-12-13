"""Markov-input quantities for the Ising channel.

Input: stationary binary Markov chain of order mu with K[c] = P(X_t = 1 | X_{t-mu..t-1} = c),
c big-endian (most recent bit = least significant).  State s_t = (X_{t-mu+1..t}).
Y_t depends on (X_{t-1}, X_t) = last two bits of (s_{t-1} -> s_t) (needs mu >= 1).

For k >= 1, joint law of (S_1, Y_2..Y_{k+1}) computed exactly by forward recursion.
  birch_lower(k)  = H(Y_{k+1} | Y_2^k, S_1)   <= entropy rate  (valid Birch bound)
  birch_upper(k)  = H(Y_{k+1} | Y_2^k)        >= entropy rate
  sr_quantity(k)  = H(Y_{k+1} | Y_2^k, X_1)   (Sharov--Roth eq. (40) quantity, zeta = k)
"""
import numpy as np


def stationary_markov(K, mu, iters=100000, tol=1e-16):
    n = 2 ** mu
    s = np.arange(n)
    p1 = K[s]
    pi = np.full(n, 1.0 / n)
    for _ in range(iters):
        nxt = (s << 1) & (n - 1)
        new = np.bincount(nxt, weights=pi * (1 - p1), minlength=n) + np.bincount(nxt | 1, weights=pi * p1, minlength=n)
        if np.abs(new - pi).sum() < tol:
            return new
        pi = new
    return pi


def joint_S1_Y(K, mu, k, pi=None):
    """Returns array J[s1, y] = P(S_1 = s1, Y_2..Y_{k+1} = y), y big-endian, shape (2^mu, 2^k)."""
    n = 2 ** mu
    if pi is None:
        pi = stationary_markov(K, mu)
    s = np.arange(n)
    p1 = K[s]
    # alpha[s1, yprefix, s_t]
    alpha = np.zeros((n, 1, n))
    alpha[s, 0, s] = pi
    for t in range(k):
        new = np.zeros((n, alpha.shape[1] * 2, n))
        for a in (0, 1):
            pa = p1 if a == 1 else 1 - p1
            nxt = ((s << 1) | a) & (n - 1)
            prev_bit = s & 1
            for st in range(n):
                w = alpha[:, :, st] * pa[st]
                b = st & 1
                tgt = nxt[st]
                if b == a:
                    new[:, (np.arange(alpha.shape[1]) << 1) | a, tgt] += w
                else:
                    new[:, (np.arange(alpha.shape[1]) << 1), tgt] += 0.5 * w
                    new[:, (np.arange(alpha.shape[1]) << 1) | 1, tgt] += 0.5 * w
        alpha = new
    return alpha.sum(axis=2)


def H(p):
    p = p[p > 0]
    return float(-(p * np.log2(p)).sum())


def flip_prob(K, mu, pi=None):
    if pi is None:
        pi = stationary_markov(K, mu)
    s = np.arange(2 ** mu)
    last = s & 1
    p1 = K[s]
    return float((pi * np.where(last == 1, 1 - p1, p1)).sum())


def bounds(K, mu, k):
    pi = stationary_markov(K, mu)
    J1 = joint_S1_Y(K, mu, k, pi)
    J0 = joint_S1_Y(K, mu, k - 1, pi)
    lower = H(J1) - H(J0)
    upper = H(J1.sum(0)) - H(J0.sum(0))
    x1 = np.arange(2 ** mu) & 1
    A1 = np.stack([J1[x1 == b].sum(0) for b in (0, 1)])
    A0 = np.stack([J0[x1 == b].sum(0) for b in (0, 1)])
    sr = H(A1) - H(A0)
    f = flip_prob(K, mu, pi)
    return dict(birch_lower=lower - f, birch_upper=upper - f, sr=sr - f, flip=f)


def cond_entropy_given_s1(K, mu, k, pi=None):
    """Return (H(Y_2..Y_{k+1} | S_1), H(Y_2..Y_k | S_1), P(Y_2..Y_{k+1}) as array) using a
    per-initial-state forward recursion (memory 2^k * 2^mu)."""
    n = 2 ** mu
    if pi is None:
        pi = stationary_markov(K, mu)
    s = np.arange(n)
    p1 = K[s]
    half = n // 2
    Hk = 0.0
    Hk1 = 0.0
    Pmarg = np.zeros(2 ** k)
    for s1 in range(n):
        if pi[s1] == 0:
            continue
        alpha = np.zeros((1, n))
        alpha[0, s1] = 1.0
        prevP = None
        for t in range(k):
            Y = alpha.shape[0]
            new = np.zeros((2 * Y, n))
            new3 = new.reshape(Y, 2, n)
            for a in (0, 1):
                pa = p1 if a == 1 else 1 - p1
                Wa = alpha * pa[None, :]
                for top in (0, 1):
                    st = top * half + np.arange(half)          # states with given top bit
                    tgt = ((st << 1) | a) & (n - 1)              # injective for fixed top
                    same = (st & 1) == a
                    # stays: output = a
                    new3[:, a, tgt[same]] += Wa[:, st[same]]
                    # flips: output uniform
                    new3[:, 0, tgt[~same]] += 0.5 * Wa[:, st[~same]]
                    new3[:, 1, tgt[~same]] += 0.5 * Wa[:, st[~same]]
            alpha = new
            if t == k - 2:
                prevP = alpha.sum(axis=1)
        P = alpha.sum(axis=1)
        Hk1 += pi[s1] * H(P)
        if k >= 2:
            Hk += pi[s1] * H(prevP)
        Pmarg += pi[s1] * P
    return Hk1, Hk, Pmarg


def birch_bounds(K, mu, k):
    """Valid bracket for the information rate of the order-mu Markov input:
    lower = H(Y_{k+1}|Y_2^k,S_1) - P(flip) <= rate <= upper = H(Y_{k+1}|Y_2^k) - P(flip)."""
    pi = stationary_markov(K, mu)
    Hk1, Hk, P = cond_entropy_given_s1(K, mu, k, pi)
    f = flip_prob(K, mu, pi)
    P0 = P.reshape(-1, 2).sum(axis=1)
    return Hk1 - Hk - f, H(P) - H(P0) - f
