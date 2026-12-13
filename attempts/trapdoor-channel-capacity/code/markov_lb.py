"""Information rates of order-m Markov inputs on the trapdoor channel (Claim 6).

Joint chain Z_t = (C_t, S_t): C_t = last m inputs (bit 0 = most recent), S_t = ball.
For the stationary chain:
    H(Y_n | Y^{n-1}, Z_0) <= H(Y) rate <= H(Y_n | Y^{n-1})          (standard HMM sandwich)
    H(Y|X) rate = P(S_{t-1} != X_t)                                   (exact)
so  LB_n := H(Y_n|Y^{n-1},Z_0) - P(mismatch) <= I_rate(X;Y) <= C_TD.
All quantities are evaluated by exhaustive enumeration of output strings.
"""
import numpy as np

LN2 = np.log(2.0)


def stationary_Z(P, m):
    """P[c, x] = P(X=x | context c).  Returns pi[c, s] (float linear solve)."""
    nc = 1 << m
    N = 2 * nc
    T = np.zeros((N, N))
    for z in range(N):
        e = np.zeros((nc, 2)); e[z >> 1, z & 1] = 1.0
        T[z] = step_measure(e[None], P, m).sum(0)[0].reshape(-1)
    A = T.T - np.eye(N)
    A[-1] = 1.0
    b = np.zeros(N); b[-1] = 1.0
    pi = np.linalg.solve(A, b)
    pi = np.maximum(pi, 0)
    return (pi / pi.sum()).reshape(nc, 2)


def step_measure(A, P, m):
    """A[..., c, s] (measure).  Returns B[y, ..., c', s'] after one channel use."""
    nc = 1 << m
    sh = A.shape[:-2]
    B = np.zeros((2,) + sh + (nc, 2))
    A4 = A.reshape(sh + (2, nc // 2, 2))               # (top bit, low bits, s)
    Bv = B.reshape((2,) + sh + (nc // 2, 2, 2))        # (y, ..., low, x, s')
    for x in (0, 1):
        px = P[:, x].reshape(2, nc // 2)               # (top, low)
        W = A4 * px[..., None]                         # weight of choosing x
        W = W.sum(-3)                                  # sum over dropped top bit -> (..., low, s)
        # s == x: y = s = x, s' = s
        Bv[x][..., x, x] += W[..., x]
        # s != x: y = s (s' = x) w.p. 1/2 ; y = x (s' = s) w.p. 1/2
        s = 1 - x
        Bv[s][..., x, x] += 0.5 * W[..., s]
        Bv[x][..., x, s] += 0.5 * W[..., s]
    return B


def mismatch_rate(P, m, pi):
    nc = 1 << m
    return float((pi[:, 0] * P[:, 1]).sum() + (pi[:, 1] * P[:, 0]).sum())


def block_entropies(P, m, n, init):
    """init[c,s]: initial measure (point mass or stationary).  Returns [H(Y^t)]_{t=0..n} in bits."""
    A = init[None].copy()                              # (num_seq, nc, 2)
    H = [0.0]
    for t in range(n):
        B = step_measure(A, P, m)                      # (2, N, nc, 2)
        A = B.reshape((-1,) + B.shape[-2:])
        p = A.sum((1, 2))
        p = p[p > 0]
        H.append(float(-(p * np.log2(p)).sum()))
    return H


def sandwich(P, m, n):
    """Returns (lower, upper) bounds on the information rate of the stationary input P."""
    pi = stationary_Z(P, m)
    mis = mismatch_rate(P, m, pi)
    Hs = block_entropies(P, m, n, pi)
    upper = Hs[n] - Hs[n - 1]
    low = 0.0
    nc = 1 << m
    for c in range(nc):
        for s in range(2):
            if pi[c, s] <= 0:
                continue
            init = np.zeros((nc, 2)); init[c, s] = 1.0
            Hz = block_entropies(P, m, n, init)
            low += pi[c, s] * (Hz[n] - Hz[n - 1])
    return low - mis, upper - mis, mis
