"""Deterministic (belief-state) window bound -- see "Dead ends" in the attempt file.

Key identity: given the inputs, the ball law evolves deterministically,
    beta_{t} := P(S_t = 1 | x^t) = (beta_{t-1} + x_t) / 2,
so beta_t = sum_{j>=0} x_{t-j} 2^{-j-1} (+ 2^{-t} s_0).  Hence for a window starting after
past inputs p_1..p_m (p_m most recent), beta lies in [B, B + 2^-m] with
B = sum_j p_{m+1-j} 2^{-j}, and the per-window cost
    c(beta, x^k) = beta*g(1,x^k) + (1-beta)*g(0,x^k) - [beta*(1-x_1) + (1-beta)*x_1]
is affine in beta.  The bound is the maximum cycle mean of the de Bruijn graph of order
m+k-1 with edge weights max_{beta in [B,B+2^-m]} c(beta, x^k).

Edge / string index: w = (p_1..p_m, x_1..x_k) in time order, p_1 the MSB.
"""
import numpy as np
from window_dual import channel_backward


def bitrev(v, m):
    r = np.zeros_like(v)
    for j in range(m):
        r |= ((v >> j) & 1) << (m - 1 - j)
    return r


def edge_costs_float(ell, k, m):
    """Return (c_lo, c_hi): costs at beta = B and beta = B + 2^-m, arrays of length 2^(m+k)."""
    g = channel_backward(ell, k)
    K = 1 << k
    g0, g1 = g[:K], g[K:]
    x = np.arange(K)
    x1 = (x >> (k - 1)) & 1
    # c(beta) = a + beta * s
    a = g0 - x1                     # beta = 0: mismatch iff x1 = 1
    s = (g1 - g0) - (1 - x1) + x1   # slope
    p = np.arange(1 << m)
    B = bitrev(p, m) / float(1 << m)
    lo = a[None, :] + B[:, None] * s[None, :]
    hi = lo + s[None, :] / float(1 << m)
    return lo.reshape(-1), hi.reshape(-1)


def max_cycle_mean(c, nbits, iters=100000, tol=1e-13, phi0=None):
    """c: weights of edges w in {0,1}^nbits (node = first nbits-1 bits, next = last nbits-1).
    Damped max-plus value iteration.  Returns (rho_cert, phi)."""
    N = 1 << (nbits - 1)
    mask = N - 1
    phi = np.zeros(N) if phi0 is None else phi0.copy()
    cc = c.reshape(N, 2)
    nxt = ((np.arange(N) << 1) & mask)  # next node for action 0; +1 for action 1
    for it in range(iters):
        T = np.maximum(cc[:, 0] + phi[nxt], cc[:, 1] + phi[nxt | 1])
        d = T - phi
        if d.max() - d.min() < tol:
            break
        phi = 0.5 * phi + 0.5 * (T - T[0])
    T = np.maximum(cc[:, 0] + phi[nxt], cc[:, 1] + phi[nxt | 1])
    return (T - phi).max(), phi, it
