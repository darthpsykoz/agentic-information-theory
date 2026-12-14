"""Window/MDP dual upper bound on the non-feedback trapdoor capacity.

Bound (see the attempt file, Claim 1):
    C_TD <= rho(ell, h) := max_{b, x_1..x_k} [ g_ell(b,x^k) - 1{b != x_1}
                                              + E h(sigma') - h(sigma) ]
where
  * ell(y^k) = -log2 q(y_k | y^{k-1}) for a (sub-)conditional pmf q,
  * g_ell(b,x^k) = E[ell(Y^k) | entering ball b, window inputs x^k],
  * sigma = (b, x_1..x_{k-1}),  sigma' = (b', x_2..x_k),
    b' = b if b == x_1, else uniform on {0,1}.

Array layout: index of (s, z_1..z_k) is s*2^k + z_1*2^(k-1) + ... + z_k
(z_1 most significant).  All maps below run in O(k 2^k).
"""
import numpy as np


def channel_backward(ell, k):
    """g[b, x^k] = E[ell(Y^k) | b, x^k].  ell: array of length 2^k indexed by y^k.
    Works for float or (exact) int64 arrays; with int64 returns 2^k * g."""
    exact = np.issubdtype(ell.dtype, np.integer)
    A = np.stack([ell, ell])  # index (s_k, y^k)
    for t in range(k, 0, -1):
        # A has layout (s, y_1..y_{t-1}, slot=y_t, x_{t+1}..x_k)
        A = A.reshape(2, 1 << (t - 1), 2, 1 << (k - t))
        B = np.empty_like(A)
        mis = A[1, :, 0, :] + A[0, :, 1, :]
        if exact:
            B[0, :, 0, :] = 2 * A[0, :, 0, :]
            B[1, :, 1, :] = 2 * A[1, :, 1, :]
            B[0, :, 1, :] = mis
            B[1, :, 0, :] = mis
        else:
            B[0, :, 0, :] = A[0, :, 0, :]
            B[1, :, 1, :] = A[1, :, 1, :]
            B[0, :, 1, :] = 0.5 * mis
            B[1, :, 0, :] = 0.5 * mis
        A = B  # now slot = x_t
    return A.reshape(-1)


def channel_forward(mu, k):
    """Given a measure mu on (b, x^k) return the induced law of Y^k (length 2^k)."""
    A = mu.reshape(2, -1).copy()
    for t in range(1, k + 1):
        A = A.reshape(2, 1 << (t - 1), 2, 1 << (k - t))
        B = np.empty_like(A)
        mis = 0.5 * (A[1, :, 0, :] + A[0, :, 1, :])
        B[0, :, 0, :] = A[0, :, 0, :]
        B[1, :, 1, :] = A[1, :, 1, :]
        B[0, :, 1, :] = mis
        B[1, :, 0, :] = mis
        A = B
    return A.reshape(2, -1).sum(0)


def mismatch(k):
    idx = np.arange(1 << (k + 1))
    b = idx >> k
    x1 = (idx >> (k - 1)) & 1
    return (b != x1).astype(np.float64)


def next_expect(h, k):
    """E h(sigma') for every (b, x^k); h indexed by sigma=(b,x^{k-1}) (length 2^k)."""
    M = 1 << (k - 1)
    h = h.reshape(2, M)
    out = np.empty((2, 2, M))  # (b, x1, x_2..x_k)
    out[0, 0] = h[0]
    out[1, 1] = h[1]
    avg = 0.5 * (h[0] + h[1])
    out[0, 1] = avg
    out[1, 0] = avg
    return out.reshape(-1)


def push_measure(mu, k):
    """Push a measure on (b,x^k) to the induced measure on sigma'=(b',x_2..x_k)."""
    M = 1 << (k - 1)
    m = mu.reshape(2, 2, M)
    out = np.zeros((2, M))
    out[0] += m[0, 0]
    out[1] += m[1, 1]
    avg = 0.5 * (m[0, 1] + m[1, 0])
    out[0] += avg
    out[1] += avg
    return out.reshape(-1)


def ell_from_py(py, k, floor=1e-300):
    p = py.reshape(-1, 2)
    s = p.sum(1, keepdims=True)
    q = np.where(s > 0, p / np.maximum(s, floor), 0.5)
    q = np.maximum(q, 1e-12)
    q = q / q.sum(1, keepdims=True)
    return (-np.log2(q)).reshape(-1)


def solve_mdp(r, k, h0=None, iters=20000, tol=1e-12, verbose=False):
    """Average-reward MDP: state sigma (2^k), action x_k.  Relative value iteration
    with aperiodicity damping.  Returns (rho_upper, h, greedy policy)."""
    n = 1 << k
    h = np.zeros(n) if h0 is None else h0.copy()
    rr = r.reshape(n, 2)
    for it in range(iters):
        Q = (rr.reshape(-1) + next_expect(h, k)).reshape(n, 2)
        Th = Q.max(1)
        d = Th - h
        hi, lo = d.max(), d.min()
        if hi - lo < tol:
            break
        h = 0.5 * h + 0.5 * (Th - Th[0])
    # certificate value with this h
    Q = (rr.reshape(-1) + next_expect(h, k)).reshape(n, 2)
    rho = (Q - h[:, None]).max()
    return rho, (Q - h[:, None]).min(1).max(), h, Q.argmax(1)


def stationary(policy_prob, k, mu0=None, iters=5000, tol=1e-14):
    """policy_prob: array (2^k, 2) of P(x_k | sigma).  Return occupation measure on (sigma,x)."""
    n = 1 << k
    nu = np.full(n, 1.0 / n) if mu0 is None else mu0.copy()
    for it in range(iters):
        occ = (nu[:, None] * policy_prob).reshape(-1)
        nn = push_measure(occ, k)
        nn = 0.5 * nu + 0.5 * nn
        if np.abs(nn - nu).sum() < tol:
            nu = nn
            break
        nu = nn
    return (nu[:, None] * policy_prob).reshape(-1)


def cond_entropy(py):
    p = py.reshape(-1, 2)
    s = p.sum(1)
    with np.errstate(divide='ignore', invalid='ignore'):
        t = np.where(p > 0, p * np.log2(np.where(p > 0, p, 1) / np.where(s[:, None] > 0, s[:, None], 1)), 0)
    return -t.sum()
