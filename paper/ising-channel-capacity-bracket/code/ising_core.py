"""Core routines for the binary Ising channel (Berger--Bonomi 1990), no feedback.

Channel: state s = previous input.  Y_t = X_t if X_t == X_{t-1}; else Y_t ~ Bern(1/2).
Given the whole input sequence the outputs are conditionally independent and
P(y_t | x_{t-1}, x_t) = Wt[x_{t-1}, x_t, y_t].

Window convention: an input window w = (w_1, ..., w_{m+2}) is stored as a numpy
array of shape (2,)*(m+2) (axis j <-> w_{j+1}), flattened big-endian
(w_1 is the most significant bit).  The output window y = (y_1..y_{m+1}) with
y_t produced by (w_t, w_{t+1}).

Upper bound (dual / test-distribution bound, open loop):
  for every order-m output test kernel Q(y_{m+1} | y^m) > 0,
  C <= rho(Q) := max mean cycle on the de Bruijn graph with nodes {0,1}^{m+1}
  and edge reward  r_Q(w) = -1[w_{m+1} != w_{m+2}] + E_{Y|w}[-log2 Q(Y_{m+1}|Y^m)].
Lower bound (Markov input, Birch lower bound with the hidden state revealed):
  C >= H(Y_n | Y^{n-1}, Z_0) - P(flip) for a stationary Markov input with context Z.
"""
import numpy as np

Wt = np.zeros((2, 2, 2))
Wt[0, 0, 0] = 1.0
Wt[1, 1, 1] = 1.0
Wt[0, 1, :] = 0.5
Wt[1, 0, :] = 0.5


def output_law(mu, m):
    """mu: array of size 2^(m+2) (window law).  Returns P(y^{m+1}) as size 2^(m+1)."""
    T = mu.reshape(1, 2, 2, -1)  # (Y=1, w_1, w_2, rest)
    for t in range(1, m + 2):
        # T has shape (2^(t-1), 2 [w_t], 2 [w_{t+1}], R)
        Ynum, _, _, R = T.shape
        N = np.einsum('iabr,aby->iybr', T, Wt)  # (2^(t-1), y_t, w_{t+1}, R)
        if t < m + 1:
            T = N.reshape(Ynum * 2, 2, 2, R // 2)
        else:
            T = N.reshape(Ynum * 2, 2)  # (y^{m+1}, w_{m+2}) with R==1
    return T.sum(axis=1)


def cond_logloss(Py, m):
    """-log2 Q(y_{m+1}|y^m) for Q the conditional of Py (size 2^(m+1))."""
    P2 = Py.reshape(-1, 2)
    Q = P2 / P2.sum(axis=1, keepdims=True)
    return -np.log2(Q).reshape(-1), Q


def reward(L, m):
    """r(w) = E_{Y|w}[L(Y^{m+1})] - 1[w_{m+1}!=w_{m+2}], returned flat over 2^(m+2)."""
    # A shape (2^(m), 2 [y_{m+1}])
    # first contraction: A1[i, b(w_{m+1}), a(w_{m+2})] = sum_y A[i,y] Wt[b,a,y]
    A1 = np.einsum('iy,bay->iba', L.reshape(-1, 2), Wt)  # (2^m, w_{m+1}, w_{m+2})
    A = A1.reshape(-1, 2, 2, 2)  # (2^(m-1), y_m, w_{m+1}, w_{m+2})
    for t in range(m, 0, -1):
        # A shape (2^(t-1), y_t, w_{t+1}, R)
        Ynum = A.shape[0]
        R = A.shape[3]
        N = np.einsum('iyar,bay->ibar', A, Wt)  # (2^(t-1), w_t, w_{t+1}, R)
        if t > 1:
            A = N.reshape(Ynum // 2, 2, 2, 2 * R)
        else:
            A = N.reshape(-1)
    r = A.copy()
    w = np.arange(2 ** (m + 2))
    flip = ((w >> 1) & 1) != (w & 1)
    r -= flip.astype(float)
    return r


def maxmeancycle_ub(r, m, iters=4000, tol=1e-13, h0=None, damp=0.5):
    """Value iteration on de Bruijn graph, nodes s in {0,1}^{m+1}, edge s->(s<<1|a) mod 2^{m+1}.
    Returns (upper, lower, h) where upper = max_s (Th-h)(s) >= rho* >= min_s (Th-h)(s)."""
    n = 2 ** (m + 1)
    R = r.reshape(n, 2)
    nxt = ((np.arange(n)[:, None] << 1) | np.arange(2)[None, :]) & (n - 1)
    h = np.zeros(n) if h0 is None else h0.copy()
    for k in range(iters):
        Th = (R + h[nxt]).max(axis=1)
        d = Th - h
        up, lo = d.max(), d.min()
        h = (1 - damp) * h + damp * Th  # aperiodicity transform (same certificate)
        h = h - h.max()
        if up - lo < tol:
            break
    Th = (R + h[nxt]).max(axis=1)
    d = Th - h
    return d.max(), d.min(), h


def window_law_from_kernel(K, r, m, iters=20000, tol=1e-15):
    """Stationary law of (m+2)-windows of the order-r binary Markov input with
    K[c] = P(X=1 | last r inputs = c) (c big-endian, most recent bit = LSB). Requires r <= m+1."""
    L = m + 1
    n = 2 ** L
    s = np.arange(n)
    c = s & (2 ** r - 1)
    p1 = K[c]
    pi = np.full(n, 1.0 / n)
    for _ in range(iters):
        new = np.zeros(n)
        nxt0 = (s << 1) & (n - 1)
        np.add.at(new, nxt0, pi * (1 - p1))
        np.add.at(new, nxt0 | 1, pi * p1)
        if np.abs(new - pi).sum() < tol:
            pi = new
            break
        pi = new
    mu = np.stack([pi * (1 - p1), pi * p1], axis=1).reshape(-1)
    return mu, pi


def primal_value(mu, m):
    Py = output_law(mu, m)
    Lq, Q = cond_logloss(Py, m)
    r = reward(Lq, m)
    return float(mu @ r), r, Lq


def stationary(p1, m, pi0=None, iters=5000, tol=1e-14):
    """Stationary law of the full-order chain on {0,1}^{m+1} with P(next bit=1|s)=p1[s]."""
    n = 2 ** (m + 1)
    s = np.arange(n)
    pi = np.full(n, 1.0 / n) if pi0 is None else pi0.copy()
    lo = (s << 1) & (n - 1)
    for _ in range(iters):
        a0 = pi * (1 - p1)
        a1 = pi * p1
        new = np.zeros(n)
        # node t receives from s with (s<<1|a) mod n == t, i.e. s in {t>>1, (t>>1)|n/2}
        new = (a0 + 0)  # placeholder
        b0 = np.bincount(lo, weights=a0, minlength=n)
        b1 = np.bincount(lo | 1, weights=a1, minlength=n)
        new = b0 + b1
        if np.abs(new - pi).sum() < tol:
            return new
        pi = new
    return pi


def bias(p1, R, rho, m, h0=None, iters=5000, tol=1e-12):
    """Solve h = P_K (R - rho + h) up to a constant (relative value iteration)."""
    n = 2 ** (m + 1)
    s = np.arange(n)
    n0 = (s << 1) & (n - 1)
    n1 = n0 | 1
    h = np.zeros(n) if h0 is None else h0.copy()
    for _ in range(iters):
        new = (1 - p1) * (R[:, 0] + h[n0]) + p1 * (R[:, 1] + h[n1])
        new -= new[0]
        if np.abs(new - h).max() < tol:
            h = new
            break
        h = new
    return h


def npg_optimize(m, theta=None, eta=2.0, steps=200, verbose=False):
    """Natural policy gradient (soft policy iteration) over full-order (m+1) Markov inputs
    for the concave objective F(mu) = H(Y_{m+1}|Y^m) - P(flip)."""
    n = 2 ** (m + 1)
    s = np.arange(n)
    n0 = (s << 1) & (n - 1)
    n1 = n0 | 1
    if theta is None:
        theta = np.zeros(n)
    pi = None
    h = None
    hist = []
    for it in range(steps):
        p1 = 1 / (1 + np.exp(-theta))
        pi = stationary(p1, m, pi0=pi)
        mu = np.stack([pi * (1 - p1), pi * p1], axis=1).reshape(-1)
        v, r, Lq = primal_value(mu, m)
        R = r.reshape(n, 2)
        h = bias(p1, R, v, m, h0=h)
        A = (R[:, 1] + h[n1]) - (R[:, 0] + h[n0])
        theta = np.clip(theta + eta * A, -40, 40)
        hist.append(v)
        if verbose and it % 20 == 0:
            print(it, v, flush=True)
    return theta, v, r, mu


def F_of_mu(mu, m):
    Py = output_law(mu, m)
    P2 = Py.reshape(-1, 2)
    with np.errstate(divide='ignore', invalid='ignore'):
        Q = P2 / P2.sum(axis=1, keepdims=True)
        t = np.where(P2 > 0, -P2 * np.log2(np.where(Q > 0, Q, 1)), 0.0)
    w = np.arange(2 ** (m + 2))
    flip = (((w >> 1) & 1) != (w & 1)).astype(float)
    return float(t.sum() - mu @ flip)


def tilted_measure(r, m, beta, iters=3000, tol=1e-13):
    """Edge measure maximizing <nu,r> + H(nu)/beta (entropy rate in bits) on de Bruijn graph:
    Perron eigenvectors of A(s,s') = 2^{beta r(s->s')}.  Returns (nu, rho_beta)."""
    n = 2 ** (m + 1)
    R = r.reshape(n, 2)
    R = R - R.max()
    E = np.exp2(beta * R)
    s = np.arange(n)
    nxt = ((s[:, None] << 1) | np.arange(2)[None, :]) & (n - 1)
    v = np.ones(n)  # right eigvec: v(s) = sum_a E(s,a) v(next)
    for _ in range(iters):
        nv = (E * v[nxt]).sum(axis=1)
        lam = nv.max()
        nv /= lam
        if np.abs(nv - v).max() < tol:
            v = nv
            break
        v = nv
    u = np.ones(n)  # left eigvec: u(t) = sum_{s,a: nxt=t} u(s)E(s,a)
    for _ in range(iters):
        nu_ = np.bincount(nxt.reshape(-1), weights=(u[:, None] * E).reshape(-1), minlength=n)
        lam2 = nu_.max()
        nu_ /= lam2
        if np.abs(nu_ - u).max() < tol:
            u = nu_
            break
        u = nu_
    edge = u[:, None] * E * v[nxt]
    edge /= edge.sum()
    return edge.reshape(-1)


def fw_refine(mu, m, steps=200, beta=None, verbose=False):
    """Frank--Wolfe on the concave primal F over stationary window laws.
    Returns best certified-candidate (dual value, Q-logloss) and final mu."""
    best = (np.inf, None)
    for k in range(steps):
        v, r, Lq = primal_value(mu, m) if np.all(output_law(mu, m) > 0) else (None, None, None)
        if r is None:
            raise ValueError('zero output prob')
        up, lo, h = maxmeancycle_ub(r, m)
        if up < best[0]:
            best = (up, Lq.copy())
        if verbose and k % 10 == 0:
            print(k, 'F', v, 'dual', up, 'best', best[0], flush=True)
        if beta is None:
            # worst cycle vertex: follow greedy policy
            n = 2 ** (m + 1)
            R = r.reshape(n, 2)
            nxt = ((np.arange(n)[:, None] << 1) | np.arange(2)[None, :]) & (n - 1)
            act = (R + h[nxt]).argmax(axis=1)
            seen = {}
            x = 0
            path = []
            while x not in seen:
                seen[x] = len(path)
                path.append(x)
                x = nxt[x, act[x]]
            cyc = path[seen[x]:]
            nu = np.zeros(2 ** (m + 2))
            for x in cyc:
                nu[2 * x + act[x]] += 1.0 / len(cyc)
        else:
            nu = tilted_measure(r, m, beta)
        # line search on gamma in [0,1]
        lo_g, hi_g = 0.0, 1.0
        for _ in range(40):
            a = lo_g + (hi_g - lo_g) * 0.382
            b = lo_g + (hi_g - lo_g) * 0.618
            if F_of_mu((1 - a) * mu + a * nu, m) < F_of_mu((1 - b) * mu + b * nu, m):
                lo_g = a
            else:
                hi_g = b
        g = 0.5 * (lo_g + hi_g)
        mu = (1 - g) * mu + g * nu
    return best, mu


def worst_cycle_measure(r, h, m):
    n = 2 ** (m + 1)
    R = r.reshape(n, 2)
    nxt = ((np.arange(n)[:, None] << 1) | np.arange(2)[None, :]) & (n - 1)
    d = (R + h[nxt]).max(axis=1) - h
    act = (R + h[nxt]).argmax(axis=1)
    x = int(np.argmax(d))
    seen = {}
    path = []
    while x not in seen:
        seen[x] = len(path)
        path.append(x)
        x = int(nxt[x, act[x]])
    cyc = path[seen[x]:]
    nu = np.zeros(2 ** (m + 2))
    for x in cyc:
        nu[2 * x + act[x]] += 1.0 / len(cyc)
    return nu, len(cyc)


def dual_patch(mu, m, eps=1e-6, iters=200, base_eps=1e-7, verbose=False):
    """Fictitious-play patching of the test kernel: Q = cond(mu + base + sum eps*nu_k),
    where nu_k is the current worst (max-mean) cycle.  Returns (best_dual, best_Lq)."""
    n = 2 ** (m + 2)
    M = mu + base_eps / n
    best = (np.inf, None)
    h = None
    for k in range(iters):
        Py = output_law(M / M.sum(), m)
        Lq, _ = cond_logloss(Py, m)
        r = reward(Lq, m)
        up, lo, h = maxmeancycle_ub(r, m, h0=h)
        if up < best[0]:
            best = (up, Lq.copy())
        nu, L = worst_cycle_measure(r, h, m)
        if verbose and k % 10 == 0:
            print(k, 'dual', up, 'best', best[0], 'cyc len', L, flush=True)
        M = M + eps * nu
    return best


def window_output_pairs(m):
    """Sparse list (w, y, P(y|w)) over input windows w (length m+2) and output windows y (length m+1)."""
    W = np.arange(2 ** (m + 2), dtype=np.int64)
    Y = np.zeros_like(W)
    P = np.ones(len(W))
    for t in range(m + 1):
        a = (W >> (m + 1 - t)) & 1      # w_{t+1} (0-based t -> w_t in 1-based)
        b = (W >> (m - t)) & 1          # next input
        same = a == b
        W1, Y1, P1 = W[same], (Y[same] << 1) | a[same], P[same]
        dW, dY, dP = W[~same], Y[~same], P[~same] * 0.5
        W = np.concatenate([W1, dW, dW])
        Y = np.concatenate([Y1, dY << 1, (dY << 1) | 1])
        P = np.concatenate([P1, dP, dP])
    return W, Y, P


def h2(q):
    return -q * np.log2(q) - (1 - q) * np.log2(1 - q)


def lp_dual(m, q_init=None, rounds=8, grid=None, verbose=False, method='highs-ipm', save_path=None):
    """Cutting-plane LP for U_m = min_Q max-mean-cycle(r_Q).
    Variables: rho, h (2^{m+1}), L (2^{m+1}) with L(c,y) = -log2 Q(y|c).
    Returns (lp_lower, best_exact_upper, best_Lq)."""
    import scipy.sparse as sp
    from scipy.optimize import linprog
    nS = 2 ** (m + 1)
    nL = 2 ** (m + 1)
    nC = 2 ** m
    Wi, Yi, Pi = window_output_pairs(m)
    nE = 2 ** (m + 2)
    w = np.arange(nE)
    flip = (((w >> 1) & 1) != (w & 1)).astype(float)
    s = w >> 1
    s2 = w & (nS - 1)
    # edge rows: sum_y P L - rho - h(s) + h(s2) <= flip
    rows = np.concatenate([Wi, w, w, w])
    cols = np.concatenate([1 + nS + Yi, np.zeros(nE, dtype=np.int64), 1 + s, 1 + s2])
    vals = np.concatenate([Pi, -np.ones(nE), -np.ones(nE), np.ones(nE)])
    A_edge = sp.csr_matrix((vals, (rows, cols)), shape=(nE, 1 + nS + nL))
    A_edge.sum_duplicates()
    b_edge = flip
    if grid is None:
        grid = np.array([0.5])
    cut_q = [np.tile(grid, nC)]
    cut_c = [np.repeat(np.arange(nC), len(grid))]
    if q_init is not None:
        cut_q.append(np.clip(q_init, 1e-12, 1 - 1e-12))
        cut_c.append(np.arange(nC))
    best = (np.inf, None)
    lp_val = None
    for rd in range(rounds):
        cq = np.concatenate(cut_q)
        cc = np.concatenate(cut_c)
        k = len(cq)
        rr = np.concatenate([np.arange(k), np.arange(k)])
        cl = np.concatenate([1 + nS + 2 * cc, 1 + nS + 2 * cc + 1])
        vv = np.concatenate([-cq, -(1 - cq)])
        A_cut = sp.csr_matrix((vv, (rr, cl)), shape=(k, 1 + nS + nL))
        b_cut = -h2(cq)
        A = sp.vstack([A_edge, A_cut]).tocsr()
        b = np.concatenate([b_edge, b_cut])
        c = np.zeros(1 + nS + nL)
        c[0] = 1.0
        bounds = [(None, None)] + [(0, 0)] + [(None, None)] * (nS - 1) + [(0, 60)] * nL
        res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method=method)
        if res.x is None:
            raise RuntimeError(res.message)
        if res.status != 0:
            # solver did not certify optimality: the LP value is not a valid relaxation bound,
            # but the kernel can still be evaluated exactly (any kernel gives a valid upper bound)
            print('warning: LP status', res.status, res.message, flush=True)
            lp_val = float('nan')
        else:
            lp_val = res.x[0]
        L = res.x[1 + nS:].reshape(nC, 2)
        Qr = np.exp2(-L)
        Qr = Qr / Qr.sum(axis=1, keepdims=True)
        Lq = -np.log2(Qr).reshape(-1)
        r = reward(Lq, m)
        up, lo, hh = maxmeancycle_ub(r, m)
        if up < best[0]:
            best = (up, Lq.copy())
            if save_path is not None:
                np.save(save_path, Lq)
        if verbose:
            print('round', rd, 'LP', lp_val, 'exact', up, 'ncuts', k, flush=True)
        cut_q.append(np.clip(Qr[:, 0], 1e-12, 1 - 1e-12))
        cut_c.append(np.arange(nC))
    return lp_val, best[0], best[1]


def npg_order(m, mu, theta=None, eta=1.0, steps=300, verbose=False):
    """Natural-policy-gradient ascent of F_m(mu) = H(Y_{m+1}|Y^m) - P(flip) over stationary
    Markov inputs of order mu <= m+1 (tied logits theta[c], c = last mu inputs)."""
    n = 2 ** (m + 1)
    s = np.arange(n)
    n0 = (s << 1) & (n - 1)
    n1 = n0 | 1
    ctx = s & (2 ** mu - 1)
    if theta is None:
        theta = np.zeros(2 ** mu)
    pi = None
    h = None
    v = None
    for it in range(steps):
        p1 = 1 / (1 + np.exp(-theta[ctx]))
        pi = stationary(p1, m, pi0=pi)
        mu_w = np.stack([pi * (1 - p1), pi * p1], axis=1).reshape(-1)
        v, r, Lq = primal_value(mu_w, m)
        R = r.reshape(n, 2)
        h = bias(p1, R, v, m, h0=h)
        A = (R[:, 1] + h[n1]) - (R[:, 0] + h[n0])
        g = np.bincount(ctx, weights=pi * A, minlength=2 ** mu) / np.maximum(
            np.bincount(ctx, weights=pi, minlength=2 ** mu), 1e-300)
        theta = np.clip(theta + eta * g, -30, 30)
        if verbose and it % 25 == 0:
            print(it, v, flush=True)
    return theta, v
