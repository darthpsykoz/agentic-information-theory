"""Two-sided numerical sandwich for R(D) of the binary symmetric Markov source.

Upper side: n-block Lagrangian via EM (Blahut-Arimoto in output-law form), and the
actual achievable (D, I) points of the tilted test channels.
Lower side: separator bound
  (m+1) F(s) >= max(0, h(p') - ln(1+e^{-s})) + sum_{a,b} P(a,b) C_m(s|a,b),
with the inner maximisation certified from above by the Jensen (BA) bound
  max_Q E ln BQ <= E ln BQ + ln max_y [B(P/BQ)](y).
All information in nats internally.  Library module; see run_sandwich.py.
"""
import sys
import numpy as np

LN2 = np.log(2.0)


def h(q):
    q = np.clip(q, 1e-300, 1 - 1e-16)
    return -q * np.log(q) - (1 - q) * np.log1p(-q)


def bsc(v, n, d):
    """Apply the n-fold BSC(d) to a vector indexed by n-bit integers."""
    v = v.reshape((2,) * n)
    for ax in range(n):
        a = np.take(v, 0, axis=ax)
        b = np.take(v, 1, axis=ax)
        v = np.stack(((1 - d) * a + d * b, d * a + (1 - d) * b), axis=ax)
    return v.reshape(-1)


def flips(n):
    x = np.arange(2 ** n, dtype=np.int64)
    y = (x ^ (x >> 1)) & ((1 << (n - 1)) - 1) if n > 1 else np.zeros_like(x)
    c = np.zeros_like(x)
    for i in range(max(n - 1, 0)):
        c += (y >> i) & 1
    return c


def source(n, p):
    c = flips(n)
    return 0.5 * np.exp(c * np.log(p) + (n - 1 - c) * np.log1p(-p))


def cond_block(m, p, a, b):
    """Law of X_1..X_m given X_0=a, X_{m+1}=b (bits; bit 0 of index = X_1... order irrelevant
    as long as consistent: we take bit (m-1-i) as X_{i+1})."""
    x = np.arange(2 ** m, dtype=np.int64)
    bits = [(x >> (m - 1 - i)) & 1 for i in range(m)]
    seq = [np.full_like(x, a)] + bits + [np.full_like(x, b)]
    c = np.zeros_like(x)
    for u, v in zip(seq, seq[1:]):
        c += u ^ v
    w = np.exp(c * np.log(p) + (m + 1 - c) * np.log1p(-p))
    return w / w.sum(), w.sum()


def em(P, n, d, iters, Q=None, tol=1e-13):
    """Maximise f(Q)=sum P ln(B Q). Returns Q, f(Q), certified upper bound on max f."""
    if Q is None:
        Q = P.copy()
    for it in range(iters):
        BQ = bsc(Q, n, d)
        g = bsc(P / BQ, n, d)  # B symmetric
        f = float(P @ np.log(BQ))
        ub = f + float(np.log(g.max()))
        if ub - f < tol:
            break
        Q = Q * g
        Q /= Q.sum()
    BQ = bsc(Q, n, d)
    g = bsc(P / BQ, n, d)
    f = float(P @ np.log(BQ))
    return Q, f, f + float(np.log(g.max()))


def upper_points(n, p, s_list, iters):
    """Achievable (D, I/n) points (nats) from the tilted channel of the EM law at slope s."""
    P = source(n, p)
    pts = []
    Q = None
    for s in s_list:
        d = 1 / (1 + np.exp(s))
        Q, f, ub = em_fast(P, n, d, iters, Q)
        # -E ln Z_s(Q) with Z_s(x) = sum_y Q(y) e^{-s d_H} = (1-d)^{-n} (B_n(d) Q)(x)
        def L(t):
            dd = 1 / (1 + np.exp(t))
            return n * np.log1p(-dd) - float(P @ np.log(bsc(Q, n, dd)))
        eps = 1e-5
        Dn = (L(s + eps) - L(s - eps)) / (2 * eps) / n  # = E d_H / n  (dL/ds = E d_H)
        Lag = L(s) / n                                   # >= I/n + s D
        pts.append((s, Dn, Lag - s * Dn, Lag, (n * np.log1p(-d) - ub) / n))
    return pts


def lower_F(m, p, s, iters):
    """Certified (up to float rounding) lower bound on F(s) from the separator bound."""
    rho = 1 - 2 * p
    pp = (1 - rho ** (m + 1)) / 2
    d = 1 / (1 + np.exp(s))
    tot = max(0.0, h(pp) - np.log1p(np.exp(-s)))
    for a, b in ((0, 0), (0, 1)):
        Pc, z = cond_block(m, p, a, b)
        prob = 2 * 0.5 * z  # P(X_0=a, X_{m+1}=b) summed with its global flip
        _, f, ub = em(Pc, m, d, iters)
        tot += prob * (m * np.log1p(-d) - ub)
    return tot / (m + 1)


def bsc_last(v, n, d, mask_last):
    """Like bsc, but on the last axis use the kernel (1-d)*I restricted to bit mask_last
    (i.e. keep only y_n = x_n = mask_last)."""
    v = v.reshape((2,) * n)
    for ax in range(n - 1):
        a = np.take(v, 0, axis=ax)
        b = np.take(v, 1, axis=ax)
        v = np.stack(((1 - d) * a + d * b, d * a + (1 - d) * b), axis=ax)
    out = np.zeros_like(v)
    idx = [slice(None)] * (n - 1) + [mask_last]
    out[tuple(idx)] = (1 - d) * v[tuple(idx)]
    return out.reshape(-1)


def chained_upper(n, p, s, iters, rounds=30):
    """Upper bound on F(s) from block coding where block j's reproduction depends on the last
    reproduced symbol L of block j-1 (Section 'chained blocks' of the attempt).  Returns
    (Lagrangian upper bound per letter, alpha, D, I-bound per letter)."""
    d = 1 / (1 + np.exp(s))
    c0, _ = cond_first(n, p, 0)
    c1, _ = cond_first(n, p, 1)
    alpha = 0.5
    Q = None
    for r in range(rounds):
        Px = alpha * c0 + (1 - alpha) * c1          # law of X_j given L = 0
        Q, f, ub = em(Px, n, d, iters, Q)
        BQ = bsc(Q, n, d)
        # new alpha = P(X_last == Y_last | L=0), averaged over x ~ Px
        new = 0.0
        for t in (0, 1):
            num = bsc_last(Q, n, d, t)
            sel = ((np.arange(2 ** n) & 1) == t)
            new += float(Px[sel] @ (num[sel] / BQ[sel]))
        # stationary alpha of the 2-state chain "match / mismatch" is a fixed point
        if abs(new - alpha) < 1e-13:
            alpha = new
            break
        alpha = new
    # final exact evaluation with stationary alpha for the final Q:
    # transitions: from match state (x_l=y_l=0) and mismatch state (x_l=1,y_l=0)
    BQ = bsc(Q, n, d)
    def stay(c):
        tot = 0.0
        for t in (0, 1):
            num = bsc_last(Q, n, d, t)
            sel = ((np.arange(2 ** n) & 1) == t)
            tot += float(c[sel] @ (num[sel] / BQ[sel]))
        return tot
    a_mm, a_xm = stay(c0), stay(c1)       # P(match next | match now), P(match next | mismatch now)
    alpha = a_xm / (1 - a_mm + a_xm)
    Px = alpha * c0 + (1 - alpha) * c1

    def L(t):
        dd = 1 / (1 + np.exp(t))
        return n * np.log1p(-dd) - float(Px @ np.log(bsc(Q, n, dd)))
    eps = 1e-5
    Dn = (L(s + eps) - L(s - eps)) / (2 * eps) / n
    lag = L(s) / n
    return lag, alpha, Dn, lag - s * Dn


def cond_first(n, p, a):
    """Law of X_1..X_n given X_0 = a (bit (n-1-i) of index = X_{i+1}; last bit = X_n)."""
    x = np.arange(2 ** n, dtype=np.int64)
    bits = [(x >> (n - 1 - i)) & 1 for i in range(n)]
    seq = [np.full_like(x, a)] + bits
    c = np.zeros_like(x)
    for u, v in zip(seq, seq[1:]):
        c += u ^ v
    w = np.exp(c * np.log(p) + (n - c) * np.log1p(-p))
    return w / w.sum(), w.sum()


def chained_upper_k(n, p, s, k, iters, rounds=40, tol=1e-12):
    """Upper bound on F(s): block j (length n) is reproduced by a channel that depends on the
    last k reproduced symbols t of block j-1.  Rate per block <= I(X_j;Y_j|T_j) (see attempt).
    State of the boundary chain: (x_last, t).  Returns (Lagrangian per letter, D, I-bound)."""
    d = 1 / (1 + np.exp(s))
    N, K = 2 ** n, 2 ** k
    c = [cond_first(n, p, a)[0] for a in (0, 1)]
    xl = np.arange(N) & 1
    Kd = np.array([[1 - d, d], [d, 1 - d]])            # Kd[x, y]
    # weight over last k x-coords for each y-pattern t': prod_j K(x_j | t'_j)
    xs = np.arange(K)
    tail = np.ones((K, K))                              # tail[t', xtail]
    for j in range(k):
        tb = (xs[:, None] >> j) & 1
        xb = (xs[None, :] >> j) & 1
        tail *= Kd[xb, tb]
    pi = np.full((2, K), 1.0 / (2 * K))
    Qs = [None] * K

    def evaluate(Qs, pi):
        T = np.zeros((2, K, 2, K))
        for t in range(K):
            BQ = bsc(Qs[t], n, d)
            Qr = Qs[t].reshape(N // K, K)
            for tp in range(K):
                sub = bsc(np.ascontiguousarray(Qr[:, tp]), n - k, d) if n > k else Qr[:, tp]
                M = (sub[:, None] * tail[tp][None, :]).reshape(-1) / BQ
                for a in (0, 1):
                    w = c[a] * M
                    T[a, t, 0, tp] = w[xl == 0].sum()
                    T[a, t, 1, tp] = w[xl == 1].sum()
        T = T.reshape(2 * K, 2 * K)
        # stationary distribution
        vals, vecs = np.linalg.eig(T.T)
        v = np.real(vecs[:, np.argmin(abs(vals - 1))])
        v = np.abs(v) / np.abs(v).sum()
        return v.reshape(2, K), float(abs(T.sum(1) - 1).max())

    prev = None
    for r in range(rounds):
        for t in range(K):
            pt = pi[:, t].sum()
            Px = (pi[0, t] * c[0] + pi[1, t] * c[1]) / pt
            Qs[t], _, _ = em_fast(Px, n, d, iters, Qs[t])
        pi, err = evaluate(Qs, pi)
        val = lagr(Qs, pi, c, n, s)
        if prev is not None and abs(prev - val) < tol:
            break
        prev = val
    eps = 1e-5
    lag = lagr(Qs, pi, c, n, s)
    Dn = (lagr(Qs, pi, c, n, s + eps) - lagr(Qs, pi, c, n, s - eps)) / (2 * eps)
    return lag, Dn, lag - s * Dn, err


def lagr(Qs, pi, c, n, s):
    """(1/n) sum_t pi(t) [n ln(1-d) - E_{P_t} ln B Q_t] at slope s, with P_t, Q_t frozen."""
    d = 1 / (1 + np.exp(s))
    tot = 0.0
    for t in range(len(Qs)):
        pt = pi[:, t].sum()
        if pt <= 0:
            continue
        Px = (pi[0, t] * c[0] + pi[1, t] * c[1]) / pt
        tot += pt * (n * np.log1p(-d) - float(Px @ np.log(bsc(Qs[t], n, d))))
    return tot / n


def em_fast(P, n, d, iters, Q=None, tol=1e-12, omega=1.9):
    """Over-relaxed EM, Q <- Q g^omega (normalised), falling back to omega = 1 when the
    objective does not increase.  Same certificate as em()."""
    if Q is None:
        Q = P.copy()
    BQ = bsc(Q, n, d)
    f = float(P @ np.log(BQ))
    for it in range(iters):
        g = bsc(P / BQ, n, d)
        if np.log(g.max()) < tol:
            break
        for w in (omega, 1.0):
            Qn = Q * g ** w
            Qn /= Qn.sum()
            BQn = bsc(Qn, n, d)
            fn = float(P @ np.log(BQn))
            if fn >= f or w == 1.0:
                break
        Q, BQ, f = Qn, BQn, fn
    g = bsc(P / BQ, n, d)
    return Q, f, f + float(np.log(g.max()))


def lower_F_cert(m, p, s, iters):
    """lower_F with over-relaxed EM; also returns the total certificate slack (per letter)."""
    rho = 1 - 2 * p
    pp = (1 - rho ** (m + 1)) / 2
    d = 1 / (1 + np.exp(s))
    tot = max(0.0, h(pp) - np.log1p(np.exp(-s)))
    slack = 0.0
    for a, b in ((0, 0), (0, 1)):
        Pc, z = cond_block(m, p, a, b)
        _, f, ub = em_fast(Pc, m, d, iters)
        tot += z * (m * np.log1p(-d) - ub)
        slack += z * (ub - f)
    return tot / (m + 1), slack / (m + 1)
