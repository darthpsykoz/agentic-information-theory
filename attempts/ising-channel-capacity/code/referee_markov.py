"""Referee (2026-12-13) Markov-input checks for the Ising channel; written from scratch,
reads only kernel data (cert/K*.npy: K[c] = P(X_t=1 | context c = X_{t-mu}^{t-1}),
big-endian, most recent bit least significant).

Hidden-Markov output: state S_t = X_{t-mu+1}^t; Y_{t+1} is emitted on S_t -> S_{t+1}:
Y = x_{t+1} if x_t = x_{t+1}, else a fair coin.

Float mode (numpy):   python3 referee_markov.py float <kernel.npy> <mu> <k>
   prints  Birch lower  H(Y_{k+1}|Y_2^k,S_1) - P(flip)   (valid lower bound on C)
           Birch upper  H(Y_{k+1}|Y_2^k)     - P(flip)   (upper bound on the input's rate)
           SR quantity  H(Y_{k+1}|Y_2^k,X_1) - P(flip)   (Sharov-Roth (4), zeta = k)
Exact mode:           python3 referee_markov.py exact <kernel.npy> <mu> <k> <B>
   rounds K to multiples of 2^-B, computes the stationary law exactly (Fractions), all output
   probabilities exactly (integers), and the logs with Python Decimal (correctly rounded ln,
   precision 50); the final lower bound is reported after subtracting a margin 1e-30, which
   dominates all accumulated Decimal rounding (< 1e-40 here).  Valid: C >= the printed value.
"""
import sys
from fractions import Fraction
from decimal import Decimal, getcontext
import numpy as np


# ---------------- float mode ----------------
def stationary(K, mu):
    n = 2 ** mu
    P = np.zeros((n, n))
    for s in range(n):
        for b in (0, 1):
            P[s, ((s << 1) | b) & (n - 1)] += K[s] if b else 1 - K[s]
    w, v = np.linalg.eig(P.T)
    i = np.argmin(abs(w - 1))
    pi = np.real(v[:, i]); pi = pi / pi.sum()
    return pi


def joint(K, mu, k):
    """J[s1, y_2..y_{k+1}] (y big-endian)."""
    n = 2 ** mu
    pi = stationary(K, mu)
    A = np.zeros((n, 1, n))  # [s1, y, s_t]
    A[np.arange(n), 0, np.arange(n)] = pi
    for _ in range(k):
        L = A.shape[1]
        B = np.zeros((n, 2 * L, n))
        for s in range(n):
            col = A[:, :, s]
            if not col.any():
                continue
            for b in (0, 1):
                p = K[s] if b else 1 - K[s]
                if p == 0:
                    continue
                t = ((s << 1) | b) & (n - 1)
                if (s & 1) == b:
                    B[:, b::2, t] += p * col
                else:
                    B[:, 0::2, t] += 0.5 * p * col
                    B[:, 1::2, t] += 0.5 * p * col
        A = B
    return A.sum(axis=2), pi


def Hf(p):
    p = p[p > 0]
    return float(-(p * np.log2(p)).sum())


def pflip(K, pi, mu):
    n = 2 ** mu
    return float(sum(pi[s] * (K[s] if (s & 1) == 0 else 1 - K[s]) for s in range(n)))


def float_mode(K, mu, k):
    Jk1, pi = joint(K, mu, k)
    Jk = Jk1.reshape(2 ** mu, -1, 2).sum(axis=2)
    pf = pflip(K, pi, mu)
    lower = (Hf(Jk1) - Hf(Jk))                     # H(Y_{k+1}|Y_2^k,S_1)
    Yk1 = Jk1.sum(axis=0); Yk = Jk.sum(axis=0)
    upper = Hf(Yk1) - Hf(Yk)                       # H(Y_{k+1}|Y_2^k) (stationary)
    X1k1 = np.stack([Jk1[(np.arange(2 ** mu) & 1) == b].sum(axis=0) for b in (0, 1)])
    X1k = np.stack([Jk[(np.arange(2 ** mu) & 1) == b].sum(axis=0) for b in (0, 1)])
    sr = Hf(X1k1) - Hf(X1k)                        # H(Y_{k+1}|Y_2^k,X_1)
    print(f'mu={mu} k={k}: P(flip)={pf:.10f}')
    print(f'  Birch lower (valid)        = {lower - pf:.10f}')
    print(f'  Birch upper on input rate  = {upper - pf:.10f}')
    print(f'  Sharov-Roth quantity (4)   = {sr - pf:.10f}')
    return lower - pf, upper - pf, sr - pf


# ---------------- exact mode ----------------
def exact_stationary(Kq, mu):
    n = 2 ** mu
    # solve pi (P - I) = 0, sum pi = 1 by Gaussian elimination over Fractions
    M = [[Fraction(0)] * n for _ in range(n)]  # M[j][i] = (P - I)[i][j]
    for s in range(n):
        for b in (0, 1):
            t = ((s << 1) | b) & (n - 1)
            M[t][s] += Kq[s] if b else 1 - Kq[s]
        M[s][s] -= 1
    M[-1] = [Fraction(1)] * n
    rhs = [Fraction(0)] * (n - 1) + [Fraction(1)]
    A = [row[:] + [r] for row, r in zip(M, rhs)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    pi = [A[i][n] / A[i][i] for i in range(n)]
    # verify exactly
    for t in range(n):
        acc = Fraction(0)
        for s in range(n):
            for b in (0, 1):
                if ((s << 1) | b) & (n - 1) == t:
                    acc += pi[s] * (Kq[s] if b else 1 - Kq[s])
        assert acc == pi[t]
    assert sum(pi) == 1 and all(p >= 0 for p in pi)
    return pi


def sum_NlnN(counts):
    tot = Decimal(0)
    for N in counts:
        if N > 1:
            tot += Decimal(N) * Decimal(N).ln()
    return tot


def _per_s1(args):
    """H(Y_2^{k+1}|S_1=s1) - H(Y_2^k|S_1=s1) in bits (Decimal, 50 digits), exact probabilities."""
    s1, a, mu, k, B = args
    getcontext().prec = 50
    n = 2 ** mu
    D = 1 << B
    ln2 = Decimal(2).ln()
    cur = {(0, s1): 1}      # (y prefix, state) -> integer weight; denominator 2^{(B+1) t}
    Hs = []
    for t in range(k + 1):
        if t >= k - 1 and t >= 1:
            marg = {}
            for (y, s), w in cur.items():
                marg[y] = marg.get(y, 0) + w
            den_bits = (B + 1) * t
            # H = den_bits - 2^{-den_bits} sum N log2 N   (exact: sum of N = 2^den_bits)
            assert sum(marg.values()) == 1 << den_bits
            Hs.append(Decimal(den_bits) - sum_NlnN(marg.values()) / ln2 / (Decimal(2) ** den_bits))
        if t == k:
            break
        nxt = {}
        for (y, s), w in cur.items():
            for b in (0, 1):
                p = a[s] if b else D - a[s]
                if p == 0:
                    continue
                t2 = ((s << 1) | b) & (n - 1)
                if (s & 1) == b:
                    key = ((y << 1) | b, t2)
                    nxt[key] = nxt.get(key, 0) + 2 * p * w
                else:
                    for yb in (0, 1):
                        key = ((y << 1) | yb, t2)
                        nxt[key] = nxt.get(key, 0) + p * w
        cur = nxt
    return Hs[-1] - Hs[-2]


def exact_mode(K, mu, k, B):
    getcontext().prec = 50
    n = 2 ** mu
    D = 1 << B
    a = [int(round(float(x) * D)) for x in K]          # Kq = a / 2^B exactly
    Kq = [Fraction(x, D) for x in a]
    pi = exact_stationary(Kq, mu)
    pf = sum(pi[s] * (Kq[s] if (s & 1) == 0 else 1 - Kq[s]) for s in range(n))
    jobs = [(s1, a, mu, k, B) for s1 in range(n) if pi[s1] != 0]
    import multiprocessing as mp
    nproc = int(__import__('os').environ.get('REFEREE_NPROC', '1'))
    if nproc > 1:
        with mp.get_context('spawn').Pool(nproc) as pool:
            res = pool.map(_per_s1, jobs, chunksize=1)
    else:
        res = [_per_s1(j) for j in jobs]
    total = Decimal(0)   # sum_s1 pi(s1) [H(Y_2^{k+1}|s1) - H(Y_2^k|s1)]  (bits)
    for (s1, _, _, _, _), dH in zip(jobs, res):
        total += Decimal(pi[s1].numerator) / Decimal(pi[s1].denominator) * dH
    pfD = Decimal(pf.numerator) / Decimal(pf.denominator)
    val = total - pfD - Decimal('1e-30')
    print(f'mu={mu} k={k} B={B}: P(flip) = {float(pf):.12f} (exact rational)')
    print(f'  RIGOROUS lower bound  C_Ising >= {val:.15f}')
    return val


if __name__ == '__main__':
    mode = sys.argv[1]
    K = np.load(sys.argv[2]); mu = int(sys.argv[3]); k = int(sys.argv[4])
    if mode == 'float':
        float_mode(K, mu, k)
    else:
        exact_mode(K, mu, k, int(sys.argv[5]))
