"""Independent referee verifier for the window-k dual upper bound on the trapdoor capacity.

Written from scratch by the referee (does NOT import any of the author's modules).
Reads only the certificate data (k, z=[theta, h]) from an .npz file.

Bound being certified (re-derived in the referee attempt file):
    C_TD <= max_{b, x_1..x_k} [ E[ell(Y^k) | S_0=b, x^k] - 1{b != x_1}
                                 + E h(sigma') - h(sigma) ]
for any ell with Kraft sum <= 1 on every context y^{k-1} and any potential h on
sigma = (b, x_1..x_{k-1}); sigma' = (b', x_2..x_k), b' = b if b == x_1 else uniform.

Pipeline:
  1. floats -> integers (proposal only): L = ceil(ell*D) + slack, H = round(h * 2^k * D).
  2. Kraft: for every context, U(L0) + U(L1) <= 1 where U(L) >= 2^(-L/D) is a rigorous
     upper bound computed with Python integers only (ln 2 lower bound from the atanh series,
     exp(y) lower bound from a truncated Taylor sum, all in directed fixed-point rounding).
  3. Expected code length: G[b, x^k] = 2^k * D * E[ell(Y^k)|b,x^k] computed exactly with
     Python integers (numpy object arrays), by a backward recursion with an indexing
     convention different from the author's (position j <-> bit j-1, LSB = time 1).
  4. Exact rational maximum of the bracket.
Optionally (--own-h) the potential is replaced by the referee's own relative-value-iteration
potential for the same integer L, as an independent second certificate.

Usage: python3 referee_verify_upper.py cert.npz [--own-h] [--D 1000000000] [--slack 8]
"""
import sys, signal, time
from fractions import Fraction
import numpy as np

signal.alarm(1800)  # hard wall-clock limit

PREC = 256          # fixed-point bits
ONE = 1 << PREC


def ln2_bounds():
    """Rigorous [lo, hi] for ln 2 * 2^PREC as integers: ln2 = 2*sum_j 1/((2j+1) 3^(2j+1))."""
    s = 0
    J = 120
    for j in range(J):
        s += ONE // ((2 * j + 1) * 3 ** (2 * j + 1))       # each floor loses < 1
    lo = 2 * s
    # tail <= sum_{j>=J} 3^-(2j+1) = 3^-(2J+1) * 9/8 ; plus J floors
    tail = (ONE * 9) // (8 * 3 ** (2 * J + 1)) + 1
    hi = 2 * (s + J + tail)
    return lo, hi


LN2_LO, LN2_HI = ln2_bounds()


def exp_lower_fixed(y):
    """Lower bound on exp(y)*2^PREC for 0 <= y (y given as integer y/2^PREC), y < 1."""
    term = ONE
    s = ONE
    for j in range(1, 60):
        term = (term * y) >> PREC
        term //= j
        if term == 0:
            break
        s += term
    return s


def two_pow_neg_upper(L, D):
    """Rigorous upper bound, as a Fraction, of 2^(-L/D) for integer L >= 0."""
    q, r = divmod(L, D)
    # 2^(-r/D) = exp(-(r/D) ln2) <= exp(-(r/D) * ln2_lo) <= 1 / (Taylor lower sum)
    y = (r * LN2_LO) // D            # y <= (r/D) ln2 (fixed point, rounded down)
    S = exp_lower_fixed(y)           # S <= exp(y)
    return Fraction(ONE, S) / (1 << q)


def kraft_check(L, D):
    cache = {}
    worst = Fraction(0)
    P = L.reshape(-1, 2)
    for a, b in P:
        a = int(a); b = int(b)
        for v in (a, b):
            if v not in cache:
                cache[v] = two_pow_neg_upper(v, D)
        s = cache[a] + cache[b]
        if s > worst:
            worst = s
    return worst


def expected_length_exact(Lw, k):
    """Lw[w] integer code length of output word w (w = sum_j y_j 2^(k-j), y_1 MSB, as in the
    certificate's theta layout).  Returns G[b][u] = 2^k * E[L(Y^k) | S_0=b, x^k] where
    u = sum_j x_j 2^(j-1) (x_1 = LSB, referee convention).  Pure Python ints."""
    n = 1 << k
    # re-index output words to LSB = time 1
    idx = np.arange(n)
    rev = np.zeros(n, dtype=np.int64)
    for j in range(k):
        rev |= ((idx >> (k - 1 - j)) & 1) << j
    F = np.empty(n, dtype=object)
    F[rev] = [int(v) for v in Lw]          # F[u'] with u' bits = y_1..y_k, LSB=y_1
    F0 = F.copy(); F1 = F.copy()           # final ball irrelevant: ell depends on y only
    # F_t[s][w]: w bits 1..t are y's, bits t+1..k are x's.  Step t -> t-1 replaces y_t by x_t.
    for t in range(k, 0, -1):
        bit = 1 << (t - 1)
        w = np.arange(n)
        has = (w & bit) != 0
        w0 = w & ~bit; w1 = w | bit
        N0 = np.empty(n, dtype=object); N1 = np.empty(n, dtype=object)
        # x_t = 0 (positions where bit is 0):
        #   s=0: y=0, ball 0  -> 2*F0[w0]
        #   s=1: y=1 ball 0 (F0[w1]) or y=0 ball 1 (F1[w0])
        # x_t = 1:
        #   s=1: y=1, ball 1 -> 2*F1[w1]
        #   s=0: y=0 ball 1 (F1[w0]) or y=1 ball 0 (F0[w1])
        mixed = F0[w1] + F1[w0]
        N0 = np.where(has, mixed, 2 * F0[w0])
        N1 = np.where(has, 2 * F1[w1], mixed)
        F0, F1 = N0, N1
    return F0, F1      # G[0][u], G[1][u]


def main():
    args = sys.argv[1:]
    path = args[0]
    D = 10**9; slack = 8; own_h = '--own-h' in args
    if '--D' in args: D = int(args[args.index('--D') + 1])
    if '--slack' in args: slack = int(args[args.index('--slack') + 1])
    W = np.load(path)
    k = int(W['k']); z = W['z']; n = 1 << k
    assert z.shape == (2 * n,)
    theta = z[:n].reshape(-1, 2); h = z[n:]
    # ---- proposal (floats) ----
    t0 = time.time()
    mx = theta.max(1, keepdims=True)
    lse = mx + np.log(np.exp(theta - mx).sum(1, keepdims=True))
    ell = ((lse - theta) / np.log(2.0)).reshape(-1)
    ell = np.minimum(ell, 60.0)
    L = (np.ceil(ell * D) + slack).astype(np.int64)
    assert L.min() >= 0
    # ---- Kraft ----
    worst = kraft_check(L, D)
    assert worst <= 1, f"Kraft violated: {float(worst)}"
    t1 = time.time()
    # ---- exact expected lengths ----
    G0, G1 = expected_length_exact(L, k)
    t2 = time.time()
    scale = n * D
    # referee indexing: u = sum x_j 2^(j-1); sigma = (b, x_1..x_{k-1}) -> (b, u mod 2^(k-1))
    M = n // 2
    if own_h:
        # relative value iteration in floats on the exact rewards, then round
        Gf = [np.array([float(v) for v in G0]) / scale, np.array([float(v) for v in G1]) / scale]
        u = np.arange(n); x1 = u & 1
        r0 = Gf[0] - (x1 != 0); r1 = Gf[1] - (x1 != 1)
        hh = np.zeros((2, M))
        sig = u & (M - 1); nxt = u >> 1     # sigma index and x_2..x_k index
        for it in range(20000):
            # E h(sigma') for b=0: x1=0 -> h[0][nxt]; x1=1 -> avg
            avg = 0.5 * (hh[0][nxt] + hh[1][nxt])
            e0 = np.where(x1 == 0, hh[0][nxt], avg)
            e1 = np.where(x1 == 1, hh[1][nxt], avg)
            q0 = r0 + e0; q1 = r1 + e1
            T0 = np.full(M, -np.inf); T1 = np.full(M, -np.inf)
            np.maximum.at(T0, sig, q0); np.maximum.at(T1, sig, q1)
            d = np.concatenate([T0 - hh[0], T1 - hh[1]])
            if d.max() - d.min() < 1e-13 or it == 19999:
                print(f"  RVI: iterations {it}, span {d.max()-d.min():.3e}, gain range [{d.min():.10f},{d.max():.10f}]")
                break
            hh = 0.5 * hh + 0.5 * (np.stack([T0, T1]) - T0[0])
        Hint = [[int(round(v * scale)) for v in hh[0]], [int(round(v * scale)) for v in hh[1]]]
    else:
        # author's layout for h: index b*2^(k-1) + sum_{j=1}^{k-1} x_j 2^(k-1-j) (x_1 MSB)
        hb = h.reshape(2, M)
        sidx = np.arange(M); rv = np.zeros(M, dtype=np.int64)
        for j in range(k - 1):
            rv |= ((sidx >> (k - 2 - j)) & 1) << j
        Hint = [[0] * M, [0] * M]
        for b in range(2):
            for a in range(M):
                Hint[b][int(rv[a])] = int(round(float(hb[b][a]) * scale))
    # ---- exact bracket maximum ----
    best = None; arg = None
    for b in range(2):
        G = G0 if b == 0 else G1
        for u in range(n):
            x1 = u & 1
            sig = u & (M - 1)
            nx = u >> 1
            if b == x1:
                eH2 = 2 * Hint[b][nx]
            else:
                eH2 = Hint[0][nx] + Hint[1][nx]
            val = 2 * G[u] - 2 * scale * (1 if b != x1 else 0) + eH2 - 2 * Hint[b][sig]
            if best is None or val > best:
                best = val; arg = (b, u)
    bound = Fraction(best, 2 * scale)
    t3 = time.time()
    up10 = -((-bound.numerator * 10**10) // bound.denominator)
    print(f"k={k} D={D} slack={slack} own_h={own_h}")
    print(f"  max Kraft sum (rigorous upper bound) = 1 - {float(1 - worst):.4e}")
    print(f"  certified: C_TD <= {bound}  <= {up10}e-10")
    print(f"  argmax (b, x-index LSB=x1) = {arg};  times kraft {t1-t0:.1f}s, G {t2-t1:.1f}s, max {t3-t2:.1f}s")


if __name__ == '__main__':
    main()
