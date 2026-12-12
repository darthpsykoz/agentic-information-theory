"""Numerical value of the cubic coefficient beta_3 of the Kanoria-Montanari
renewal input (and hence, if 2026-12-12-codex-scheduled.md Claim 3 holds, of c_3).

Usage:  python3 cubic_coefficient.py [NMAX] [LMAX] [DEG] [fair]
        defaults NMAX=34 (window length), LMAX=400 (run-length cutoff), DEG=3.
        Results in the attempt file: `python3 cubic_coefficient.py 40 400` (cubic_coefficient_N40.log)
        and the fair-input higher-order run `python3 cubic_coefficient.py NMAX 400 DEG fair`.

Everything is in bits.  Notation follows 2026-12-03-codex-scheduled.md:
  g_l = 2^-l, a = (1/2) sum g_l l ln l, z_l = l ln l - a l, p_l(t) = g_l (1 + t z_l),
  X(t) = stationary alternating renewal source with run law p(t),
  F_n(t,d) = E log2 N on a window of n input bits (N = number of embeddings of the
  trace into the input window), A(t,d) = lim (F_n - F_{n-1}).
The script computes the Taylor coefficients [t^i d^j] F_n(t,d), i+j <= 3, EXACTLY
(up to floating point) for every n <= NMAX by a forward dynamic program over
(input bit, deletion bit) pairs.  Paths with >= 4 deletions carry weight O(d^4) and are
dropped; input-law factors are power series in t truncated at total degree 3.
The embedding count is computed by a lagged subsequence-embedding DP (offsets 0..K, K = DEG).
When every partial embedding of the trace prefix places the current trace symbol at
its actual input position (a fixed survivor) the count factorises; its log is banked
and the DP vector reset, which keeps the state space small.

Then beta_3 = sum_{i+j=3, j>=1} [t^i d^j] A
              + v/(4 ln2) + m1 v/(8 ln2) - (E[z_G b_G] - w/6)/(2 ln2),
the boxed formula of 2026-12-03-codex-scheduled.md, where the output-run part is
recomputed here directly from the output run generating function (1) of that file.
Checks: [d^1]A(0,d) = 1 + c_1; [d^2]A(0,d) = KM's c3 + c4 (fair input);
c_2(renewal) = KM's A2 - 1/(2 ln 2).
"""

import math
import sys
from collections import defaultdict

import numpy as np

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 34
LMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 400
DEG = int(sys.argv[3]) if len(sys.argv) > 3 else 3
FAIR = len(sys.argv) > 4 and sys.argv[4] == 'fair'  # fair iid input only
K = DEG  # maximal number of deletions kept (paths with more are O(d^(DEG+1)))
LN2 = math.log(2.0)

# ---------------------------------------------------------------- input law
ell = np.arange(1, LMAX + 1, dtype=float)
g = 2.0 ** (-ell)
lnl = ell * np.log(ell)
a = 0.5 * float(np.sum(g * lnl))
z = lnl - a * ell
assert abs(np.sum(g * z)) < 1e-12


def series_ratio(num, den):
    """Power series num/den in t, both given as coefficient lists, truncated at DEG."""
    out = [0.0] * (DEG + 1)
    for k in range(DEG + 1):
        s = num[k] if k < len(num) else 0.0
        for j in range(1, k + 1):
            if j < len(den):
                s -= den[j] * out[k - j]
        out[k] = s / den[0]
    return out


# pbar_a(t) = sum_{l>=a} p_l(t) : coefficients (P0[a], P1[a]) of 1, t
P0 = np.cumsum(g[::-1])[::-1]
P1 = np.cumsum((g * z)[::-1])[::-1]
# S_a(t) = sum_{j>=a} pbar_j(t)
S0 = np.cumsum(P0[::-1])[::-1]
S1 = np.cumsum(P1[::-1])[::-1]
assert abs(S0[0] - 2.0) < 1e-12  # mu(0) = 2
HAZ = {}   # later runs: P(L = a | L >= a)
HAZ0 = {}  # first (residual) run: P(R = a | R >= a), R ~ pbar_j / mu
for A_ in range(1, (0 if FAIR else NMAX + 3)):
    i = A_ - 1
    HAZ[A_] = series_ratio([g[i], g[i] * z[i]], [P0[i], P1[i]])
    HAZ0[A_] = series_ratio([P0[i], P1[i]], [S0[i], S1[i]])


def tvec_to_W(c):
    W = np.zeros((DEG + 1, DEG + 1))
    for i in range(DEG + 1):
        W[i, 0] = c[i]
    return W


TRI = np.array([[1.0 if i + j <= DEG else 0.0 for j in range(DEG + 1)]
                for i in range(DEG + 1)])


def mul_t(W, c):
    """Multiply bivariate weight W[i,j] (t^i d^j) by a series in t."""
    out = np.zeros_like(W)
    for k in range(DEG + 1):
        if c[k] != 0.0:
            out[k:, :] += c[k] * W[:DEG + 1 - k, :]
    return out * TRI


def keep(W):  # times (1-d)
    out = W.copy()
    out[:, 1:] -= W[:, :-1]
    return out * TRI


def delete(W):  # times d
    out = np.zeros_like(W)
    out[:, 1:] = W[:, :-1]
    return out * TRI


# ---------------------------------------------------------------- DP
# State after processing input position i:
#   first   : bool, still in the first (residual) run
#   age     : length so far of the current run
#   xb      : tuple of the last <=K+1 input bits (positions i-K..i), current bit normalised to 0
#   mb      : tuple of the last <=K+1 mask bits (1 = deleted)
#   k       : total deletions so far (<= 3)
#   J       : not stored (J = i - K is the last processed trace index)
#   gv      : tuple of 4 embedding counts (offsets 0..K, K = DEG) for trace index J
# Weight: bivariate truncated series W.


def locate(i, xb, mb, k, J):
    """Return (bit of y_J, actual position of y_J) using buffer for positions i-len+1..i."""
    L = len(xb)
    start = i - L + 1
    dels_before = k - sum(mb)  # deletions at positions < start
    rank = start - 1 - dels_before
    for idx in range(L):
        if mb[idx] == 0:
            rank += 1
            if rank == J:
                return xb[idx], start + idx
    return None, None


def advance(gv, J, i, xb, mb, k, nlimit):
    """Process trace index J (needs input positions J..J+3 <= i within buffer).
    Positions > nlimit are absent. Returns new gv and actual offset of y_J."""
    yb, q = locate(i, xb, mb, k, J)
    L = len(xb)
    start = i - L + 1
    new = [0] * (K + 1)
    run = 0
    for o in range(K + 1):
        run += gv[o]
        pos = J + o
        if pos <= nlimit and start <= pos <= i and xb[pos - start] == yb:
            new[o] = run
    return tuple(new), q - J


def finalize(state_gv, i, xb, mb, k):
    """Embedding count on window [1,i] given the DP vector for trace index i-3 (or the
    initial vector if i < 4).  Remaining trace indices are processed with no lookahead."""
    m = i - k
    J = i - K if i >= K + 1 else 0
    gv = state_gv
    for jj in range(J + 1, m + 1):
        gv, _ = advance(gv, jj, i, xb, mb, k, i)
    return sum(gv[o] for o in range(0, k + 1))


def run():
    states = defaultdict(lambda: np.zeros((DEG + 1, DEG + 1)))
    F = {}
    bank = np.zeros((DEG + 1, DEG + 1))
    # position 1: x_1 = 0 by complement symmetry; first run age 1
    W1 = np.zeros((DEG + 1, DEG + 1)); W1[0, 0] = 1.0
    init_g = tuple([1] + [0] * K)
    f0, a0 = (False, 0) if FAIR else (True, 1)
    states[(f0, a0, (0,), (0,), 0, init_g)] += keep(W1)
    states[(f0, a0, (0,), (1,), 1, init_g)] += delete(W1)
    for i in range(1, NMAX + 1):
        # F_i
        tot = bank.copy()
        for (first, age, xb, mb, k, gv), W in states.items():
            if k == 0:
                continue
            N = finalize(gv, i, xb, mb, k)
            assert N >= 1
            tot += W * math.log2(N)
        F[i] = tot
        if i == NMAX:
            break
        new_states = defaultdict(lambda: np.zeros((DEG + 1, DEG + 1)))
        ip = i + 1
        for (first, age, xb, mb, k, gv), W in states.items():
            h = [0.5] + [0.0] * DEG if FAIR else (HAZ0 if first else HAZ)[age]
            stay = [1.0 - h[0]] + [-c for c in h[1:]]
            for flip, fac in ((0, stay), (1, h)):
                Wx = mul_t(W, fac)
                if not Wx.any():
                    continue
                if flip:
                    nfirst, nage = False, (0 if FAIR else 1)
                    nxb = tuple(1 - b for b in xb) + (0,)  # renormalise current bit to 0
                else:
                    nfirst, nage = first, (0 if FAIR else age + 1)
                    nxb = xb + (0,)
                for dbit in (0, 1):
                    nk = k + dbit
                    if nk > K:
                        continue
                    Wm = delete(Wx) if dbit else keep(Wx)
                    if not Wm.any():
                        continue
                    nmb = mb + (dbit,)
                    bx, bm = nxb[-(K + 1):], nmb[-(K + 1):]
                    ngv = gv
                    J = ip - K
                    if J >= 1:
                        ngv, oact = advance(gv, J, ip, bx, bm, nk, ip + 10)
                        nz = [o for o in range(K + 1) if ngv[o] != 0]
                        assert ngv[oact] >= 1
                        if nz == [oact]:
                            if ngv[oact] > 1:
                                bank += Wm * math.log2(ngv[oact])
                            unit = [0] * (K + 1); unit[oact] = 1
                            ngv = tuple(unit)
                    new_states[(nfirst, nage, bx, bm, nk, ngv)] += Wm
        states = new_states
        print(f"n={ip:3d} states={len(states)}", file=sys.stderr, flush=True)
    return F


def output_run_part():
    """v, m1, E[z b], w and the [d^2],[d^3] coefficients of -( (1-d) D(q||g)/nu ) in bits,
    computed from the output run generating function with t = d by truncated series."""
    # bivariate in (d, s): coefficients up to d^3, s^LS
    LS = min(LMAX, 300)
    # P_d(u) = sum_l g_l (1 + d z_l) u^l ;  u = d + (1-d) s
    # Q = (P(u) - P(d)) / (1 - P(d) P(u))
    from numpy.polynomial import polynomial as Pn
    D3 = DEG + 1

    def zeros():
        return np.zeros((D3, LS + 1))

    def mul(A_, B_):
        out = zeros()
        for i in range(D3):
            for j in range(D3 - i):
                if A_[i].any() and B_[j].any():
                    out[i + j] += np.convolve(A_[i], B_[j])[:LS + 1]
        return out

    # u^l as series: (d + (1-d)s)^l, d-degree <= 3
    Pu = zeros()
    cur = zeros(); cur[0, 0] = 1.0
    U = zeros(); U[0, 1] = 1.0; U[1, 0] = 1.0; U[1, 1] = -1.0
    coef0 = np.concatenate([[0.0], g[:LS]])
    coef1 = np.concatenate([[0.0], (g * z)[:LS]])
    for l_ in range(1, LS + 1):
        cur = mul(cur, U)
        Pu[:] += coef0[l_] * cur
        Pu[1:] += coef1[l_] * cur[:-1]
    # P(d) as series in d: sum_l g_l (1+d z_l) d^l
    Pd = zeros()
    for l_ in range(1, D3):
        Pd[l_, 0] += g[l_ - 1]
        if l_ + 1 < D3:
            Pd[l_ + 1, 0] += g[l_ - 1] * z[l_ - 1]
    num = Pu - Pd
    den = -mul(Pd, Pu); den[0, 0] += 1.0
    # invert den (den[0] = 1 at d^0 since P(d) = O(d))
    inv = zeros(); inv[0, 0] = 1.0
    E = den.copy(); E[0, 0] -= 1.0  # den = 1 + E, E = O(d)
    term = inv.copy()
    for _ in range(D3):
        term = -mul(term, E)
        inv += term
    Q = mul(num, inv)
    q = Q[:, 1:LS + 1]  # q[j, l-1] = [d^j] q_l
    gg = g[:LS]
    assert np.allclose(q[0], gg, atol=1e-14)
    zz = z[:LS]
    assert np.max(np.abs(q[1] - gg * zz)) < 1e-12
    b = q[2] / gg
    e3 = q[3] / gg
    v = float(np.sum(gg * zz ** 2))
    w = float(np.sum(gg * zz ** 3))
    m1 = float(np.sum(ell[:LS] * gg * zz))
    Ezb = float(np.sum(gg * zz * b))
    # direct series: D(q||g) = sum g (1+x) ln(1+x), x = d z + d^2 b + d^3 e3  (nats)
    D2 = v / 2
    D3c = Ezb - w / 6
    nu1 = float(np.sum(ell[:LS] * q[1]))
    nu2 = float(np.sum(ell[:LS] * q[2]))
    # (1-d) D / nu, nu = 2 + nu1 d + ...
    out2 = -(D2 / 2) / LN2
    out3 = -((D3c / 2) - D2 / 2 - D2 * nu1 / 4) / LN2
    return dict(v=v, w=w, m1=m1, nu1=nu1, nu2=nu2, Ezb=Ezb, out2=out2, out3=out3,
                check_b=b[:6])


def main():
    F = run()
    if FAIR:
        print('fair iid input: [d^j] (F_n - F_{n-1}), bits; I(U;d) - (1-h(d)) = -d + A(0,d)')
        for n in sorted(F)[1:]:
            Dn = F[n] - F[n - 1]
            print(f'{n:3d} ' + ' '.join(f'{Dn[0, j]: .12e}' for j in range(1, DEG + 1)))
        return
    ns = sorted(F)
    print("a =", a)
    print("n   [d1]A(0)   [d2]A(0)   [d3]A(0)   [t1d2]   [t2d1]   [t1d1]  sum_{i+j=3}")
    prev = None
    rows = []
    for n in ns:
        if n >= 2:
            Dn = F[n] - F[n - 1]
            s3 = Dn[0, 3] + Dn[1, 2] + Dn[2, 1]
            rows.append((n, Dn, s3))
            print(f"{n:3d} {Dn[0,1]: .12f} {Dn[0,2]: .12f} {Dn[0,3]: .12f} {Dn[1,2]: .12f}"
                  f" {Dn[2,1]: .12f} {Dn[1,1]: .12f} {s3: .12f}")
    n, Dn, s3 = rows[-1]
    o = output_run_part()
    print("output-run quantities:", {k_: o[k_] for k_ in ('v', 'w', 'm1', 'nu1', 'Ezb')})
    print("m1 vs nu1 (should agree):", o['m1'], o['nu1'])
    c1 = Dn[0, 1] - 1.0
    c2_fair = Dn[0, 2]
    c2 = Dn[0, 2] + Dn[1, 1] + o['out2']
    beta3_fair = Dn[0, 3]
    beta3 = s3 + o['out3']
    print(f"c1            = {c1:.12f}   (problem: 0.288530...)")
    print(f"c2 fair input = {c2_fair:.12f}   (KM c3+c4 = {-0.88636960+0.69001321:.8f})")
    print(f"c2 renewal    = {c2:.12f}   (KM A2 - 1/(2ln2) = {1.67814594-1/(2*LN2):.8f})")
    print(f"cubic coeff, fair iid input  = {beta3_fair:.12f}")
    print(f"beta_3 (renewal X^dagger)    = {beta3:.12f}")
    print(f"  in KM normalisation A_3 = beta_3 + 1/(6 ln2) = {beta3 + 1/(6*LN2):.12f}")


if __name__ == "__main__":
    main()
