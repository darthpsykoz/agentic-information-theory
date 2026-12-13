"""Independent referee verifier (2026-12-13) for the open-loop de Bruijn dual bound on the
binary Ising channel without feedback.  Written from scratch; it reads only the certificate
data (cert/Lq_m{m}.npy: flat array L[c*2+y] = -log2 Q(y|c), context c = (y_1..y_m) big-endian,
y_1 oldest) and shares no code with ising_core.py / verify_upper.py.

Bound being certified.  For x_0 fixed and any x^n, given x^n the outputs are independent,
Y_t ~ W(.|x_{t-1},x_t) (W = point mass at x_t if x_{t-1}=x_t, else uniform), so with
Q^n(y^n) = 2^{-m} prod_{t>m} Q(y_t|y_{t-m}^{t-1}),
   D(P_{Y^n|x^n} || Q^n) = m - #flips(x_0^m) + sum_{t=m+1}^n r(x_{t-m-1}^t),
   r(w) = E[-log2 Q(Y_{m+1}|Y^m) | w] - 1[w_{m+1} != w_{m+2}].
If r(w) + phi(s) - phi(s') <= rho_bar for every edge s=w_1^{m+1} -> s'=w_2^{m+2}, then
max_x D <= m + (n-m) rho_bar + span(phi), and I(X^n;Y^n) <= max_x D for every input law,
so C_Ising <= rho_bar.

Rigour.
 * Test kernel (exact): for each context, the smaller of the two normalized float
   probabilities is taken as an exact binary rational q_s (the float itself); the larger is
   1 - q_s exactly.  This is a genuine probability kernel.
 * Logs: rigorous rational enclosures of ln via the atanh series with explicit remainder
   bound and outward rounding to multiples of 2^-PREC (Python Fractions / integers only).
 * r_up(w): exact integer arithmetic over the full output support (probability 2^-#flips each).
 * phi: float64 potentials from Bellman-Ford longest paths with weights r - lambda', where
   lambda' = Karp value + margin; converted to exact rationals.  The final max is exact.
 * Karp's algorithm (float64) reports the max cycle mean rho(Q) itself (not rigorous; for
   comparison only).

Usage: python3 referee_verify_exact.py m cert/Lq_m{m}.npy
"""
import sys
from fractions import Fraction
import numpy as np

PREC = 160  # bits for outward rounding of log enclosures
ONE = 1 << PREC


def _round_down(fr):
    return Fraction((fr.numerator * ONE) // fr.denominator, ONE)


def _round_up(fr):
    return Fraction(-((-fr.numerator * ONE) // fr.denominator), ONE)


def atanh_series(z, terms=60):
    """Enclosure [lo, hi] of 2*atanh(z) = ln((1+z)/(1-z)) for rational |z| <= 1/3."""
    assert abs(z) <= Fraction(1, 3)
    s = Fraction(0)
    zz = z * z
    p = z
    for j in range(terms):
        s += p / (2 * j + 1)
        p = _round_down(p * zz) if p >= 0 else _round_up(p * zz)  # keep size bounded
        s = Fraction(s)
    # truncation remainder |R| <= |z|^{2N+1}/((2N+1)(1-z^2)); rounding of p adds <= terms*2^-PREC
    N = terms
    rem = abs(z) ** (2 * N + 1) / ((2 * N + 1) * (1 - zz)) + Fraction(terms * 4, ONE)
    lo = 2 * (s - rem)
    hi = 2 * (s + rem)
    return _round_down(lo), _round_up(hi)


def ln2_enclosure():
    return atanh_series(Fraction(1, 3), terms=120)  # ln 2 = 2 atanh(1/3)


LN2_LO, LN2_HI = None, None


def ln_enclosure(x):
    """Enclosure of ln x, x a positive Fraction."""
    k = 0
    while x > Fraction(4, 3):
        x /= 2; k += 1
    while x < Fraction(2, 3):
        x *= 2; k -= 1
    z = (x - 1) / (x + 1)  # |z| <= 1/7
    lo, hi = atanh_series(z)
    if k >= 0:
        return lo + k * LN2_LO, hi + k * LN2_HI
    return lo + k * LN2_HI, hi + k * LN2_LO


def neglog2_upper(q):
    """Rigorous upper bound on -log2 q for rational 0 < q < 1."""
    lo, hi = ln_enclosure(q)
    a = -lo  # >= -ln q >= 0 (up to the enclosure)
    return _round_up(a / LN2_LO) if a >= 0 else _round_up(a / LN2_HI)


def exact_kernel(Lq, m):
    nC = 2 ** m
    Q = np.exp2(-Lq.reshape(nC, 2))
    Q = Q / Q.sum(axis=1, keepdims=True)
    q0 = []
    for c in range(nC):
        a, b = float(Q[c, 0]), float(Q[c, 1])
        if a <= b:
            s = Fraction(a); q0.append(s)
        else:
            s = Fraction(b); q0.append(1 - s)
        assert s > 0
    return q0  # exact Fraction Q(0|c)


def windows_support(m):
    """For each window w (int, big-endian w_1..w_{m+2}) yield (w, flips, list of output ints)."""
    for wv in range(2 ** (m + 2)):
        w = [(wv >> (m + 1 - j)) & 1 for j in range(m + 2)]
        ys = [0]
        f = 0
        for t in range(m + 1):
            if w[t] == w[t + 1]:
                ys = [(y << 1) | w[t + 1] for y in ys]
            else:
                f += 1
                ys = [(y << 1) | b for y in ys for b in (0, 1)]
        yield wv, w, f, ys


def karp(R, m):
    """Max cycle mean on de Bruijn graph B_{m+1}, edge reward R[w] (w = s<<1|a)."""
    n = 2 ** (m + 1)
    src = np.arange(2 ** (m + 2)) >> 1
    dst = np.arange(2 ** (m + 2)) & (n - 1)
    D = np.full((n + 1, n), -np.inf)
    D[0, :] = 0.0
    for k in range(1, n + 1):
        cand = D[k - 1, src] + R
        Dk = np.full(n, -np.inf)
        np.maximum.at(Dk, dst, cand)
        D[k] = Dk
    ks = np.arange(n)[:, None]
    with np.errstate(invalid='ignore'):
        vals = (D[n][None, :] - D[:n]) / (n - ks)
    vals = np.where(np.isfinite(D[:n]), vals, np.inf)
    return float(np.max(np.min(vals, axis=0)))


def potentials(R, m, lam):
    n = 2 ** (m + 1)
    src = np.arange(2 ** (m + 2)) >> 1
    dst = np.arange(2 ** (m + 2)) & (n - 1)
    phi = np.zeros(n)
    for it in range(4 * n):
        cand = phi[src] + R - lam
        new = phi.copy()
        np.maximum.at(new, dst, cand)
        if np.array_equal(new, phi):
            break
        phi = new
    return phi


def main(m, path):
    global LN2_LO, LN2_HI
    LN2_LO, LN2_HI = ln2_enclosure()
    Lq = np.load(path)
    assert Lq.shape == (2 ** (m + 1),)
    q0 = exact_kernel(Lq, m)
    # rigorous upper bounds on L(c,y) = -log2 Q(y|c), as integers over 2^PREC
    Lup = []
    Lf = []
    for c in range(2 ** m):
        for qq in (q0[c], 1 - q0[c]):
            u = neglog2_upper(qq)
            Lup.append(u.numerator * (ONE // u.denominator))
            Lf.append(-np.log2(float(qq)))
    Lf = np.array(Lf)
    # float rewards (for Karp) and exact upper rewards (as Fractions)
    R = np.zeros(2 ** (m + 2))
    Rup = [None] * (2 ** (m + 2))
    for wv, w, f, ys in windows_support(m):
        flip = 1 if w[m] != w[m + 1] else 0
        R[wv] = Lf[ys].sum() / 2 ** f - flip
        Rup[wv] = Fraction(sum(Lup[y] for y in ys), ONE << f) - flip
    lam = karp(R, m)
    phi = potentials(R, m, lam + 1e-11)
    phiF = [Fraction(float(x)) for x in phi]
    n = 2 ** (m + 1)
    rho_bar = max(Rup[wv] + phiF[wv >> 1] - phiF[wv & (n - 1)] for wv in range(2 ** (m + 2)))
    print(f'm={m}: Karp float max-cycle-mean rho(Q) = {lam:.13f}')
    print(f'm={m}: RIGOROUS (exact rational) C_Ising <= {float(rho_bar):.13f}'
          f'  [exact bound < {_round_up(rho_bar).__float__():.16f}]')
    # sanity: decimal upper digits
    num = rho_bar
    digits = (num.numerator * 10 ** 12 + num.denominator - 1) // num.denominator
    print(f'm={m}: rho_bar <= {digits}e-12')
    return lam, rho_bar


if __name__ == '__main__':
    main(int(sys.argv[1]), sys.argv[2])
