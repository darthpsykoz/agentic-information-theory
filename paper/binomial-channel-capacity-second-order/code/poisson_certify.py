#!/usr/bin/env python3
"""Certified enclosures for the Poisson endpoint problem of the binomial channel.

Computes, in outward-rounded interval arithmetic (mpmath `iv`, 60 digits, all
inputs exact rationals), rigorous enclosures of
  * B      = min F(sigma), the value of the Poisson endpoint variational problem,
  * Sigma  = sum_{s>=0} (d_s - q_s),
  * kappa  = 2 (Sigma - B) / sqrt(pi/(2e))   (second-order capacity coefficient),
  * x_1    = first positive support point of the minimiser sigma_*,
  * w_0    = sigma_*({0}),
and asserts that every decimal printed in the paper is an outward rounding of
the certified interval (lower ends rounded down, upper ends rounded up).

Ingredients (see the paper, Appendix D):
  * weak duality F(sigma) = D(f) + sum_s H(a_s, b_s) + int G_f dsigma for any
    dual vector f with G_f = r + sum_{s<=m} f_s k_s >= 0 on [0, inf);
  * a primal measure (14 atoms + density c x^{-1/2} on [T, inf)) for the upper
    bound on B;
  * Euler's constant from H_1000 and the enveloping digamma series (checked
    against iv.euler); E_1 from its convergent series (x <= 30) or from the
    enveloping asymptotic series of e^x E_1(x) (x > 30);
  * dual feasibility G_f >= 0 on [0, inf): G_f/k_1 cells on (0, 0.6], Taylor
    cells with interval bounds on G_f'' on [0.6, X_big] (explicit convex cells
    at the touching points), and a polynomial with nonnegative shifted
    coefficients for x >= X_big, using e^x E_1(x) >= 1/(x+1);
  * Stirling / harmonic enveloping remainders for the infinite tails;
  * localisation of x_1 and Hermite-polynomial certificates for w_0, using the
    Poisson optimality conditions G_* >= 0, G_* = 0 on supp sigma_*, a_0 = 1.

Usage:  python3 poisson_certify.py        (about one minute)
Needs mpmath (tested with 1.3.0).  Prints ALL CHECKS PASSED on success.
"""
import json
import os
import sys
from fractions import Fraction as Q
from math import factorial, comb

from mpmath import iv, libmp

iv.dps = 60
HERE = os.path.dirname(os.path.abspath(__file__))


def I(v):
    """Exact rational (Fraction/int/str) -> thin interval."""
    if not isinstance(v, Q):
        v = Q(v)
    return iv.mpf(v.numerator) / v.denominator


def to_q(v):
    """Lower endpoint of an iv number as an exact Fraction."""
    return Q(*libmp.to_rational(v.a._mpi_[0]))


def hull(a, b):
    return iv.mpf([min(a.a, b.a), max(a.b, b.b)])


def absmax(v):
    return max(abs(v.a), abs(v.b))


# ---------------------------------------------------------------- constants
def euler_gamma():
    n = 1000
    H = iv.mpf(0)
    for j in range(1, n + 1):
        H += iv.mpf(1) / j
    nn = iv.mpf(n)
    base = (H - iv.log(nn) - 1 / (2 * nn) + 1 / (12 * nn**2)
            - 1 / (120 * nn**4) + 1 / (252 * nn**6))
    g = iv.mpf([(base - 1 / (240 * nn**8)).a, base.b])
    e = iv.euler
    assert g.a <= e.b and e.a <= g.b, "own gamma enclosure disagrees with iv.euler"
    return g


GAMMA = euler_gamma()
PI = iv.pi
E = iv.exp(iv.mpf(1))
BETA = 1 / iv.sqrt(2 * E)
CC = 1 / iv.sqrt(2 * PI * E)          # c = (2 pi e)^(-1/2)


def d_and_q(S):
    """d_s = exp(h_s-(1+gamma)s)/s!, h_s = s H_{s-1};  q_s = beta 4^-s C(2s,s)."""
    d = [iv.mpf(1)]
    q = [BETA]
    H = iv.mpf(0)          # H_{s-1}
    for s in range(1, S + 1):
        if s == 1:
            d.append(iv.exp(-(1 + GAMMA)))
        else:
            d.append(d[-1] * iv.exp(H - GAMMA) / s)   # h_s-h_{s-1} = H_{s-1}+1
        H += iv.mpf(1) / s
        q.append(q[-1] * (2 * s - 1) / (2 * s))
    return d, q


# ---------------------------------------------------------------- E_1, r
def E1_point(x):
    """Enclosure of E_1(x) for rational x > 0."""
    x = Q(x)
    X = I(x)
    if x <= 30:
        total = -GAMMA - iv.log(X)
        term = iv.mpf(1)
        k = 0
        while True:
            k += 1
            term = term * X / k            # x^k/k!
            total += (term / k) * (1 if k % 2 else -1)
            if k > 2 * x + 10:
                nxt = term * X / (k + 1) / (k + 1)
                if nxt.b < iv.mpf(10) ** (-75):
                    break
        # alternating, decreasing after k > x: remainder bounded by next term
        return iv.mpf([total.a - nxt.b, total.b + nxt.b])
    # e^x E_1(x) between consecutive partial sums of sum (-1)^k k!/x^(k+1)
    N = 24
    S = iv.mpf(0)
    for k in range(N):
        S += (1 if k % 2 == 0 else -1) * iv.mpf(factorial(k)) / X**(k + 1)
    S2 = S + (1 if N % 2 == 0 else -1) * iv.mpf(factorial(N)) / X**(N + 1)
    return iv.exp(-X) * hull(S, S2)


def r_derivs_point(x):
    X = I(x)
    e1 = E1_point(x)
    ex = iv.exp(-X)
    return X * e1, e1 - ex, ex * (1 - 1 / X)


def r2_cell(X):
    return iv.exp(-X) * (1 - 1 / X)


# ---------------------------------------------------------------- kernels
def kernel_derivs(X, m):
    """k_s, k_s', k_s'' for s=0..m at interval X (k_{-1}=k_{-2}=0)."""
    k = [iv.exp(-X)]
    for s in range(1, m + 1):
        k.append(k[-1] * X / s)
    k1 = [k[0] * -1] + [k[s - 1] - k[s] for s in range(1, m + 1)]
    k2 = [k[0]] + [k[0] * -2 + k[1]] + [k[s - 2] - 2 * k[s - 1] + k[s] for s in range(2, m + 1)]
    return k, k1, k2


def G_point(f, x, m):
    """G_f, G_f', G_f'' at rational point x."""
    X = I(x)
    k, k1, k2 = kernel_derivs(X, m)
    r0, r1, r2 = r_derivs_point(x)
    G = r0 + sum((fs * ks for fs, ks in zip(f, k)), iv.mpf(0))
    G1 = r1 + sum((fs * ks for fs, ks in zip(f, k1)), iv.mpf(0))
    G2 = r2 + sum((fs * ks for fs, ks in zip(f, k2)), iv.mpf(0))
    return G, G1, G2


def G2_cell(f, lo, hi, m):
    X = iv.mpf([I(lo).a, I(hi).b])
    k, k1, k2 = kernel_derivs(X, m)
    return r2_cell(X) + sum((fs * ks for fs, ks in zip(f, k2)), iv.mpf(0))


# ---------------------------------------------------------------- dual check
def check_dual_feasible(fq, touch, X_big, label):
    """Prove G_f(x) = r(x) + sum_{s<=m} f_s k_s(x) >= 0 on [0, inf).

    fq: list of Fractions (f_0 must be 0).  touch: approximate touching points.
    """
    m = len(fq) - 1
    assert fq[0] == 0
    f = [I(v) for v in fq]
    stats = {'small': 0, 'taylor': 0, 'convex': 0}

    # (i) (0, 0.6]: G_f/k_1 = e^x E_1(x) + sum_{s>=1} f_s x^{s-1}/s!, e^xE_1 decreasing
    lo = Q(0)
    step = Q(1, 200)
    while lo < Q(3, 5):
        hi = lo + step
        X = iv.mpf([I(lo).a, I(hi).b])
        poly = iv.mpf(0)
        for s in range(m, 0, -1):
            poly = poly * X + f[s] / factorial(s)
        val = iv.exp(I(hi)) * E1_point(hi) + poly
        assert val.a > 0, (label, 'small-x cell', lo)
        stats['small'] += 1
        lo = hi

    # (ii) [0.6, X_big]: Taylor cells; convex cells around touching points
    cells = []
    for t in touch:
        tq = Q(t).limit_denominator(10**18)
        # refine the touching point by a few Newton steps on G_f' (point evals)
        for _ in range(6):
            _, g1, g2 = G_point(f, tq, m)
            mid1 = to_q(g1)
            mid2 = to_q(g2)
            if mid2 <= 0:
                break
            tq = Q(tq - mid1 / mid2).limit_denominator(10**30)
        if all(abs(tq - c0) > Q(1, 100) for c0 in cells):
            cells.append(tq)

    def ok_taylor(a, b):
        c = (a + b) / 2
        h = I((b - a) / 2)
        G, G1, _ = G_point(f, c, m)
        G2 = G2_cell(f, a, b, m)
        low = G - abs(G1) * h - iv.mpf(absmax(G2)) * h * h / 2
        if low.a > 0:
            stats['taylor'] += 1
            return True
        if G2.a > 0:
            low2 = G - G1 * G1 / (2 * G2.a)
            if low2.a > 0:
                stats['convex'] += 1
                return True
        return False

    def cover(a, b, depth=0):
        if ok_taylor(a, b):
            return
        assert depth < 40, (label, 'cell failed', float(a), float(b))
        mid = (a + b) / 2
        cover(a, mid, depth + 1)
        cover(mid, b, depth + 1)

    # explicit symmetric convex cells around touching points
    segs = []
    for tq in sorted(cells):
        h = Q(1, 64)
        while True:
            a, b = tq - h, tq + h
            c = tq
            G, G1, _ = G_point(f, c, m)
            G2 = G2_cell(f, a, b, m)
            if G2.a > 0 and (G - G1 * G1 / (2 * G2.a)).a > 0:
                stats['convex'] += 1
                segs.append((a, b))
                break
            h /= 2
            assert h > Q(1, 2**40), (label, 'touch cell', float(tq), G, G1, G2)
    start = Q(3, 5)
    for a, b in segs:
        assert a > start
        cover(start, a)
        start = b
    cover(start, Q(X_big))

    # (iii) x >= X_big: e^x G_f >= x/(x+1) + P(x), check (x+1)P(x)+x shifted coefficients
    P = [Q(0)] + [fq[s] / factorial(s) for s in range(1, m + 1)]
    Qp = [Q(0)] * (m + 2)
    for j, c in enumerate(P):
        Qp[j] += c
        Qp[j + 1] += c
    Qp[1] += 1
    Xb = Q(X_big)
    shifted = [sum(Qp[j] * comb(j, i) * Xb**(j - i) for j in range(i, len(Qp)))
               for i in range(len(Qp))]
    assert min(shifted) >= 0 and shifted[0] > 0, (label, 'large-x polynomial')
    return stats, [float(t) for t in cells]


def dual_objective(fq, d):
    tot = iv.mpf(0)
    for s, v in enumerate(fq):
        tot += d[s] * (1 - iv.exp(I(v)))
    return tot


# ---------------------------------------------------------------- primal
def primal_value(w0, xs, ws, T, d, q, S):
    """F(sigma) for sigma = w0 delta_0 + sum w_i delta_{x_i} + c x^{-1/2} 1{x>=T} dx."""
    T = Q(T)
    TI = I(T)
    # penalty
    pen = iv.mpf(0)
    for x, w in zip(xs, ws):
        pen += I(w) * I(x) * E1_point(x)
    # tail density penalty: 0 <= c int_T^inf x^{1/2} E_1(x) dx <= c int_T^inf x^{-1/2} e^{-x} <= c T^{-1/2} e^{-T}
    pen += iv.mpf([0, (CC / iv.sqrt(TI) * iv.exp(-TI)).b])
    # outputs
    atoms = [I(w) * iv.exp(-I(x)) for x, w in zip(xs, ws)]
    Xs = [I(x) for x in xs]
    eT = iv.exp(-TI)
    G = iv.mpf([(eT / iv.sqrt(TI) * (1 - 1 / (2 * TI))).a, (eT / iv.sqrt(TI)).b])  # Gamma(1/2,T)
    Tpow = eT / iv.sqrt(TI)            # T^{s-1/2} e^{-T} / s!  at s=0
    total = pen
    for s in range(S + 1):
        a = CC * G + sum(atoms, iv.mpf(0)) + (I(w0) if s == 0 else 0)
        total += a * iv.log(a / d[s]) - a + d[s]
        # next: Gamma(s+3/2,T)/(s+1)! = ((s+1/2) Gamma(s+1/2,T)/s! + T^{s+1/2} e^{-T}/s!)/(s+1)
        Tpow_next = Tpow * TI                    # T^{s+1/2} e^{-T}/s!
        G = ((s + iv.mpf(1) / 2) * G + Tpow_next) / (s + 1)
        Tpow = Tpow_next / (s + 1)
        atoms = [a_ * X / (s + 1) for a_, X in zip(atoms, Xs)]
    # tail s > S: |a_s - q_s| <= M xmax^s/s! + c T^{s+1/2}/((s+1/2) s!)  (tiny)
    xmax = max(max(Q(x) for x in xs), T)
    M = sum(Q(w) for w in ws) + 1
    s0 = S + 1
    assert Q(xmax) * 2 < s0
    # crude: M xmax^s/s! + c T^{s+1/2}/s! <= (M+T) xmax^s / s! ; bound by c_s 1e-6 / s
    lhs = (iv.mpf(int(M)) + iv.mpf(int(T) + 1)) * iv.mpf(int(xmax) + 1)**s0 / iv.mpf(factorial(s0))
    cs0 = CC / iv.sqrt(iv.mpf(s0))
    assert (lhs * s0 / cs0).b < 1e-6
    # H(a,d) <= (a-d)^2/d, |q_s-d_s| <= c_s (1/(24s) + 1/(85 s^3)), d_s >= c_s e^{-1/(6s)}
    k = (iv.mpf(1) / 24 + iv.mpf(1) / (85 * s0**2) + iv.mpf(10)**-6)**2 * iv.exp(iv.mpf(1) / (6 * s0))
    tail = CC * k * 2 / (3 * iv.mpf(S)**iv.mpf(1.5))       # sum_{s>S} s^{-5/2} <= (2/3) S^{-3/2}
    return total + iv.mpf([0, tail.b])


def sum_d_minus_q(d, q, S):
    part = sum((d[s] - q[s] for s in range(S + 1)), iv.mpf(0))
    # for s > S: d_s - q_s = c s^{-1/2} * t_s, t_s in [-1/(24s) - 1/(180 s^3), -1/(24s) + K/s^2]
    SS = iv.mpf(S)
    # sum_{s>S} s^{-3/2} in [2/sqrt(S+1) + (S+1)^{-3/2}/2, 2/sqrt(S+1/2)]  (convexity)
    lo32 = 2 / iv.sqrt(SS + 1) + (SS + 1)**iv.mpf(-1.5) / 2
    hi32 = 2 / iv.sqrt(SS + iv.mpf(1) / 2)
    s52 = 2 / (3 * SS**iv.mpf(1.5))          # >= sum_{s>S} s^{-5/2}
    s72 = 2 / (5 * SS**iv.mpf(2.5))          # >= sum_{s>S} s^{-7/2}
    K = iv.mpf('0.0063')
    tail_lo = -CC / 24 * hi32 - CC / 180 * s72
    tail_hi = -CC / 24 * lo32 + CC * K * s52
    return part + iv.mpf([tail_lo.a, tail_hi.b])


def check_tail_constant_K(S):
    """Verify the constant K=0.0063 in d_s-q_s <= c_s(-1/(24s)+K/s^2) for s > S.

    With u=ln(d_s/c_s) in [-1/(6s), -1/(6s)+1/(90s^3)], v=ln(q_s/c_s) in
    [-1/(8s)-1/(2880s^3), -1/(8s)+1/(180s^3)]: e^u-e^v = e^v(e^{u-v}-1),
    y=u-v in [-1/(24s)-1/(180s^3), -1/(24s)+33/(2880s^3)], e^y-1 <= y+y^2/2,
    e^v >= 1+v.  The bound below is decreasing in s, so s=S+1 suffices.
    """
    s = iv.mpf(S + 1)
    ylo = -1 / (24 * s) - 1 / (180 * s**3)
    yhi = -1 / (24 * s) + iv.mpf(33) / (2880 * s**3)
    vlo = -1 / (8 * s) - 1 / (2880 * s**3)
    upper = (1 + vlo) * (yhi + ylo * ylo / 2)       # both factors' signs: (1+vlo)>0, bracket<0
    bound = (upper + 1 / (24 * s)) * s * s
    assert bound.b < 0.0063, bound
    lower = ylo                                       # e^v <= 1 and e^y - 1 >= y
    assert (lower + 1 / (24 * s) + 1 / (180 * s**3)).a >= -1e-50


# ---------------------------------------------------------------- Claim 3
def claim3(fq, B_up, D_lo, d, a_region, conv_region, alpha, beta, excl_hi, j_mass,
           label, exist, second=None):
    """Re-derive the first-atom statements from a dual witness f and gap delta."""
    m = len(fq) - 1
    f = [I(v) for v in fq]
    delta = iv.mpf((B_up - D_lo).b)
    b = [d[s] * iv.exp(f[s]) for s in range(m + 1)]
    # choose u0 with b_s e^{-u0} u0^2/2 > delta for all 1<=s<=m
    bmin = min(bs.a for bs in b[1:])
    u0 = iv.mpf((iv.sqrt(2 * delta / bmin) * iv.mpf('1.02')).b)
    for bs in b[1:]:
        assert (bs * iv.exp(-u0) * u0 * u0 / 2).a > delta.b
    Cu = 2 * iv.exp(u0) * delta            # sum_{s=1}^m b_s u_s^2 <= Cu
    a_lo = [None] + [b[s] * iv.exp(-iv.sqrt(Cu / b[s])) for s in range(1, m + 1)]
    a_hi = [None] + [b[s] * iv.exp(iv.sqrt(Cu / b[s])) for s in range(1, m + 1)]
    # a-priori bounds for s > m: |g_s| <= 2 s^2 (paper, App. D); tail_j(x) for x <= Xt
    k1mass = a_lo[1] - iv.mpf(1) / 20 - a_hi[2] / 5
    assert k1mass.a > iv.mpf(1) / 25
    Xt = 13 if m >= 60 else 3

    def tail(x):
        assert x <= Xt
        tot = iv.mpf(0)
        for s in range(m + 1, m + 400):
            tot += 8 * iv.mpf(s * s) * iv.mpf(Xt)**s / iv.mpf(factorial(s - 2))
        # ratio of consecutive terms < 1/2 beyond here
        return iv.mpf(tot.b * 2)

    def errs(x, which):
        X = I(x)
        k, k1, k2 = kernel_derivs(X, m)
        arr = {0: k, 1: k1, 2: k2}[which]
        ssum = sum((arr[s] * arr[s] / b[s] for s in range(1, m + 1)), iv.mpf(0))
        return iv.sqrt(Cu * ssum) + tail(min(Q(x), Q(Xt)))

    def errs_cell(lo, hi, which):
        X = iv.mpf([I(lo).a, I(hi).b])
        k, k1, k2 = kernel_derivs(X, m)
        arr = {0: k, 1: k1, 2: k2}[which]
        ssum = sum((iv.mpf(absmax(arr[s]))**2 / b[s] for s in range(1, m + 1)), iv.mpf(0))
        return iv.sqrt(Cu * ssum) + tail(Q(hi))

    out = {'delta_upper': float(delta.b), 'u0': float(u0.b),
           'a1': (float(a_lo[1].a), float(a_hi[1].b)),
           'a2': (float(a_lo[2].a), float(a_hi[2].b))}

    # (a) G_* > 0 on (0, a_region]: (G_f - E_0)/k_1 > 0 on cells
    lo, step, n_a = Q(0), Q(1, 400), 0
    while lo < a_region:
        hi = lo + step
        X = iv.mpf([I(lo).a, I(hi).b])
        poly = iv.mpf(0)
        for s in range(m, 0, -1):
            poly = poly * X + f[s] / factorial(s)
        # E_0/k_1 = sqrt(Cu sum (x^{s-1}/s!)^2/b_s) + tail/k_1
        ssum = iv.mpf(0)
        for s in range(1, m + 1):
            ws = iv.mpf(absmax(X**(s - 1))) / factorial(s)
            ssum += ws * ws / b[s]
        k1lo = I(lo) * iv.exp(-I(hi)) if lo > 0 else None
        tl = tail(min(hi, Q(Xt)))
        tl_over = (tl / k1lo) if k1lo is not None else iv.mpf(0)
        if lo == 0:
            # first cell: bound sum_{s>m} |g_s| x^{s-1}/s! directly (|g_s| <= 2 s^2)
            tl_over = iv.mpf(0)
            for s in range(m + 1, m + 400):
                tl_over += 2 * iv.mpf(s * s) * I(hi)**(s - 1) / iv.mpf(factorial(s))
            tl_over = iv.mpf(tl_over.b * 2)
        val = iv.exp(I(hi)) * E1_point(hi) + poly - iv.sqrt(Cu * ssum) - tl_over
        assert val.a > 0, (label, '(a) cell', float(lo))
        n_a += 1
        lo = hi
    out['cells_a'] = n_a

    # (b) convexity on [a_region, conv_region]
    lo, n_b = Q(a_region), 0
    step = Q(1, 1000)
    while lo < conv_region:
        hi = min(lo + step, Q(conv_region))
        G2 = G2_cell(f, lo, hi, m)
        E2 = errs_cell(lo, hi, 2)
        assert (G2 - E2).a > 0, (label, '(b) cell', float(lo))
        n_b += 1
        lo = hi
    out['cells_b'] = n_b
    # (c) derivative signs at alpha < beta (both inside the convex region)
    assert a_region <= alpha < beta <= conv_region
    _, g1a, _ = G_point(f, alpha, m)
    _, g1b, _ = G_point(f, beta, m)
    assert (g1a + errs(alpha, 1)).b < 0, (label, 'G*\'(alpha) < 0 fails')
    assert (g1b - errs(beta, 1)).a > 0, (label, 'G*\'(beta) > 0 fails')
    # (d) existence: G_f >= eps k_1 on (0, alpha] and [beta, excl_hi]; k_1 <= (j!/x^{j-1}) k_j beyond
    ea, eb, eps = exist
    assert a_region <= ea <= alpha and beta <= eb <= conv_region
    fe = [v for v in f]
    fe[1] = fe[1] - I(eps)
    # (0, 0.6] via the k_1 quotient, beyond via Taylor cells on G_f - eps k_1
    lo = Q(0)
    while lo < Q(3, 5):
        hi = lo + Q(1, 200)
        X = iv.mpf([I(lo).a, I(hi).b])
        poly = iv.mpf(0)
        for s in range(m, 0, -1):
            poly = poly * X + fe[s] / factorial(s)
        assert (iv.exp(I(hi)) * E1_point(hi) + poly).a > 0
        lo = hi

    def pos_cells(a, b, depth=0):
        c = (a + b) / 2
        h = I((b - a) / 2)
        G, G1, _ = G_point(fe, c, m)
        G2 = G2_cell(fe, a, b, m)
        if (G - abs(G1) * h - iv.mpf(absmax(G2)) * h * h / 2).a > 0:
            return 1
        assert depth < 30, (label, '(d) cell', float(a), float(b))
        return pos_cells(a, c, depth + 1) + pos_cells(c, b, depth + 1)
    n_d = pos_cells(Q(3, 5), Q(ea)) + pos_cells(Q(eb), Q(excl_hi))
    ratio = iv.mpf(factorial(j_mass)) / I(excl_hi)**(j_mass - 1)
    outside = I(eps)**-1 * delta + ratio * a_hi[j_mass]
    assert (outside - a_lo[1]).b < 0, (label, 'existence of the atom')
    out['cells_d'] = n_d
    out['k1_mass_outside_upper'] = float(outside.b)
    # (e) elementary zero-mass bounds (weaker than the Hermite bounds below)
    w0_lo = 1 - a_hi[1] / I(alpha)
    w0_hi = 1 - a_lo[1] * a_lo[1] / (2 * a_hi[2])
    out['w0_simple'] = (float(w0_lo.a), float(w0_hi.b))
    out['x1'] = (float(alpha), float(beta))

    if second is not None:
        # Zero mass via polynomial (Hermite) certificates, L = int_{x>0} e^{-x} dsigma = 1 - w_0.
        #   p_lo(x) = 1 - (x-xc)^2 (x-x2c)^2/(xc x2c)^2 <= 1 everywhere, p_lo(0) = 0
        #       => L >= int p_lo e^{-x} dsigma = sum_s mu_s a_s     (no localisation needed)
        #   p_up(x) = 1 + (x-xc)^2 (x-x2c)^2 (x-zeta)/(zeta (xc x2c)^2), p_up(0) = 0,
        #       p_up >= 1 on [zeta, inf), p_up >= 1-eps on [alpha, beta]
        #       => L <= sum_s mu_s a_s + eps * int_{(alpha,beta)} e^{-x} dsigma, once
        #          supp sigma_* cap (0, zeta) is shown to lie in (alpha, beta).
        zeta, xc, x2c = second

        def pos_minus_err(a, b, depth=0):
            c = (a + b) / 2
            h = I((b - a) / 2)
            G, G1, _ = G_point(f, c, m)
            G2 = G2_cell(f, a, b, m)
            low = G - abs(G1) * h - iv.mpf(absmax(G2)) * h * h / 2 - errs_cell(a, b, 0)
            if low.a > 0:
                return 1
            assert depth < 30, (label, 'exclusion before zeta', float(a), float(b))
            return pos_minus_err(a, c, depth + 1) + pos_minus_err(c, b, depth + 1)
        n_e = pos_minus_err(Q(conv_region), Q(zeta))

        def polymul(u, v):
            w = [Q(0)] * (len(u) + len(v) - 1)
            for i1, c1 in enumerate(u):
                for i2, c2 in enumerate(v):
                    w[i1 + i2] += c1 * c2
            return w
        xc, x2c, zeta = Q(xc), Q(x2c), Q(zeta)
        quart = polymul(polymul([-xc, 1], [-xc, 1]), polymul([-x2c, 1], [-x2c, 1]))
        den = (xc * x2c)**2
        p_lo = [Q(1) if i == 0 else Q(0) for i in range(5)]
        p_lo = [p_lo[i] - quart[i] / den for i in range(5)]
        quint = polymul(quart, [-zeta, 1])
        p_up = [(Q(1) if i == 0 else Q(0)) + quint[i] / (zeta * den) for i in range(6)]
        assert p_lo[0] == 0 and p_up[0] == 0

        def functional(p, sign):
            mu = [p[t] * factorial(t) for t in range(len(p))]
            val = sum((I(mu[t]) * b[t] for t in range(1, len(p))), iv.mpf(0))
            err = iv.exp(u0) * iv.sqrt(Cu * sum((I(mu[t])**2 * b[t] for t in range(1, len(p))), iv.mpf(0)))
            return (val - err) if sign < 0 else (val + err)
        L_lo = functional(p_lo, -1)
        # eps = max over [alpha, beta] of 1 - p_up  (p_up - 1 = quart * (x - zeta)/(zeta den) <= 0 there)
        X1 = iv.mpf([I(alpha).a, I(beta).b])
        qv = ((X1 - I(xc))**2) * ((X1 - I(x2c))**2) * (I(zeta) - X1) / (I(zeta) * I(den))
        eps = iv.mpf(qv.b)
        L_hi = functional(p_up, +1) + eps * a_hi[1] / I(alpha)
        out['w0_hermite'] = (float((1 - L_hi).a), float((1 - L_lo).b))
        out['w0_interval'] = iv.mpf([(1 - L_hi).a, (1 - L_lo).b])
        out['hermite_eps'] = float(eps.b)
        out['cells_exclusion_to_zeta'] = n_e
    return out


# ---------------------------------------------------------------- main
def to_q_hi(v):
    """Upper endpoint of an iv number as an exact Fraction."""
    return Q(*libmp.to_rational(v.b._mpi_[0]))


def check_printed(name, v, lo, hi):
    """Assert lo <= v.a and v.b <= hi exactly (printed decimals are outward roundings)."""
    los, his = lo, hi
    lo, hi = Q(lo), Q(hi)
    assert lo <= to_q(v), (name, 'printed lower bound too high', float(v.a), lo)
    assert to_q_hi(v) <= hi, (name, 'printed upper bound too low', float(v.b), hi)
    print('  %-28s certified [%s, %s]  printed [%s, %s]  OK'
          % (name, '%.15f' % float(to_q(v)), '%.15f' % float(to_q_hi(v)), los, his))


def run():
    S = 8000
    d, q = d_and_q(S)
    check_tail_constant_K(S)
    sigma = sum_d_minus_q(d, q, S)
    scale = iv.sqrt(PI / (2 * E))
    W = json.load(open(os.path.join(HERE, 'witness_m68_K14.json')))
    eta = Q(W['dual_shift'])
    fq = [Q(0)] + [Q(v) + eta for v in W['dual_f'][1:]]
    st, tp = check_dual_feasible(fq, W['dual_touch_points'], 120, 'dual')
    D = dual_objective(fq, d)
    U = primal_value(W['primal_w0'], W['primal_x'], W['primal_w'], W['primal_T'], d, q, S)
    B = iv.mpf([D.a, U.b])
    kap = 2 * (sigma - B) / scale
    print('dual feasibility cells', st, 'touching points', [round(t, 4) for t in tp])
    alpha, beta = Q('2.4285'), Q('2.4575')
    c3 = claim3(fq, U, D, d, Q('1.9'), Q('2.9'), alpha, beta, Q(5), 5, 'sharp',
                exist=(Q('2.3'), Q('2.6'), Q(1, 100000)),
                second=(Q('5.6'), Q('2.44245'), Q('7.2524')))
    print('first-atom / zero-mass certificate:',
          {k: v for k, v in c3.items() if k != 'w0_interval'})
    w0 = c3['w0_interval']
    print('Printed constants (paper) versus certified intervals:')
    check_printed('B', B, '0.057634956761', '0.057635058971')
    check_printed('sum_s (d_s - q_s)', sigma, '0.5476103848', '0.5476103864')
    check_printed('kappa [nats]', kap, '1.289114545', '1.289114818')
    check_printed('kappa [bits] = kappa/ln 2', kap / iv.log(iv.mpf(2)), '1.85979916', '1.85979956')
    check_printed('w_0 = sigma_*({0})', w0, '0.947470', '0.948078')
    check_printed('w_0 sqrt(2e/pi)', w0 * iv.sqrt(2 * E / PI), '1.24638', '1.24719')
    assert delta_ok(U, D)
    # x_1 in (alpha, beta) is certified inside claim3 with exact rational alpha, beta
    print('  x_1 in (%s, %s)  OK (exact rational endpoints)' % (float(alpha), float(beta)))


def delta_ok(U, D):
    delta = U.b - D.a
    print('  duality gap delta = B_up - B_low <= %.6e' % float(Q(*libmp.to_rational(iv.mpf(delta).b._mpi_[0]))))
    return delta < iv.mpf('1.0221e-7').a


if __name__ == '__main__':
    run()
    print('ALL CHECKS PASSED')
