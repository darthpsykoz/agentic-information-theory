#!/usr/bin/env python3
"""
PRIMARY CERTIFIER (rigorous ball arithmetic) for the certified theorem of the paper
"Improved Upper Bound on the Capacity of Random Multiple Access with Ternary Feedback":
the Count-2 scan-genie certificate c = 551/1000 (tabulated in the paper) satisfies conditions
(P), (F), (G1), (G2) on their full unbounded domains, hence C_RA <= 551/1000 by the reduction theorem.
Optionally also certifies the simpler degree-5 exponential-sum certificate c = 553/1000 mentioned in the paper.

Written independently of certify_float.py (different arithmetic, coordinates and enclosures).

Arithmetic: python-flint `arb` (Arb midpoint-radius ball arithmetic, rigorous for
+,-,*,/, exp, expm1, log at the working precision).  Every box quantity is obtained
from exact (dyadic) box endpoints, through monotone special functions evaluated at the
endpoints, or by ball arithmetic.  No floating-point transcendental is trusted.

Requires:  pip install python-flint   (tested with python-flint 0.9.0, Python 3.14)
Usage:     python certify_ball.py [main0551|deg5_0553|neg_psi2|neg_c05505]

Conditions checked (derivation: see the paper):
  S(A,B,C) := sup_{z>=0} A - B z - C e^{-beta z} <= A_hi - C_lo * m(B_lo/(beta C_lo)),
  m(y) = y(1 - ln y) (y<1), 1 (y>=1); m increasing, and m(y) >= y(1-ln y) for all y>0.
  (P)  psi1, psi2 > 0 on [0,inf), sup psi1 < c, psi1(0) = 1-c.
  (F)  x>0:     S(T0, BF, c) <= 0,  T0 = x e^{-x} + p2(x) psi2(x), BF = p1(x)(c - psi1(x)).
  (G1) 0<a<=u:  S(A1, B1, C1) <= 0, B1 > 0, with b=u-a, q=a/(e^a-1), D1=(psi1(b)-psi1(u))/a,
                K = q p1(b) D1, A1 = K + psi2(a) + q(1-psi2(a)) - psi1(u),
                B1 = c - K - psi1(a) + psi1(u), C1 = c(1 + q beta phi(beta t)), t = a/p1(b).
  (G2) 0<d<=w:  S(A2, B2, C2) <= 0, B2 > 0, with r=w-d, q = 1/(1 + d H(d)/p1(r)),
                E=(psi2(r)-psi2(w))/d, q0t = q E (1-Q(r)),
                A2 = q0t + psi2(d) + q(1 + psi1(r) - psi2(d)) - psi2(w),
                B2 = c - q0t - psi2(d) - q(1 - c + psi1(r) - psi2(d)) + psi2(w),
                C2 = c(1 + q beta phi(beta t)), t = d/(1-Q(r)).
  where p1(x)=1-e^{-x}, p2(x)=1-(1+x)e^{-x}, phi(x)=(1-e^{-x})/x, Q(x)=x/(e^x-1),
  g(x)=p2(x)/x^2, H(x)=g(x)e^x=(e^x-1-x)/x^2.
"""
import sys, time
from fractions import Fraction as Fr
from flint import arb, ctx

ctx.prec = 160
T_START = time.time()
TIME_LIMIT = float(__import__('os').environ.get('REF_TIME_LIMIT', '580'))  # seconds; abort (=> FAIL) beyond this

# ----------------------------------------------------------------- certificates
CERTS = {
    'main0551': dict(
        c=Fr(551, 1000), beta=Fr(465, 1000), rho=Fr(35, 100), basis='bern',
        P1=[208046, 1327287, -4721640, 13254743, -20487310, 23535318, -19859705,
            13865768, -7026116, 3146124, -428456, 546119, 449000],
        P2=[550429, 507553, 572088, 903789, -824382, 2463843, -1999893, 2774238,
            -1202521, 1480203, 243576, 721813, 655813], scale=10**6),
    # degree-5 certificate: psi(u) = sum_d coef_d e^{-d u/2}  (monomial basis in s = e^{-u/2})
    'deg5_0553': dict(
        c=Fr(553, 1000), beta=Fr(47, 100), rho=Fr(1, 2), basis='mono',
        P1=[2077, -359, 6111, -21149, 35945, -18155],
        P2=[4118, 493, 1798, -430, 4466, -3926], scale=10**4),
}
# negative controls (must FAIL): psi2(inf) pushed above c; c lowered with psi1(0)=1-c kept
_b = dict(CERTS['main0551']); _b['P2'] = [CERTS['main0551']['P2'][0] + 1000] + CERTS['main0551']['P2'][1:]
CERTS['neg_psi2'] = _b
_n = dict(CERTS['main0551']); _n['c'] = Fr(5505, 10000); _n['P1'] = CERTS['main0551']['P1'][:-1] + [449500]
CERTS['neg_c05505'] = _n
NAME = sys.argv[1] if len(sys.argv) > 1 else 'main0551'
CF = CERTS[NAME]


def mono_to_bern(m):
    """monomial coefficients (Fractions) -> Bernstein coefficients on [0,1], same degree."""
    from math import comb
    n = len(m) - 1
    return [sum(Fr(comb(k, j), comb(n, j)) * m[j] for j in range(k + 1)) for k in range(n + 1)]


def to_bern(lst):
    v = [Fr(x, CF['scale']) for x in lst]
    return v if CF['basis'] == 'bern' else mono_to_bern(v)


def deriv(bc):
    n = len(bc) - 1
    return [n * (bc[k + 1] - bc[k]) for k in range(n)]


B1q, B2q = to_bern(CF['P1']), to_bern(CF['P2'])
B1dq, B2dq = deriv(B1q), deriv(B2q)
B1ddq, B2ddq = deriv(B1dq), deriv(B2dq)


def A(q):  # exact Fraction -> arb (ball if not dyadic)
    return arb(q.numerator) / q.denominator


c, beta, rho = A(CF['c']), A(CF['beta']), A(CF['rho'])
ONE, ZERO = arb(1), arb(0)
P1, P2 = [A(x) for x in B1q], [A(x) for x in B2q]
P1d, P2d = [A(x) for x in B1dq], [A(x) for x in B2dq]
P1dd, P2dd = [A(x) for x in B1ddq], [A(x) for x in B2ddq]

# ----------------------------------------------------------------- interval helpers
def lo(x): return x.lower()
def hi(x): return x.upper()


def iv(l, h):
    """ball containing the real interval [l, h] (l, h arb; uses their outer endpoints)."""
    l = l.lower(); h = h.upper()
    assert not (h < l), "empty interval"
    m = (l + h) / 2
    r = (h - l) / 2
    return arb(m.mid(), (r.upper() + m.rad()).upper())


def amin(*xs):
    m = xs[0].lower()
    for x in xs[1:]:
        if x.lower() < m: m = x.lower()
    return m


def amax(*xs):
    m = xs[0].upper()
    for x in xs[1:]:
        if x.upper() > m: m = x.upper()
    return m


# monotone special functions at exact points (arb inputs, x >= 0); return balls
def f_exp_neg(x): return (-x).exp()
def f_p1(x): return -((-x).expm1())
def f_phi(x): return ONE if x == 0 else -((-x).expm1()) / x
def f_Q(x): return ONE if x == 0 else x / x.expm1()
SMALL = arb(2) ** -12


def f_g(x):
    """g(x) = p2(x)/x^2 = sum_k (-1)^k (k+1) x^k/(k+2)!; alternating, decreasing terms for 0<=x<=1:
    g in [1/2 - x/3, 1/2 - x/3 + x^2/8]."""
    if x < SMALL:
        return iv(ONE / 2 - x / 3, ONE / 2 - x / 3 + x * x / 8)
    return (ONE - (ONE + x) * (-x).exp()) / (x * x)


def f_H(x):
    """H(x) = (e^x-1-x)/x^2 = sum_k x^k/(k+2)!; for 0<=x<=1: H in [1/2 + x/6, 1/2 + x/6 + x^2/12]."""
    if x < SMALL:
        return iv(ONE / 2 + x / 6, ONE / 2 + x / 6 + x * x / 12)
    return (x.expm1() - x) / (x * x)


def inc(f, l, h): return iv(f(l).lower(), f(h).upper())   # increasing f on [l,h]
def dec(f, l, h): return iv(f(h).lower(), f(l).upper())   # decreasing f on [l,h]


def s_range(l, h):
    """s = e^{-rho u} for u in [l, h] (h may be None = +inf); exact endpoints in [0,1]."""
    s_lo = ZERO if h is None else (-(rho * h)).exp().lower()
    s_hi = (-(rho * l)).exp().upper()
    if s_lo < 0: s_lo = ZERO
    if s_hi > 1: s_hi = ONE
    return s_lo, s_hi


def bern_range(bc, s0, s1):
    """enclosure of the Bernstein polynomial bc over s in [s0, s1] subset [0,1] via
    de Casteljau subdivision (convex-hull property of the subdivided coefficients)."""
    n = len(bc) - 1
    cur = list(bc)
    if not (s1 == 1):
        left = [cur[0]]
        for _ in range(n):
            cur = [cur[k] + s1 * (cur[k + 1] - cur[k]) for k in range(len(cur) - 1)]
            left.append(cur[0])
        cur = left
    if not (s0 == 0):
        t = s0 / s1
        right = [cur[-1]]
        for _ in range(n):
            cur = [cur[k] + t * (cur[k + 1] - cur[k]) for k in range(len(cur) - 1)]
            right.append(cur[-1])
        cur = right[::-1]
    return iv(amin(*cur), amax(*cur))


def bern_point(bc, s):
    cur = list(bc)
    for _ in range(len(bc) - 1):
        cur = [cur[k] + s * (cur[k + 1] - cur[k]) for k in range(len(cur) - 1)]
    return cur[0]


def dd_range(bc, bcd, bcdd, x0, x1, y0, y1):
    """enclosure of the divided difference (P(y)-P(x))/(y-x) for x in [x0,x1], y in [y0,y1]
    (x != y): mean-value range P'(hull) intersected with the centred form
    DD(xm,ym) +- (sup_hull |P''|/2) (rx + ry)."""
    h0 = x0 if x0 < y0 else y0
    h1 = x1 if x1 > y1 else y1
    mv = bern_range(bcd, h0, h1)
    xm = (x0 + x1) / 2; ym = (y0 + y1) / 2
    if not xm.overlaps(ym):
        dc = (bern_point(bc, ym) - bern_point(bc, xm)) / (ym - xm)
    else:
        dc = bern_range(bcd, xm.lower() if xm.lower() < ym.lower() else ym.lower(),
                        xm.upper() if xm.upper() > ym.upper() else ym.upper())
    pp = bern_range(bcdd, h0, h1)
    M2 = abs(pp).upper()
    err = M2 / 2 * ((x1 - x0) / 2 + (y1 - y0) / 2 + xm.rad() + ym.rad())
    cent = iv(dc.lower() - err.upper(), dc.upper() + err.upper())
    lo_ = mv.lower() if mv.lower() > cent.lower() else cent.lower()
    hi_ = mv.upper() if mv.upper() < cent.upper() else cent.upper()
    if hi_ < lo_:  # should not happen (both are enclosures); fall back
        return mv
    return iv(lo_, hi_)


def m_lower(y):
    yl = y.lower()
    if yl <= 0: return None
    if yl >= 1: return ONE
    return (yl * (ONE - yl.log())).lower()


def S_upper(Ah, Bl, Cl):
    """upper bound on sup_z (A - B z - C e^{-beta z}) over the box, given A<=Ah, B>=Bl>0, C>=Cl>0."""
    if not (Bl > 0) or not (Cl > 0): return None
    m = m_lower(Bl / (beta * Cl))
    if m is None: return None
    return (Ah - Cl * m).upper()


# ----------------------------------------------------------------- (P) positivity
def check_P():
    N = 4000
    mn1 = mn2 = None; mx1 = None
    for i in range(N):
        s0, s1 = arb(i) / N, arb(i + 1) / N
        r1 = bern_range(P1, s0, s1); r2 = bern_range(P2, s0, s1)
        mn1 = r1.lower() if mn1 is None or r1.lower() < mn1 else mn1
        mx1 = r1.upper() if mx1 is None or r1.upper() > mx1 else mx1
        mn2 = r2.lower() if mn2 is None or r2.lower() < mn2 else mn2
    assert mn1 > 0 and mn2 > 0, "positivity fails"
    assert mx1 < c, "sup psi1 < c fails"
    assert B1q[-1] == 1 - CF['c'], "psi1(0) != 1-c"
    # print the certified bounds rounded OUTWARD to 6 decimals (exact rational floor/ceil)
    from math import floor, ceil
    def _q(x): return Fr(int(x.mid().man_exp()[0]), 1) * Fr(2) ** int(x.mid().man_exp()[1])
    def fl6(x): return floor(_q(x) * 10**6) / 10**6
    def ce6(x): return ceil(_q(x) * 10**6) / 10**6
    print(f"[PASS] (P) psi1 in [{fl6(mn1):.6f}, {ce6(mx1):.6f}], psi2 >= {fl6(mn2):.6f} (outward-rounded), "
          f"psi1(0)=1-c exactly, sup psi1 < c; psi1<=1-c everywhere: {bool(mx1 <= 1 - c)}")
    return mx1


# ----------------------------------------------------------------- (F) fresh slice
def F_box(x0, x1):
    """x0, x1 exact arbs, 0 < x0 < x1 (x1 None = inf)."""
    s0, s1 = s_range(x0, x1)
    ps1 = bern_range(P1, s0, s1); ps2 = bern_range(P2, s0, s1)
    if x1 is None:
        assert x0 >= 1
        xe_hi = (x0 * (-x0).exp()).upper()
        T0h = (xe_hi + ps2.upper()).upper()
    else:
        # x e^{-x} unimodal (max at 1)
        if x1 <= 1: xe_hi = (x1 * (-x1).exp()).upper()
        elif x0 >= 1: xe_hi = (x0 * (-x0).exp()).upper()
        else: xe_hi = (ONE / arb(1).exp()).upper()
        p2h = (ONE - (ONE + x1) * (-x1).exp()).upper()
        T0h = (xe_hi + p2h * ps2.upper()).upper()
    Bl = (f_p1(x0).lower() * (c - ps1.upper())).lower()
    return S_upper(T0h, Bl, c.lower())


def F_corner(x0):
    """x in (0, x0]: S/x <= (T0/x)_hi - ((B/x)_lo/beta)(1 + ln(beta c / B_hi)), needs B_hi < e beta c."""
    s0, s1 = s_range(ZERO, x0)
    ps1 = bern_range(P1, s0, s1); ps2 = bern_range(P2, s0, s1)
    T0x_hi = (ONE + x0 / 2 * ps2.upper()).upper()          # e^{-x} <= 1, g <= 1/2
    Bx_lo = (f_phi(x0).lower() * (c - ps1.upper())).lower()
    B_hi = (x0 * (c - ps1.lower())).upper()                 # p1(x) <= x
    assert B_hi < beta * c
    return (T0x_hi - Bx_lo / beta * (ONE + (beta * c / B_hi).log())).upper()


def bisect1(fun, a0, a1, tag, nmax=200000):
    stack = [(a0, a1)]; n = 0; worst = -1e9
    while stack:
        l, h = stack.pop(); n += 1
        assert n < nmax and time.time() - T_START < TIME_LIMIT, f"{tag}: budget exceeded -> FAIL"
        v = fun(arb(l), arb(h))
        if v is not None and v < 0:
            worst = max(worst, float(v)); continue
        m = (l + h) / 2
        assert l < m < h, f"{tag}: cannot split [{l},{h}] -> FAIL"
        stack += [(l, m), (m, h)]
    return n, worst


# ----------------------------------------------------------------- (G1)
def g1_core(u0, u1, a0, a1, b0, b1, t_hi, q_box, ps1u, ps1a, ps2a, p1b, D1):
    K = q_box * p1b * D1
    Ah = (K + ps2a + q_box * (ONE - ps2a) - ps1u).upper()
    Bl = (c - K - ps1a + ps1u).lower()
    ql = q_box.lower()
    if t_hi is None: Cl = c.lower()
    else: Cl = (c * (ONE + ql * beta * f_phi(beta * t_hi))).lower()
    return S_upper(Ah, Bl, Cl)


def G1_uf(u0, u1, f0, f1):
    """(u,f) box, a = u f, b = u (1-f); u0 >= 0, 0 <= f0 < f1 <= 1."""
    a0, a1 = u0 * f0, u1 * f1
    b0, b1 = u0 * (ONE - f1), u1 * (ONE - f0)
    su = s_range(u0, u1); sa = s_range(a0, a1); sb = s_range(b0, b1)
    ps1u = bern_range(P1, *su); ps1a = bern_range(P1, *sa); ps2a = bern_range(P2, *sa)
    q_box = dec(f_Q, a0, a1)
    p1b = inc(f_p1, b0, b1)
    D1 = rho * iv(sb[0], sb[1]) * dec(f_phi, rho * a0, rho * a1) * \
        dd_range(P1, P1d, P1dd, su[0], su[1], sb[0], sb[1])
    if f1 == 1: t_hi = None
    else: t_hi = (f1 / ((ONE - f1) * f_phi(b1))).upper()   # t = f/((1-f) phi(b))
    return g1_core(u0, u1, a0, a1, b0, b1, t_hi, q_box, ps1u, ps1a, ps2a, p1b, D1)


def G1_ab(a0, a1, b0, b1):
    """(a,b) box with b1 None meaning b in [b0, inf)."""
    u0 = a0 + b0; u1 = None if b1 is None else a1 + b1
    su = s_range(u0, u1); sa = s_range(a0, a1); sb = s_range(b0, b1)
    ps1u = bern_range(P1, *su); ps1a = bern_range(P1, *sa); ps2a = bern_range(P2, *sa)
    q_box = dec(f_Q, a0, a1)
    p1b = iv(f_p1(b0).lower(), ONE) if b1 is None else inc(f_p1, b0, b1)
    D1 = rho * iv(sb[0], sb[1]) * dec(f_phi, rho * a0, rho * a1) * \
        dd_range(P1, P1d, P1dd, su[0], su[1], sb[0], sb[1])
    if b0 == 0: t_hi = None
    else: t_hi = (a1 / f_p1(b0)).upper()
    return g1_core(u0, u1, a0, a1, b0, b1, t_hi, q_box, ps1u, ps1a, ps2a, p1b, D1)


def G1_tail_a(A0):
    """a >= A0, any b >= 0: |K| <= Q(A0) * (max psi1 - min psi1)/A0; C >= c."""
    sa = s_range(A0, None)
    ps1a = bern_range(P1, *sa); ps2a = bern_range(P2, *sa); ps1u = ps1a  # u >= a >= A0
    glob = bern_range(P1, ZERO, ONE)
    Kmax = (f_Q(A0) * (glob.upper() - glob.lower()) / A0).upper()
    K = iv(-Kmax, Kmax)
    q_box = iv(ZERO, f_Q(A0).upper())
    Ah = (K + ps2a + q_box * (ONE - ps2a) - ps1u).upper()
    Bl = (c - K - ps1a + ps1u).lower()
    return S_upper(Ah, Bl, c.lower())


def G1_corner(u0, u1, f0, f1):
    """u in [u0,u1] (small), f in [f0,f1] near 1.  If B_lo >= beta*c*(1+beta) (>= beta C_hi), the
    sup is at z=0, so S <= A - C <= A - c = u*M with
    M = q(1-f)phi(b)D1 + q rho phi(rho u) DD1(s_u,1) + f g(a)/phi(a) (psi2(a)-psi1(u)-c).
    Returns sup M (must be < 0) or None."""
    a0, a1 = u0 * f0, u1 * f1
    b0, b1 = u0 * (ONE - f1), u1 * (ONE - f0)
    su = s_range(u0, u1); sa = s_range(a0, a1); sb = s_range(b0, b1)
    ps1u = bern_range(P1, *su); ps1a = bern_range(P1, *sa); ps2a = bern_range(P2, *sa)
    q_box = dec(f_Q, a0, a1)
    p1b = inc(f_p1, b0, b1)
    D1 = rho * iv(sb[0], sb[1]) * dec(f_phi, rho * a0, rho * a1) * \
        dd_range(P1, P1d, P1dd, su[0], su[1], sb[0], sb[1])
    K = q_box * p1b * D1
    Bl = (c - K - ps1a + ps1u).lower()
    if not (Bl >= beta * c * (ONE + beta)): return None
    DDu1 = dd_range(P1, P1d, P1dd, su[0], su[1], ONE, ONE)     # (P1(1)-P1(s_u))/(1-s_u)
    M = q_box * iv(ONE - f1, ONE - f0) * dec(f_phi, b0, b1) * D1 \
        + q_box * rho * dec(f_phi, rho * u0, rho * u1) * DDu1 \
        + iv(f0, f1) * dec(f_g, a0, a1) / dec(f_phi, a0, a1) * (ps2a - ps1u - c)
    return M.upper()


# ----------------------------------------------------------------- (G2)
def g2_core(q_box, E, omQ, ps1r, ps2d, ps2w, t_hi):
    q0t = q_box * E * omQ
    Ah = (q0t + ps2d + q_box * (ONE + ps1r - ps2d) - ps2w).upper()
    Bl = (c - q0t - ps2d - q_box * (ONE - c + ps1r - ps2d) + ps2w).lower()
    ql = q_box.lower()
    if t_hi is None: Cl = c.lower()
    else: Cl = (c * (ONE + ql * beta * f_phi(beta * t_hi))).lower()
    return S_upper(Ah, Bl, Cl)


def G2_wf(w0, w1, f0, f1):
    d0, d1 = w0 * f0, w1 * f1
    r0, r1 = w0 * (ONE - f1), w1 * (ONE - f0)
    sw = s_range(w0, w1); sd = s_range(d0, d1); sr = s_range(r0, r1)
    ps2w = bern_range(P2, *sw); ps2d = bern_range(P2, *sd); ps1r = bern_range(P1, *sr)
    # R = f H(d) / ((1-f) phi(r)), increasing in f, d, r
    R_lo = (f0 * f_H(d0) / ((ONE - f0) * f_phi(r0))).lower()
    if f1 == 1: q_lo = ZERO
    else: q_lo = (ONE / (ONE + (f1 * f_H(d1) / ((ONE - f1) * f_phi(r1))).upper())).lower()
    q_box = iv(q_lo, (ONE / (ONE + R_lo)).upper())
    E = rho * iv(sr[0], sr[1]) * dec(f_phi, rho * d0, rho * d1) * \
        dd_range(P2, P2d, P2dd, sw[0], sw[1], sr[0], sr[1])
    omQ = iv((ONE - f_Q(r0)).lower(), (ONE - f_Q(r1)).upper())   # 1-Q(r) = p2(r)/p1(r), increasing
    if f1 == 1: t_hi = None
    else: t_hi = (f1 * f_phi(r0) / ((ONE - f1) * f_g(r1))).upper()  # t = f phi(r)/((1-f) g(r))
    return g2_core(q_box, E, omQ, ps1r, ps2d, ps2w, t_hi)


def G2_dr(d0, d1, r0, r1):
    w0 = d0 + r0; w1 = None if r1 is None else d1 + r1
    sw = s_range(w0, w1); sd = s_range(d0, d1); sr = s_range(r0, r1)
    ps2w = bern_range(P2, *sw); ps2d = bern_range(P2, *sd); ps1r = bern_range(P1, *sr)
    # R = d H(d)/p1(r): increasing in d, decreasing in r
    p1r_hi = ONE if r1 is None else f_p1(r1).upper()
    R_lo = (d0 * f_H(d0) / p1r_hi).lower()
    if r0 == 0: q_lo = ZERO
    else: q_lo = (ONE / (ONE + (d1 * f_H(d1) / f_p1(r0)).upper())).lower()
    q_box = iv(q_lo, (ONE / (ONE + R_lo)).upper())
    E = rho * iv(sr[0], sr[1]) * dec(f_phi, rho * d0, rho * d1) * \
        dd_range(P2, P2d, P2dd, sw[0], sw[1], sr[0], sr[1])
    omQ = iv((ONE - f_Q(r0)).lower(), ONE if r1 is None else (ONE - f_Q(r1)).upper())
    if r0 == 0: t_hi = None
    else: t_hi = (d1 / (ONE - f_Q(r0))).upper()
    return g2_core(q_box, E, omQ, ps1r, ps2d, ps2w, t_hi)


def G2_tail_d(A0):
    sd = s_range(A0, None)
    ps2d = bern_range(P2, *sd); ps2w = ps2d              # w >= d >= A0
    ps1r = bern_range(P1, ZERO, ONE)                     # r arbitrary
    glob = bern_range(P2, ZERO, ONE)
    Emax = ((glob.upper() - glob.lower()) / A0).upper()
    E = iv(-Emax, Emax)
    q_box = iv(ZERO, (ONE / (ONE + A0 * f_H(A0))).upper())
    omQ = iv(ZERO, ONE)
    return g2_core(q_box, E, omQ, ps1r, ps2d, ps2w, None)


def bisect2(fun, boxes, tag, split, skip=None, nmax=3_000_000):
    stack = list(boxes); n = 0; worst = -1e9; nleaf = 0
    while stack:
        bx = stack.pop(); n += 1
        if n % 200000 == 0:
            print(f"   .. {tag}: {n} boxes visited, {len(stack)} pending, {time.time()-T_START:.0f}s", flush=True)
        assert n < nmax and time.time() - T_START < TIME_LIMIT, f"{tag}: budget exceeded -> FAIL"
        if skip is not None and skip(bx): continue
        v = fun(*[arb(z) if z is not None else None for z in bx])
        if v is not None and v < 0:
            worst = max(worst, float(v)); nleaf += 1; continue
        kids = split(bx)
        assert kids, f"{tag}: cannot split {bx} -> FAIL"
        stack += kids
    return nleaf, n, worst


def split_uf(bx):
    u0, u1, f0, f1 = bx
    if (u1 - u0) >= (f1 - f0) * max(u1, 1.0):   # f matters at O(1) scale even as u -> 0
        m = (u0 + u1) / 2
        if not (u0 < m < u1): return None
        return [(u0, m, f0, f1), (m, u1, f0, f1)]
    m = (f0 + f1) / 2
    if not (f0 < m < f1): return None
    return [(u0, u1, f0, m), (u0, u1, m, f1)]


def split_ab(bx):
    a0, a1, b0, b1 = bx
    if (a1 - a0) >= (b1 - b0) * 0.35 * min(1.0, 2.0 ** (-b0 / 4)):  # b matters less when large
        m = (a0 + a1) / 2
        if not (a0 < m < a1): return None
        return [(m, a1, b0, b1), (a0, m, b0, b1)]
    m = (b0 + b1) / 2
    if not (b0 < m < b1): return None
    return [(a0, a1, b0, m), (a0, a1, m, b1)]


def split_a_only(bx):
    a0, a1, b0, b1 = bx
    m = (a0 + a1) / 2
    if not (a0 < m < a1): return None
    return [(a0, m, b0, b1), (m, a1, b0, b1)]


def grid(lo_, hi_, n):
    return [(lo_ + (hi_ - lo_) * i / n, lo_ + (hi_ - lo_) * (i + 1) / n) for i in range(n)]


def main():
    U1, A0, B0, X0, x0c = 2.0, 20.0, 60.0, 80.0, 2.0 ** -10
    u0c, f0c = 2.0 ** -6, 0.875
    print(f"=== ball-arithmetic certification ({NAME}): c={CF['c']}, beta={CF['beta']}, rho={CF['rho']}; "
          f"arb prec={ctx.prec} ===", flush=True)
    check_P()
    # (F)
    vc = F_corner(arb(x0c)); assert vc < 0, "F corner fails"
    nF, wF = bisect1(F_box, x0c, X0, "F")
    vt = F_box(arb(X0), None); assert vt is not None and vt < 0, "F tail fails"
    print(f"[PASS] (F) (0,{x0c}]: S/x <= {float(vc):.4f}; [{x0c},{X0}]: {nF} boxes, max S <= {wF:.3e}; "
          f"[{X0},inf): S <= {float(vt):.3e}  ({time.time()-T_START:.0f}s)", flush=True)
    # (G1) corner, by bisection of the corner box for M < 0
    nC, _, wC = bisect2(G1_corner, [(0.0, u0c, f0c, 1.0)], "G1corner", split_uf, nmax=20000)
    # (G1) (u,f) region u <= U1 minus corner
    boxes = [(u0, u1, f0, f1) for (u0, u1) in grid(0.0, U1, 16) for (f0, f1) in grid(0.0, 1.0, 16)]
    corner_skip = lambda bx: bx[0] >= 0 and bx[1] <= u0c and bx[2] >= f0c
    # split boxes straddling the corner so the skip test is exact
    boxes2 = []
    for bx in boxes:
        boxes2.append(bx)
    def split_uf_c(bx):
        return split_uf(bx)
    nU, vU, wU = bisect2(G1_uf, boxes2, "G1uf", split_uf_c, skip=corner_skip)
    # (G1) (a,b) region with a+b >= U1, a <= A0, b <= B0
    boxesab = [(a0, a1, b0, b1) for (a0, a1) in grid(0.0, A0, 40) for (b0, b1) in grid(0.0, B0, 30)]
    skip_ab = lambda bx: bx[1] + bx[3] < U1     # box entirely inside u < U1 (covered above)
    nAB, vAB, wAB = bisect2(G1_ab, boxesab, "G1ab", split_ab, skip=skip_ab)
    # tails
    nT1, vT1, wT1 = bisect2(lambda a0, a1, b0, b1: G1_ab(a0, a1, b0, None),
                            [(a0, a1, B0, None) for (a0, a1) in grid(0.0, A0, 400)], "G1tailb",
                            lambda bx: [(bx[0], (bx[0]+bx[1])/2, bx[2], None), ((bx[0]+bx[1])/2, bx[1], bx[2], None)])
    vT2 = G1_tail_a(arb(A0)); assert vT2 is not None and vT2 < 0, "G1 tail a fails"
    print(f"[PASS] (G1) corner u<={u0c}, f>={f0c}: {nC} boxes, max M <= {wC:.4f} (S <= u M); "
          f"(u,f) u<={U1}: {nU} boxes, max S <= {wU:.3e}; (a,b) a<={A0}, b<={B0}: {nAB} boxes, max S <= {wAB:.3e}; "
          f"b>={B0}: {nT1} boxes, max S <= {wT1:.3e}; a>={A0}: S <= {float(vT2):.3e}  ({time.time()-T_START:.0f}s)", flush=True)
    # (G2)
    boxes = [(w0, w1, f0, f1) for (w0, w1) in grid(0.0, U1, 16) for (f0, f1) in grid(0.0, 1.0, 16)]
    nW, vW, wW = bisect2(G2_wf, boxes, "G2wf", split_uf)
    boxesdr = [(a0, a1, b0, b1) for (a0, a1) in grid(0.0, A0, 40) for (b0, b1) in grid(0.0, B0, 30)]
    nDR, vDR, wDR = bisect2(G2_dr, boxesdr, "G2dr", split_ab, skip=skip_ab)
    nT3, vT3, wT3 = bisect2(lambda a0, a1, b0, b1: G2_dr(a0, a1, b0, None),
                            [(a0, a1, B0, None) for (a0, a1) in grid(0.0, A0, 400)], "G2tailr",
                            lambda bx: [(bx[0], (bx[0]+bx[1])/2, bx[2], None), ((bx[0]+bx[1])/2, bx[1], bx[2], None)])
    vT4 = G2_tail_d(arb(A0)); assert vT4 is not None and vT4 < 0, "G2 tail d fails"
    print(f"[PASS] (G2) (w,f) w<={U1}: {nW} boxes, max S <= {wW:.3e}; (d,r) d<={A0}, r<={B0}: {nDR} boxes, "
          f"max S <= {wDR:.3e}; r>={B0}: {nT3} boxes, max S <= {wT3:.3e}; d>={A0}: S <= {float(vT4):.3e}  "
          f"({time.time()-T_START:.0f}s)", flush=True)
    print(f"[PASS] (K) automatic: beta = {CF['beta']} <= 1")
    print(f"ALL CONDITIONS CERTIFIED ({NAME}) in {time.time()-T_START:.0f}s  =>  C_RA <= {CF['c']} "
          f"(given the Count-2 genie reduction)")


if __name__ == '__main__':
    main()
