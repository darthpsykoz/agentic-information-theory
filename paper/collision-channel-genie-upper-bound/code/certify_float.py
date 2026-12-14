#!/usr/bin/env python3
"""
SECOND (independent, floating-point interval) certifier for the certified theorem of the paper
"Improved Upper Bound on the Capacity of Random Multiple Access with Ternary Feedback":
the Count-2 scan-genie certificate with c = 551/1000 satisfies (P), (F), (G1), (G2).

Written independently of certify_ball.py.  numpy only.  Its rigour model trusts numpy's
exp/expm1/log to 1e-13 relative accuracy (see below); certify_ball.py trusts no float
transcendental.

Certificate:  c = 551/1000, beta = 465/1000, rho = 35/100,
  psi_i(u) = P_i(exp(-rho u)),  P_i Bernstein polynomials of degree 12 on [0,1]
  with coefficients A1/1e6 (psi1) and B2/1e6 (psi2); P_1(1) = 449/1000 = 1 - c exactly.
  Shadow function V(z) = c (z + exp(-beta z)).

Checked conditions (derivation: see the paper):
  (P)  psi1 > 0, psi2 > 0 on [0, inf); c - psi1 > 0.
  (F)  for all x > 0:        S(T0(x), B_F(x), c) <= 0,   B_F > 0
  (G1) for all 0 < a <= u:   S(A1t, B1t, C1t) <= 0,      B1t > 0
  (G2) for all 0 < d <= w:   S(A2t, B2t, C2t) <= 0,      B2t > 0
  (K)  automatic because beta <= 1.
where S(A,B,C) = sup_{z>=0} (A - B z - C e^{-beta z}) = A - C m(B/(beta C)),
m(y) = y (1 - ln y) for y < 1, m(y) = 1 for y >= 1.

Rigour model: IEEE double arithmetic, every +,-,*,/ result widened outward by one ulp
(np.nextafter); every elementary function value (exp, expm1, log) widened by a relative
factor 1e-13 (~450 ulp; numpy's documented accuracy is a few ulp).  All monotone special
functions are evaluated at interval endpoints only.  Polynomial ranges are enclosed by
interval de Casteljau subdivision of the Bernstein coefficients (range-enclosure property).
"""
import numpy as np, math, sys, time
from fractions import Fraction as Fr
from math import comb

INF = np.inf
WREL = 1e-13
np.seterr(all='ignore')

# ---------------------------------------------------------------- parameters
A1 = [208046, 1327287, -4721640, 13254743, -20487310, 23535318, -19859705,
      13865768, -7026116, 3146124, -428456, 546119, 449000]
B2 = [550429, 507553, 572088, 903789, -824382, 2463843, -1999893, 2774238,
      -1202521, 1480203, 243576, 721813, 655813]
C_FR, BETA_FR, RHO_FR = Fr(551, 1000), Fr(465, 1000), Fr(35, 100)
assert Fr(A1[-1], 10**6) == 1 - C_FR          # psi1(0) = phi1 = 1 - c exactly
assert BETA_FR <= 1
DEG = len(A1) - 1

# ---------------------------------------------------------------- interval type
def dn(x): return np.nextafter(x, -INF)
def up(x): return np.nextafter(x, INF)

class I:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        lo = np.asarray(lo, dtype=float)
        hi = lo if hi is None else np.asarray(hi, dtype=float)
        self.lo, self.hi = np.broadcast_arrays(lo, hi)
        self.lo = np.array(self.lo, dtype=float); self.hi = np.array(self.hi, dtype=float)
    @staticmethod
    def frac(f):
        v = float(f); fv = Fr(v)
        if fv == f: return I(v, v)
        return I(v, up(v)) if fv < f else I(dn(v), v)
    def __add__(s, o):
        o = o if isinstance(o, I) else I(o)
        return I(dn(s.lo + o.lo), up(s.hi + o.hi))
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o):
        o = o if isinstance(o, I) else I(o)
        return I(dn(s.lo - o.hi), up(s.hi - o.lo))
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        o = o if isinstance(o, I) else I(o)
        p = np.stack([s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi])
        assert not np.isnan(p).any(), "0*inf in interval product"
        return I(dn(p.min(0)), up(p.max(0)))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = o if isinstance(o, I) else I(o)
        assert (o.lo > 0).all(), "division by interval not strictly positive"
        p = np.stack([s.lo / o.lo, s.lo / o.hi, s.hi / o.lo, s.hi / o.hi])
        p = np.where(np.isnan(p), 0.0, p)            # inf/inf cannot occur for finite numerators
        return I(dn(p.min(0)), up(p.max(0)))
    def __getitem__(s, k): return I(s.lo[k], s.hi[k])
    def hull(s, o): return I(np.minimum(s.lo, o.lo), np.maximum(s.hi, o.hi))
    def meet(s, o): return I(np.maximum(s.lo, o.lo), np.minimum(s.hi, o.hi))
    def clip(s, lo, hi): return I(np.clip(s.lo, lo, hi), np.clip(s.hi, lo, hi))

def wlo(v):   # widen a function value downward
    return np.where(np.isinf(v), v, v - np.abs(v) * WREL - 1e-300)
def whi(v):
    return np.where(np.isinf(v), v, v + np.abs(v) * WREL + 1e-300)

def mono(f, X, increasing):
    """enclosure of monotone f over interval X (endpoint evaluation, widened)"""
    with np.errstate(all='ignore'):
        flo, fhi = f(X.lo), f(X.hi)
    if increasing: return I(wlo(flo), whi(fhi))
    return I(wlo(fhi), whi(flo))

# --- point evaluations of special functions (vectorized, x >= 0, x may be inf)
def _E(x): return np.exp(-x)                                   # e^{-x}
def _P1(x): return -np.expm1(-x)                               # 1-e^{-x}
def _Q(x):                                                     # x/(e^x-1)
    with np.errstate(all='ignore'):
        r = x / np.expm1(x)
    return np.where(x == 0, 1.0, np.where(np.isinf(x), 0.0, r))
def _PHI(x):                                                   # (1-e^{-x})/x
    with np.errstate(all='ignore'):
        r = -np.expm1(-x) / x
    return np.where(x == 0, 1.0, np.where(np.isinf(x), 0.0, r))
def _G(x):                                                     # p2(x)/x^2
    x = np.asarray(x, float)
    with np.errstate(all='ignore'):
        big = (-np.expm1(-x) - x * np.exp(-x)) / (x * x)
    xs = np.minimum(x, 0.2)
    ser = np.zeros_like(xs); term = np.ones_like(xs); k = 0
    # g(x) = sum_k (-x)^k/(k! (k+2)); alternating, decreasing terms for x<=0.2; 25 terms
    for k in range(25):
        ser = ser + term / (k + 2); term = term * (-xs) / (k + 1)
    r = np.where(x < 0.2, ser, big)
    return np.where(np.isinf(x), 0.0, r)
def _H(x):                                                     # g(x) e^x = (e^x-1-x)/x^2
    x = np.asarray(x, float)
    with np.errstate(all='ignore'):
        big = (np.expm1(x) - x) / (x * x)
    xs = np.minimum(x, 0.2)
    ser = np.zeros_like(xs); term = np.full_like(xs, 0.5);
    for k in range(25):
        ser = ser + term; term = term * xs / (k + 3)
    r = np.where(x < 0.2, ser, big)
    return np.where(np.isinf(x), INF, r)
def _M(y):                                                     # m(y)
    with np.errstate(all='ignore'):
        r = y * (1 - np.log(y))
    return np.where(y >= 1, 1.0, np.where(y <= 0, 0.0, r))

E = lambda X: mono(_E, X, False)
P1 = lambda X: mono(_P1, X, True)
Q = lambda X: mono(_Q, X, False)
PHI = lambda X: mono(_PHI, X, False)
G = lambda X: mono(_G, X, False)
H = lambda X: mono(_H, X, True)
def XE(X):                       # x e^{-x}, unimodal with max e^{-1} at x=1
    with np.errstate(all='ignore'):
        f = lambda x: np.where(np.isinf(x), 0.0, x * np.exp(-x))
        a, b = f(X.lo), f(X.hi)
    lo = np.minimum(a, b); hi = np.where((X.lo <= 1) & (X.hi >= 1), math.exp(-1), np.maximum(a, b))
    return I(wlo(lo), whi(hi))

C = I.frac(C_FR); PHI1 = I.frac(1 - C_FR); BETA = I.frac(BETA_FR); RHO = I.frac(RHO_FR)
ONE = I(1.0)

# ---------------------------------------------------------------- Bernstein ranges
def coef_iv(cs): return [I.frac(Fr(v, 10**6)) for v in cs]
CA, CB = coef_iv(A1), coef_iv(B2)
def deriv_coefs(cs):
    n = len(cs) - 1
    return [(cs[k + 1] - cs[k]) * float(n) for k in range(n)]   # exact-ish, interval ops
CA1, CB1 = deriv_coefs(CA), deriv_coefs(CB)
CA2, CB2 = deriv_coefs(CA1), deriv_coefs(CB1)

def bern_range(cs, S):
    """enclosure of the Bernstein polynomial with interval coefficients cs over s in S (subset [0,1])."""
    n = len(cs) - 1
    N = S.lo.shape
    b = [I(np.broadcast_to(c.lo, N).copy(), np.broadcast_to(c.hi, N).copy()) for c in cs]
    # step 1: restrict to [0, s_hi]: de Casteljau at t = s_hi, keep left polynomial
    t = I(S.hi); omt = ONE - t
    left = [b[0]]
    cur = b
    for r in range(1, n + 1):
        cur = [cur[k] * omt + cur[k + 1] * t for k in range(len(cur) - 1)]
        left.append(cur[0])
    # step 2: on [0, s_hi] re-parametrized by t' in [0,1]; restrict to [s_lo/s_hi, 1]: keep right part
    sh = np.where(S.hi > 0, S.hi, 1.0)
    tq = I(np.where(S.hi > 0, S.lo / sh, 0.0))
    tq = I(dn(tq.lo), up(tq.hi)).clip(0.0, 1.0)
    omt = ONE - tq
    cur = left; right = [cur[-1]]
    for r in range(1, n + 1):
        cur = [cur[k] * omt + cur[k + 1] * tq for k in range(len(cur) - 1)]
        right.append(cur[-1])
    lo = np.min(np.stack([c.lo for c in right]), 0); hi = np.max(np.stack([c.hi for c in right]), 0)
    return I(lo, hi)

def s_of(U):      # s = e^{-rho u} over interval U (decreasing)
    lo = wlo(np.exp(-RHO.hi * U.hi)); hi = whi(np.exp(-RHO.lo * U.lo))
    return I(np.maximum(lo, 0.0), np.minimum(hi, 1.0))
def psi1(U): return bern_range(CA, s_of(U))
def psi2(U): return bern_range(CB, s_of(U))
def dpsi(cs1, Ulo_iv, Uhi_iv):
    """enclosure of (psi(lo)-psi(hi))/(hi-lo) for lo<hi in the given ranges, via MVT:
       -psi'(v) = rho s P'(s) over s in [e^{-rho hi_max}, e^{-rho lo_min}]."""
    S = s_of(I(Ulo_iv.lo, Uhi_iv.hi))
    return RHO * S * bern_range(cs1, S)

def psi_pt(cs, x):
    """tight enclosure of psi at float points x (x finite, >= 0)"""
    return bern_range(cs, s_of(I(x)))

def dcent(cs, cs1, cs2, Aa, Bb):
    """enclosure of D(a,b) = (psi(b) - psi(a+b))/a over the rectangle Aa x Bb (a>0):
       centred form  D(center) + |dD/db| Db/2 + |dD/da| Da/2  with
       |dD/db| <= max|psi''| on [b, a+b],  |dD/da| <= max|psi''|/2 on [b, a+b];
       intersected with the plain mean-value range  -psi'([b, a+b]).  Returns I."""
    plain = dpsi(cs1, Bb, Aa + Bb)
    am = 0.5 * (Aa.lo + Aa.hi); bm = 0.5 * (Bb.lo + Bb.hi)
    fin = np.isfinite(Aa.hi) & np.isfinite(Bb.hi) & (am > 1e-7)
    am_s = np.where(fin, am, 1.0); bm_s = np.where(fin, bm, 0.0)
    um = I(am_s) + I(bm_s)
    um_pt = um.hi                                   # use a float point u_m >= a_m + b_m
    a_eff = I(um_pt - bm_s)                          # exact float difference (Sterbenz not needed: we
    a_eff = I(dn(a_eff.lo), up(a_eff.hi))            # re-derive a_eff as interval around um_pt - bm)
    Dc = (psi_pt(cs, bm_s) - psi_pt(cs, um_pt)) / I(np.where(a_eff.lo > 0, a_eff.lo, 1.0), np.where(a_eff.lo > 0, a_eff.hi, 1.0))
    # psi'' range on [b_lo, u_hi]
    S = s_of(I(Bb.lo, (Aa + Bb).hi))
    p2r = RHO * RHO * S * (bern_range(cs1, S) + S * bern_range(cs2, S))
    M2 = np.maximum(np.abs(p2r.lo), np.abs(p2r.hi))
    # point (a_eff, b_m) lies in the rectangle up to rounding; widen the rectangle half-widths
    hb = 0.5 * (Bb.hi - Bb.lo) + 1e-15 * (1 + np.abs(bm_s)); ha = 0.5 * (Aa.hi - Aa.lo) + np.abs(a_eff.hi - am_s) + 1e-15
    err = up(up(M2 * hb) + up(0.5 * M2 * ha))
    cent = I(dn(Dc.lo - err), up(Dc.hi + err))
    ok = fin & (a_eff.lo > 0) & np.isfinite(err)
    lo = np.where(ok, np.maximum(plain.lo, cent.lo), plain.lo)
    hi = np.where(ok, np.minimum(plain.hi, cent.hi), plain.hi)
    return I(lo, hi)

# ---------------------------------------------------------------- sup over z
def Ssup_upper(A, B, Cc):
    """upper bound of sup over the box of S(A,B,C) using monotonicity:
       S(A_hi, B_lo, C_lo) = A_hi - C_lo m(B_lo/(beta C_lo)); requires B_lo>0, C_lo>0."""
    ok = (B.lo > 0) & (Cc.lo > 0)
    Bl = np.where(ok, B.lo, 1.0); Cl = np.where(ok, Cc.lo, 1.0)
    y = dn(dn(Bl / up(BETA.hi * Cl)))               # lower bound of y
    m = wlo(_M(np.maximum(y, 1e-300)))
    m = np.where(y >= 1, 1.0, m)                     # exact branch
    val = up(A.hi - dn(Cl * m))
    return np.where(ok, val, INF)

# ---------------------------------------------------------------- conditions
def fresh_S(X):
    T0 = XE(X) + mono(lambda x: np.where(np.isinf(x), 1.0, x * x * _G(x)), X, True) * psi2(X)
    p1v = P1(X)
    BF = p1v * (C - psi1(X))
    return Ssup_upper(T0, BF, C)

def fresh_corner(x0):
    """x in (0, x0]: S <= x [ T0/x - (B/x)/beta (1 + ln(beta c / B_hi)) ], requires B_hi < beta c."""
    X = I(np.array([0.0]), np.array([x0]))
    T0x = E(X) + X * G(X) * psi2(X)                 # T0/x = e^{-x} + x g(x) psi2(x)
    cm = C - psi1(X)
    Bx = PHI(X) * cm                                 # B/x
    Bhi = (P1(X) * cm).hi
    assert (Bhi < (BETA * C).lo).all()
    L = dn(np.log(dn((BETA * C).lo / up(Bhi)))) - 1e-12
    val = up(T0x.hi - dn(dn(Bx.lo / BETA.hi) * (1 + L)))
    return val

def g1_parts(Aa, Bb, Uu, F=None):
    """return (A~, B~, C~) enclosures for the G1 step; F = interval of f=a/u if available."""
    q1 = Q(Aa); q2 = ONE - q1
    D1 = dcent(CA, CA1, CA2, Aa, Bb)
    K = q1 * P1(Bb) * D1
    p1a, p1u, p2a = psi1(Aa), psi1(Uu), psi2(Aa)
    At = K + q1 + q2 * p2a - p1u
    Bt = C - K - p1a + p1u
    # t1 = a/p1(b): upper bound
    with np.errstate(all='ignore'):
        t1hi = np.where(Bb.lo > 0, up(Aa.hi / dn(wlo(_P1(Bb.lo)))), INF)
        if F is not None:
            fh = F.hi
            alt = np.where(fh < 1, up(up(fh / dn(1 - fh)) / dn(wlo(_PHI(Bb.hi)))), INF)
            t1hi = np.minimum(t1hi, alt)
    phl = wlo(_PHI(up(BETA.hi * t1hi)))
    Ct_lo = dn(C.lo * dn(1 + dn(dn(q1.lo * BETA.lo) * phl)))
    Ct = I(Ct_lo, C.hi * (1 + BETA.hi) * 1.0000001)
    return At, Bt, Ct

def g1_S(Aa, Bb, Uu, F=None):
    At, Bt, Ct = g1_parts(Aa, Bb, Uu, F)
    return Ssup_upper(At, Bt, Ct)

def g1_corner(Uu, F):
    """corner u small, f near 1: needs B~ >= beta C~ everywhere (z*=0); then
       S <= u * [ q1 (1-f) phi(b) D1 + q1 M0 + (f g(a)/phi(a)) (psi2(a)-psi1(u)-c) ]."""
    Aa = F * Uu; Bb = (ONE - F) * Uu
    Bb = I(np.maximum(Bb.lo, 0.0), Bb.hi)
    At, Bt, Ct = g1_parts(Aa, Bb, Uu, F)
    branch_ok = Bt.lo > up(BETA.hi * Ct.hi)
    q1 = Q(Aa)
    D1 = dpsi(CA1, Bb, Uu)
    M0 = dpsi(CA1, I(np.zeros_like(Uu.lo)), Uu)     # (phi1 - psi1(u))/u, using psi1(0)=phi1 exactly
    term = q1 * (ONE - F) * PHI(Bb) * D1 + q1 * M0 + F * G(Aa) / PHI(Aa) * (psi2(Aa) - psi1(Uu) - C)
    return np.where(branch_ok, term.hi, INF)

def g2_S(Dd, Rr, Ww, F=None):
    return Ssup_upper(*g2_parts(Dd, Rr, Ww, F))

def g2_parts(Dd, Rr, Ww, F=None):
    # q1~ = 1/(1+R2),  R2 = p2(d) e^d/(d p1(r)) = d H(d)/p1(r)   [or f/(1-f) H(d)/phi(r)]
    with np.errstate(all='ignore'):
        R2lo = np.where(Rr.hi > 0, dn(dn(Dd.lo * wlo(_H(Dd.lo))) / up(whi(_P1(Rr.hi)))), INF)
        R2hi = np.where(Rr.lo > 0, up(up(Dd.hi * whi(_H(Dd.hi))) / dn(wlo(_P1(Rr.lo)))), INF)
        if F is not None:
            fl, fh = F.lo, F.hi
            a_lo = np.where(fl < 1, dn(dn(fl / up(1 - fl)) * wlo(_H(Dd.lo)) / up(whi(_PHI(Rr.lo)))), INF)
            a_hi = np.where(fh < 1, up(up(fh / dn(1 - fh)) * whi(_H(Dd.hi)) / dn(wlo(_PHI(Rr.hi)))), INF)
            R2lo = np.maximum(R2lo, np.where(np.isnan(a_lo), 0, a_lo)); R2hi = np.minimum(R2hi, a_hi)
        R2lo = np.where(np.isnan(R2lo), 0.0, R2lo)
    q1 = I(dn(1 / up(1 + R2hi)), up(1 / dn(1 + R2lo)))
    q1 = q1.clip(0.0, 1.0)
    q2 = ONE - q1
    E2 = dcent(CB, CB1, CB2, Dd, Rr)
    ratio = ONE - Q(Rr)                               # p2(r)/p1(r)
    q0t = q1 * E2 * ratio                             # q0/(1-q0) * (psi2(r)-psi2(w))
    p1r, p2d, p2w = psi1(Rr), psi2(Dd), psi2(Ww)
    At = q0t + q1 * (ONE + p1r) + q2 * p2d - p2w
    Bt = C - q0t - q1 * (PHI1 + p1r) - q2 * p2d + p2w
    # t2 = d p1(r)/p2(r) = d/(1-Q(r))  [or f phi(r)/((1-f) g(r))]
    with np.errstate(all='ignore'):
        den = dn(wlo(1 - _Q(Rr.lo)))
        t2hi = np.where(den > 0, up(Dd.hi / np.where(den > 0, den, 1.0)), INF)
        if F is not None:
            fh = F.hi
            alt = np.where(fh < 1, up(up(fh / dn(1 - fh)) * whi(_PHI(Rr.lo)) / dn(wlo(_G(Rr.hi)))), INF)
            t2hi = np.minimum(t2hi, alt)
    phl = wlo(_PHI(up(BETA.hi * t2hi)))
    Ct = I(dn(C.lo * dn(1 + dn(dn(q1.lo * BETA.lo) * phl))), C.hi * (1 + BETA.hi) * 1.0000001)
    return At, Bt, Ct

# ---------------------------------------------------------------- drivers
def uf_boxes_to_abu(U, F):
    Aa = F * U
    Bb = (ONE - F) * U
    Aa = I(np.maximum(Aa.lo, 0.0), Aa.hi); Bb = I(np.maximum(Bb.lo, 0.0), Bb.hi)
    return Aa, Bb, U

def bisect2(fun, ulo, uhi, flo, fhi, maxit=60, tag='', relu=True):
    """adaptive bisection over (u,f) boxes; fun(U,F) returns upper bounds (must be <0)."""
    todo = (np.array(ulo, float), np.array(uhi, float), np.array(flo, float), np.array(fhi, float))
    nboxes = 0; worst = -INF; it = 0
    while todo[0].size:
        it += 1
        assert it <= maxit, f"{tag}: bisection did not terminate; {todo[0].size} boxes left, e.g. u=[{todo[0][0]},{todo[1][0]}] f=[{todo[2][0]},{todo[3][0]}]"
        assert todo[0].size <= 2_000_000, f"{tag}: box budget exceeded ({todo[0].size} open boxes) -- certification FAILED"
        ul, uh, fl, fh = todo
        val = fun(I(ul, uh), I(fl, fh))
        good = val < 0
        nboxes += int(good.sum())
        if good.any(): worst = max(worst, float(val[good].max()))
        ul, uh, fl, fh = ul[~good], uh[~good], fl[~good], fh[~good]
        if ul.size == 0: break
        # effective widths: dependence on u, a=fu, b=(1-f)u decays like e^{-rho x} for large x
        decay = lambda x: np.maximum(np.exp(-0.35 * x), 0.02)
        wu = (uh - ul) * decay(ul)
        wf = (fh - fl) * np.maximum(uh * np.maximum(decay(fl * ul), decay((1 - fh) * ul)), 0.1)
        su = wu >= wf
        um = 0.5 * (ul + uh); fm = 0.5 * (fl + fh)
        nul = np.concatenate([ul[su], um[su], ul[~su], ul[~su]])
        nuh = np.concatenate([um[su], uh[su], uh[~su], uh[~su]])
        nfl = np.concatenate([fl[su], fl[su], fl[~su], fm[~su]])
        nfh = np.concatenate([fh[su], fh[su], fm[~su], fh[~su]])
        todo = (nul, nuh, nfl, nfh)
    return nboxes, worst

def bisect1(fun, lo, hi, maxit=60, tag=''):
    todo = (np.array(lo, float), np.array(hi, float)); nb = 0; worst = -INF; it = 0
    while todo[0].size:
        it += 1; assert it <= maxit, f"{tag}: no termination, e.g. [{todo[0][0]},{todo[1][0]}]"
        assert todo[0].size <= 2_000_000, f"{tag}: box budget exceeded -- certification FAILED"
        l, h = todo; val = fun(I(l, h)); good = val < 0
        nb += int(good.sum())
        if good.any(): worst = max(worst, float(val[good].max()))
        l, h = l[~good], h[~good]
        if l.size == 0: break
        m = np.where(np.isinf(h), np.maximum(2 * l, l + 8), 0.5 * (l + h))
        todo = (np.concatenate([l, m]), np.concatenate([m, h]))
    return nb, worst

def grid(lo, hi, n): e = np.linspace(lo, hi, n + 1); return e[:-1], e[1:]

def main():
    t0 = time.time()
    U0, A0 = 80.0, 40.0
    print("=== Count-2 scan genie, independent certificate: c = 551/1000, beta = 465/1000 ===")
    # (P) positivity on s in [0,1]
    S = I(np.linspace(0, 1, 2001)[:-1], np.linspace(0, 1, 2001)[1:])
    r1, r2 = bern_range(CA, S), bern_range(CB, S)
    assert r1.lo.min() > 0 and r2.lo.min() > 0 and (C.lo - r1.hi.max()) > 0
    print(f"[PASS] (P) psi1 in [{r1.lo.min():.6f},{r1.hi.max():.6f}], psi2 >= {r2.lo.min():.6f}, c - max psi1 > 0")
    # (F)
    x0 = 1e-3
    vc = fresh_corner(x0); assert (vc < 0).all()
    lo, hi = grid(x0, U0, 4000)
    nb, wf = bisect1(fresh_S, lo, hi, tag='fresh')
    nbt, wt = bisect1(fresh_S, np.array([U0]), np.array([INF]), tag='fresh tail')
    print(f"[PASS] (F) (0,{x0}]: S/x <= {float(vc.max()):.4f};  [{x0},{U0}]: {nb} boxes, max S <= {wf:.3e};  [{U0},inf): {nbt} boxes, max S <= {wt:.3e}")
    # (G1)
    uc, fc = 0.02, 0.9
    ul, uh = grid(0.0, uc, 16); fl, fh = grid(fc, 1.0, 16)
    UL, FL = np.meshgrid(ul, fl, indexing='ij'); UH, FH = np.meshgrid(uh, fh, indexing='ij')
    UL[UL == 0] = 0.0
    nbc, wc = bisect2(lambda U, F: g1_corner(U, F), UL.ravel(), UH.ravel(), FL.ravel(), FH.ravel(), tag='G1 corner', relu=False)
    def g1uf(U, F):
        Aa, Bb, Uu = uf_boxes_to_abu(U, F); return g1_S(Aa, Bb, Uu, F)
    regions = [((0.0, uc), (0.0, fc)), ((uc, U0), (0.0, 1.0))]
    nb1 = 0; w1 = -INF
    for (a_, b_), (c_, d_) in regions:
        nu = 64 if b_ > 1 else 8
        ue = np.concatenate([np.geomspace(max(a_, 1e-9), b_, nu + 1)]) if a_ > 0 else np.linspace(a_, b_, nu + 1)
        fe = np.linspace(c_, d_, 33)
        UL, FL = np.meshgrid(ue[:-1], fe[:-1], indexing='ij'); UH, FH = np.meshgrid(ue[1:], fe[1:], indexing='ij')
        n_, w_ = bisect2(g1uf, UL.ravel(), UH.ravel(), FL.ravel(), FH.ravel(), tag='G1')
        nb1 += n_; w1 = max(w1, w_)
    # tails: a<=A0, b>=U0-A0 ; a>=A0, b>=0
    def g1ab_tail1(Aa):
        Bb = I(np.full_like(Aa.lo, U0 - A0), np.full_like(Aa.lo, INF)); return g1_S(Aa, Bb, Aa + Bb)
    nt1, wt1 = bisect1(g1ab_tail1, *grid(0.0, A0, 200), tag='G1 tail1')
    def g1ab_tail2(Bb):
        Aa = I(np.full_like(Bb.lo, A0), np.full_like(Bb.lo, INF)); return g1_S(Aa, Bb, Aa + Bb)
    lo, hi = grid(0.0, 40.0, 40); nt2, wt2 = bisect1(g1ab_tail2, np.append(lo, 40.0), np.append(hi, INF), tag='G1 tail2')
    print(f"[PASS] (G1) corner [0,{uc}]x[{fc},1]: {nbc} boxes, max S/u <= {wc:.4f};  compact u<={U0}: {nb1} boxes, max S <= {w1:.3e};  tails: {nt1}+{nt2} boxes, max S <= {max(wt1, wt2):.3e}")
    # (G2)
    def g2uf(U, F):
        Dd, Rr, Ww = uf_boxes_to_abu(U, F); return g2_S(Dd, Rr, Ww, F)
    ue = np.concatenate([[0.0], np.geomspace(1e-3, U0, 96)])
    fe = np.linspace(0, 1, 33)
    UL, FL = np.meshgrid(ue[:-1], fe[:-1], indexing='ij'); UH, FH = np.meshgrid(ue[1:], fe[1:], indexing='ij')
    nb2, w2 = bisect2(g2uf, UL.ravel(), UH.ravel(), FL.ravel(), FH.ravel(), tag='G2')
    def g2_tail1(Dd):
        Rr = I(np.full_like(Dd.lo, U0 - A0), np.full_like(Dd.lo, INF)); return g2_S(Dd, Rr, Dd + Rr)
    nt1, wt1 = bisect1(g2_tail1, *grid(0.0, A0, 200), tag='G2 tail1')
    def g2_tail2(Rr):
        Dd = I(np.full_like(Rr.lo, A0), np.full_like(Rr.lo, INF)); return g2_S(Dd, Rr, Dd + Rr)
    lo, hi = grid(0.0, 40.0, 40); nt2, wt2 = bisect1(g2_tail2, np.append(lo, 40.0), np.append(hi, INF), tag='G2 tail2')
    print(f"[PASS] (G2) compact w<={U0}: {nb2} boxes, max S <= {w2:.3e};  tails: {nt1}+{nt2} boxes, max S <= {max(wt1, wt2):.3e}")
    print(f"[PASS] (K) automatic (beta = 465/1000 <= 1)")
    print(f"ALL CONDITIONS CERTIFIED in {time.time() - t0:.1f}s  =>  C_RA <= 0.551")

if __name__ == '__main__':
    main()
