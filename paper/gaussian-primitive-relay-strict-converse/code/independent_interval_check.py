"""Independent re-verification of the certified numbers of the accompanying paper (Theorem 2,
Table II, and the achievable-rate evaluation of Proposition 2), written separately from
ivdec.py / converse_certificate.py / rpc_lower_bound_certificate.py and sharing no code with them:
  * interval arithmetic on exact rationals (fractions.Fraction), each result rounded OUTWARD
    to the dyadic grid 2^-PBITS;
  * exp / ln / erf from scratch (Taylor / atanh / positive erf series with explicit remainder
    bounds), pi from a hard-coded 41-digit enclosure;
  * the BWO/EGN constants are evaluated in closed rational form (no sqrt needed):
        sqrt(k) <= sqrt(a) (1 + G),   G = (v0 - e^{2b} e^{-2 eps} (1-rho^2)/(1+S12)) M^2 (1+S12) / (2 S12 S13 (M+1));
  * the per-bin parameter plan (w_i, kappa_i, L_i^+) is chosen by this script's own float search
    (different grid: 400 bins, exponent 1.6, kappa shrunk by 1e-3), then re-checked rigorously.

Converse certificate logic (Lemma 4 + Proposition 1 of the paper):
  bin [tl,th]: L(t) <= L+ (L+^2/th + dmin e^{-L+} > kmax, or L+ = ln(1+th));
  s_lo = dmin e^{-L+},  s_hi = min(1/(1+tl), kmax e^{2 kap}/(1+kmax tl));
  if  LHS(s_lo) - beta0 > 0  and  (LHS - beta0)^2 > 2 S12 (s_hi+w)(1+s_hi/w) kap
  then kappa(t) > kap on the bin, contributing (th-tl) dmin^2 e^{-2L+} e^{2kap}(e^{2kap}-1) to k-d;
  contradiction iff the sum exceeds kmax - dmin.
Usage: python3 independent_interval_check.py   (all points + RPC; ~5 s to a few min)
       python3 independent_interval_check.py conv | rpc
"""
from fractions import Fraction as F
import math, sys

PBITS = 220
SC = 1 << PBITS


def _dn(x):
    return F(math.floor(x * SC), SC)


def _up(x):
    return F(-math.floor(-x * SC), SC)


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(s, lo, hi=None):
        lo = F(lo)
        hi = lo if hi is None else F(hi)
        assert lo <= hi
        s.lo, s.hi = _dn(lo), _up(hi)

    @staticmethod
    def c(x):
        return x if isinstance(x, Iv) else Iv(F(x))

    def __add__(s, o):
        o = Iv.c(o); return Iv(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__

    def __neg__(s):
        return Iv(-s.hi, -s.lo)

    def __sub__(s, o):
        return s + (-Iv.c(o))

    def __rsub__(s, o):
        return Iv.c(o) - s

    def __mul__(s, o):
        o = Iv.c(o)
        c = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]
        return Iv(min(c), max(c))
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = Iv.c(o)
        assert o.lo > 0 or o.hi < 0
        c = [s.lo / o.lo, s.lo / o.hi, s.hi / o.lo, s.hi / o.hi]
        return Iv(min(c), max(c))

    def __rtruediv__(s, o):
        return Iv.c(o) / s

    def f(s):
        return float(s.lo), float(s.hi)


def imin(a, b):
    a, b = Iv.c(a), Iv.c(b); return Iv(min(a.lo, b.lo), min(a.hi, b.hi))


W = 280                      # fixed-point working bits for series (directed rounding)
ONE = 1 << W


def _fx(x, upper):
    """rational -> integer X with X/2^W <= x (lower) or >= x (upper)."""
    v = F(x) * ONE
    return -math.floor(-v) if upper else math.floor(v)


def _mul(a, b, upper):
    return -((-a * b) >> W) if upper else (a * b) >> W


def _div_int(a, k, upper):
    return -((-a) // k) if upper else a // k


def _exp_nonneg(r, upper):
    r = F(r); assert r >= 0
    m = 0
    while r > F(1, 8) * (1 << m):
        m += 1
    Y = _fx(r / (1 << m), upper)
    S, t, j = 0, ONE, 0
    while True:
        S += t
        t = _div_int(_mul(t, Y, upper), j + 1, upper)
        j += 1
        if t == 0 or (j > 8 and t < 4):
            break
    if upper:
        S += 2 * t + 2 * j + 2          # tail (ratios <= 1/8) + accumulated rounding slack
    else:
        S -= 2 * j + 2
    for _ in range(m):
        S = _mul(S, S, upper)
    return F(S, ONE)


def _exp_pt(r, upper):
    r = F(r)
    if r >= 0:
        return _exp_nonneg(r, upper)
    d = _exp_nonneg(-r, not upper)
    return _up(1 / d) if upper else _dn(1 / d)


def _atanh_bounds(z):
    """[lo, hi] enclosing atanh(z), 0 <= z < 1/2, fixed-point positive series."""
    z = F(z); assert 0 <= z < F(1, 2)
    out = []
    for upper in (False, True):
        Z = _fx(z, upper); Z2 = _mul(Z, Z, upper)
        S, p, j = 0, Z, 0
        while p > 0:
            S += _div_int(p, 2 * j + 1, upper)
            p = _mul(p, Z2, upper); j += 1
            if j > 400: break
        S = S + 2 * p + j + 2 if upper else S - j - 2
        out.append(F(S, ONE))
    return out[0], out[1]


_l2lo, _l2hi = _atanh_bounds(F(1, 3))
LN2 = Iv(2 * _l2lo, 2 * _l2hi)


def _ln_pt(x, upper):
    x = F(x); assert x > 0
    e = 0
    while x >= 2: x /= 2; e += 1
    while x < 1: x *= 2; e -= 1
    lo, hi = _atanh_bounds((x - 1) / (x + 1))
    base = (2 * hi) if upper else (2 * lo)
    l2 = LN2.hi if (upper == (e >= 0)) else LN2.lo
    return base + e * l2


def iln(x):
    x = Iv.c(x); return Iv(_ln_pt(x.lo, False), _ln_pt(x.hi, True))


def iexp(x):
    x = Iv.c(x); return Iv(_exp_pt(x.lo, False), _exp_pt(x.hi, True))


PI = Iv(F("3.1415926535897932384626433832795028841971"), F("3.1415926535897932384626433832795028841972"))


def isqrt_iv(x):
    x = Iv.c(x); assert x.lo >= 0
    lo = F(math.isqrt(math.floor(x.lo * SC * SC)), SC)
    hi = F(math.isqrt(math.floor(x.hi * SC * SC)) + 1, SC)
    assert lo * lo <= x.lo and hi * hi >= x.hi
    return Iv(lo, hi)


def _erfsum(x, upper):
    """sum_{n>=0} 2^n x^{2n+1}/(2n+1)!!  (positive terms), directed fixed point."""
    X = _fx(x, upper); X2 = _mul(X, X, upper)
    S, t, n = 0, X, 0
    while True:
        S += t
        t = _div_int(_mul(t, 2 * X2, upper), 2 * n + 3, upper)
        n += 1
        ratio_small = 2 * F(x) ** 2 / (2 * n + 1) < F(1, 2)
        if ratio_small and t < 2:
            break
    if upper:
        S += 2 * t + n + 4
    else:
        S -= n + 4
    return F(S, ONE)


def ierf_pt(x):
    """erf(x), rational x >= 0:  2/sqrt(pi) e^{-x^2} * sum 2^n x^{2n+1}/(2n+1)!!."""
    x = F(x); assert x >= 0
    Ssum = Iv(_erfsum(x, False), _erfsum(x, True))
    return 2 / isqrt_iv(PI) * iexp(-x * x) * Ssum


# ------------------------------------------------------------------ converse
def fconst(S12, S13, S23, eps):
    M = (1 + S13) * (1 + S23) - 1
    a = (M + S12 * S23) / (M * (1 + S23))
    rho2 = S12 * S13 / (a * M * M)
    e2b = (1 + S13) * (1 + S12 * S23 / M)
    v0 = S13 * (1 - S12 * (M + 1) / (M * (1 + S12))) ** 2 + S12 * S13 * (M + 1) ** 2 / (M * M * (1 + S12) ** 2) + 1 \
        - 2 * S12 * S13 * (M + 1) / (M * M * (1 + S12))
    G = (v0 - e2b * math.exp(-2 * eps) * (1 - rho2) / (1 + S12)) * M * M * (1 + S12) / (2 * S12 * S13 * (M + 1))
    kmax = a * (1 + G) ** 2
    dmin = a * math.exp(-2 * eps)
    beta0 = 2 * eps + 0.5 * math.log(kmax / a)
    U0 = 0.5 * math.log((1 + S12) / (a * (1 + S23)))
    return a, kmax, dmin, beta0, U0


def iconst(S12, S13, S23, eps):
    S12, S13, S23, eps = (F(v) for v in (S12, S13, S23, eps))
    M = (1 + S13) * (1 + S23) - 1
    assert S12 < M
    a = (M + S12 * S23) / (M * (1 + S23))
    rho2 = S12 * S13 / (a * M * M)
    assert 0 < rho2 < 1
    e2b = (1 + S13) * (1 + S12 * S23 / M)
    v0 = S13 * (1 - S12 * (M + 1) / (M * (1 + S12))) ** 2 + S12 * S13 * (M + 1) ** 2 / (M * M * (1 + S12) ** 2) + 1 \
        - 2 * S12 * S13 * (M + 1) / (M * M * (1 + S12))
    G = (v0 - e2b * iexp(-2 * eps) * (1 - rho2) / (1 + S12)) * (M * M * (1 + S12) / (2 * S12 * S13 * (M + 1)))
    G = Iv(G.hi)          # upper bound on (sqrt k - sqrt a)/sqrt a
    assert G.lo > -1
    kmax = Iv((a * (1 + G) * (1 + G)).hi)
    dmin = Iv((a * iexp(-2 * eps)).lo)
    beta0 = 2 * eps + F(1, 2) * iln(kmax / a)
    U0 = F(1, 2) * iln((1 + S12) / (a * (1 + S23)))
    return S12, S13, a, kmax, dmin, beta0, U0


def fplan_bin(S12, S13, tl, th, a, kmax, dmin, beta0, U0):
    cap = math.log1p(th)
    f = lambda L: L * L / th + dmin * math.exp(-L)
    if th <= 0 or f(cap) <= kmax:
        Lp = cap
    else:
        lo, hi = 0.0, cap
        for _ in range(60):
            mid = (lo + hi) / 2
            if f(mid) <= kmax: lo = mid
            else: hi = mid
        Lp = hi * (1 + 1e-9)
    slo = dmin * math.exp(-Lp)
    best = (0.0, 1.0)
    ws = [10 ** (-4 + 5 * j / 120) for j in range(121)]
    if S13 / S12 - slo > 0:
        ws += [(S13 / S12 - slo) * c for c in (0.97, 0.99, 1.0)]
    for w in ws:
        g = 0.5 * math.log1p(min((slo + w) * S12, S13)) - U0 - 0.5 * math.log1p(w * S12 / (1 + S12)) - beta0
        if g <= 0: continue
        lo, hi = 0.0, 1.0
        for _ in range(60):
            k = (lo + hi) / 2
            shi = min(1 / (1 + tl), kmax * math.exp(2 * k) / (1 + kmax * tl))
            if g * g > 2 * S12 * (shi + w) * (1 + shi / w) * k: lo = k
            else: hi = k
        if lo > best[0]: best = (lo, w)
    return best[0] * 0.999, best[1], Lp


def certify(pt, eps_s, Tmax, N=400, power=1.6):
    S12f, S13f, S23f = (float(F(v)) for v in pt)
    epsf = float(F(eps_s))
    a_f, kmax_f, dmin_f, beta0_f, U0_f = fconst(S12f, S13f, S23f, epsf)
    S12, S13, a, kmax, dmin, beta0, U0 = iconst(*pt, eps_s)
    ts = [F(round(Tmax * (i / N) ** power * 10 ** 9), 10 ** 9) for i in range(N + 1)]
    total = Iv(0)
    nb = 0
    for tl, th in zip(ts[:-1], ts[1:]):
        kap_f, w_f, Lp_f = fplan_bin(S12f, S13f, float(tl), float(th), a_f, kmax_f, dmin_f, beta0_f, U0_f)
        if kap_f <= 0: continue
        kap, w = F(kap_f), F(w_f)
        Lcap = iln(1 + th)
        Lp = F(Lp_f)
        if not (th > 0 and Lp < Lcap.lo and (Lp * Lp / th + dmin * iexp(-Lp)).lo > kmax.hi):
            Lp = Lcap.hi
        slo = dmin * iexp(-Lp)
        shi = Iv(imin(1 / Iv(1 + tl), kmax * iexp(2 * kap) / (1 + kmax * tl)).hi)
        lhs = F(1, 2) * iln(1 + imin((slo + w) * S12, S13)) - U0 - F(1, 2) * iln(1 + w * S12 / (1 + S12))
        g = lhs - beta0
        if not g.lo > 0: continue
        if not (g * g).lo > (2 * S12 * (shi + w) * (1 + shi / w) * kap).hi: continue
        u = iexp(2 * kap)
        total = total + (th - tl) * dmin * dmin * iexp(-2 * Lp) * u * (u - 1)
        nb += 1
    delta = kmax - dmin
    ok = total.lo > delta.hi
    print(f"S={pt} eps={eps_s} nats ({float(F(eps_s))/math.log(2):.4e} bits): "
          f"{'CERTIFIED' if ok else 'NOT certified'}  sum>={float(total.lo):.6e}  delta<={float(delta.hi):.6e}  bins={nb}")
    sys.stdout.flush()
    return ok


# ------------------------------------------------------------------ achievability
def rpc_benchmark(p_s="0.8515", s2_s="1.2252", step=F(1, 50), top=9):
    """On/off randomized power control, S12=S13=1, C0=1/2 bit: rigorous lower bound (bits)."""
    p, s2 = F(p_s), F(s2_s)
    P1 = 1 / p
    c0 = F(1, 2) * LN2
    A = F(1, 2) * iln(1 + P1 + P1 / (1 + s2))
    B = F(1, 2) * iln(1 + P1) - F(1, 2) * iln(1 + 1 / s2)
    edges = [k * step for k in range(int(top / step) + 1)]
    def cdfs(v):
        # P(|Y| <= e) = erf(e / sqrt(2v)); evaluate erf at rational lower/upper bracket of e/sqrt(2v)
        sv = isqrt_iv(Iv(2 * v))
        out = []
        for e in edges:
            arg = Iv(e) / sv
            out.append(Iv(ierf_pt(arg.lo).lo, ierf_pt(arg.hi).hi))
        return out
    c0s, c1s = cdfs(F(1)), cdfs(1 + P1)
    MI = Iv(0)
    def cell(c, k):
        if k < len(edges) - 1:
            return Iv(max(c[k + 1].lo - c[k].hi, F(0)), c[k + 1].hi - c[k].lo)
        return Iv(max(1 - c[k].hi, F(0)), 1 - c[k].lo)
    # data processing: I(Q;Y1) >= I(Q; cell(|Y1|)); evaluate sum_k [ (1-p) a0 ln(a0/m) + p a1 ln(a1/m) ]
    # in interval arithmetic: the resulting interval encloses the exact binned value.
    for k in range(len(edges)):
        a0, a1 = cell(c0s, k), cell(c1s, k)
        assert a0.lo > 0 and a1.lo > 0, "nonpositive cell probability: adjust grid"
        m = (1 - p) * a0 + p * a1
        MI = MI + (1 - p) * a0 * iln(a0 / m) + p * a1 * iln(a1 / m)
    R = MI + imin(p * A, c0 + p * B)
    Rb = R / LN2
    Rcf = F(1, 2) * iln(F(12, 5)) / LN2
    print(f"I(Q;cells) nats in [{float(MI.lo):.8f},{float(MI.hi):.8f}];  pA={float((p*A).lo):.8f}, c0+pB={float((c0+p*B).lo):.8f}")
    print(f"RPC on/off rate >= {float(Rb.lo):.7f} bits ; R_CF <= {float(Rcf.hi):.7f} bits ; margin >= {float(Rb.lo - Rcf.hi):.4e}")
    return Rb


if __name__ == "__main__":
    which = sys.argv[1:] or ["conv", "rpc"]
    if "rpc" in which:
        rpc_benchmark()
    if "conv" in which:
        table = [(("1", "1", "1"), "2.38e-5", 1.5), (("1/2", "1/2", "1/2"), "3.18e-5", 1.5),
                 (("2", "2", "2"), "9.51e-6", 1.5), (("3", "3", "3"), "4.11e-6", 2.0),
                 (("10", "10", "10"), "1.26e-7", 4.0), (("1", "1", "5"), "1.9e-6", 4.0),
                 (("1", "2", "1"), "2.1e-6", 1.5), (("2", "1", "1"), "5.39e-6", 2.0),
                 (("1", "1/2", "1"), "1.43e-5", 2.0)]
        for pt, e, T in table:
            certify(pt, e, T)
