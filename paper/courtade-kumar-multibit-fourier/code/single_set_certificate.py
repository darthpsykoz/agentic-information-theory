"""Certified verification of the finite computations in the proof of the single-set
inequality  mu*||c(A)||^2 <= mu + 1/4  (Theorem 1) and of the margins used in the
uniform high-noise theorem (Theorem 3).

All bounds are computed in rigorous interval arithmetic (ivl.py).  Each box check uses
only monotonicity facts proved in the paper (listed next to each check).  Output lines
starting with CERTIFIED are the claims used in the paper; the script raises
AssertionError if any of them fails.

Notation: v = ||c(A)||^2, alpha = 4/(v+1), v_s = alpha^2 v = 16 v/(v+1)^2,
M(v,w) = (v-3)^2/(32(v+1)) + (v+1)/(96 pi) * Delta(w),  Delta = 1 + Q - 12 P.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from ivl import Interval, F, PI, iexp, iln, isqrt, icos, isin, ipow, imin
import time

t0 = time.time()
PI2 = PI * PI
DELTA_UNIF = F(Fr(20, 4096 ** 2))   # delta = 20 r0^2 for r0 = 1/4096


def alpha(v):          # 4/(v+1), decreasing in v
    return F(4) / (v + 1)


def vs(v):             # 16v/(v+1)^2, decreasing for v > 1
    return F(16) * v / ((v + 1) * (v + 1))


def bonus_lo(vl, vh):  # min of (v-3)^2/(32(v+1)) over [vl, vh]  (decreasing on v<3, increasing on v>3)
    if vh <= 3:
        x = F(vh)
        return (x - 3) * (x - 3) / (F(32) * (x + 1))
    if vl >= 3:
        x = F(vl)
        return (x - 3) * (x - 3) / (F(32) * (x + 1))
    return F(0)


def kappa(a_hi):
    """kappa = min(pi^2/8, -ln sin(pi(a-1)/2)/a^2) evaluated at the largest alpha of the box;
    t -> -ln sin(pi(t-1)/2)/t^2 is decreasing on (1, 2), so this is a valid lower bound."""
    k0 = PI2 / 8
    if a_hi.hi <= 1:
        return k0
    s = isin(PI * (a_hi - 1) / 2)
    k1 = -iln(s) / (a_hi * a_hi)
    return imin(k0, k1)


# ------------------------------------------------------------------ Region IIIa
def region_IIIa_box(vl, vh):
    a_hi = alpha(F(vl))
    vs_lo = vs(F(vh))
    kap = kappa(a_hi)
    p_ub = iexp(-Interval(kap.lo) * vs_lo)                        # |P| <= exp(-kappa v_s)
    d1 = 1 - 12 * p_ub                                            # Q >= 0
    e = vs_lo - a_hi * a_hi
    eQ = iexp(-(PI2 / 2) * e) if e.lo > 0 else F(1)
    d2 = 1 - eQ - 12 * p_ub                                       # exactly one negative cos(pi w_i)
    # r >= 3 negative factors: min over q in [0,1] of 1 - q^3 - 12 min(p_ub, ((1-q)/2)^{3/2})
    # equals min(g(q*), 0) with q* = max(0, 1 - 2 p_ub^{2/3}).
    if p_ub.hi < 0.35355:                                         # p_ub < 2^{-3/2}, so q* > 0
        qs = 1 - 2 * ipow(p_ub, Fr(2, 3))
        g = 1 - qs * qs * qs - 12 * p_ub
    else:
        g = 1 - 12 * F(Fr(1, 2)) * isqrt(F(Fr(1, 2)))             # q* = 0 branch: 1 - 12*2^{-3/2}
    d3_lo = min(g.lo, 0)
    dlo = min(d1.lo, d2.lo, d3_lo)
    others_pos = min(d1.lo, d2.lo, g.lo) > 0
    b = bonus_lo(vl, vh)
    fac = (F(vh) + 1) / (96 * PI) if dlo < 0 else (F(vl) + 1) / (96 * PI)
    M = b + fac * Interval(dlo)
    return M.lo, others_pos


def grid(a, b, n):
    a, b = Fr(a), Fr(b)
    return [(a + (b - a) * i / n, a + (b - a) * (i + 1) / n) for i in range(n)]


worst_left = min(region_IIIa_box(l, h)[0] for l, h in grid("2.22", "2.986", 400))
worst_right = min(region_IIIa_box(l, h)[0] for l, h in grid("3.014", "4.74", 400))
mid = [region_IIIa_box(l, h) for l, h in grid("2.986", "3.014", 28)]
mid_ok = all(op for _, op in mid)
print(f"Region IIIa  [2.22,2.986]: min M >= {float(worst_left):.6e}")
print(f"Region IIIa  [3.014,4.74]: min M >= {float(worst_right):.6e}")
print(f"Region IIIa  [2.986,3.014]: all non-zero candidates of Delta positive: {mid_ok}")
assert worst_left > DELTA_UNIF.hi and worst_right > DELTA_UNIF.hi and mid_ok
print("CERTIFIED IIIa: M > 1.5e-6 > 20/4096^2 off the window, Delta >= 0 on the window")
assert worst_left > 1.5e-6 and worst_right > 1.5e-6


# ------------------------------------------------------------------ Region IIIb
# analytic sub-cases k_- in {0,1,3}:
v22 = F("2.22")
P0 = iexp(-(PI2 / 8) * vs(v22))
assert (12 * P0).hi < 0.1754 and (12 * P0).hi < (1 - F("0.75") * F("0.75") * F("0.75")).lo
assert (vs(v22) - 1).lo > 2.425
assert iexp(-(PI2 / 2) * F("2.425")).hi < 1e-5
# r >= 3 with qbar > 3/4: (1+q+q^2) > 3 sqrt(2) sqrt(1-q) for q in (3/4,1]: LHS increasing, RHS decreasing
assert (1 + F("0.75") + F("0.5625")).lo > (3 * isqrt(F(2)) * isqrt(F("0.25"))).hi
b22 = bonus_lo(Fr("2.10"), Fr("2.22"))
print(f"Region IIIb  k_- in {{0,1,3}}: Delta >= 0, M >= {float(b22.lo):.6e}")
assert b22.lo > 0.0058


def cert_k2_box(vl, vh, nvr):
    vl, vh = Fr(vl), Fr(vh)
    a_hi = alpha(F(vl))
    vs_lo, vs_hi = vs(F(vh)), vs(F(vl))
    b = bonus_lo(vl, vh)
    fac_lo, fac_hi = (F(vl) + 1) / (96 * PI), (F(vh) + 1) / (96 * PI)
    vr_min = max(Fr(0), Fr((vs_lo - 2 * a_hi * a_hi).lo))
    vr_max = Fr((vs_hi - 2).hi)
    cuts = [vr_min] + [c for c in (Fr(1, 4), Fr(1)) if vr_min < c < vr_max] + [vr_max]
    worst = None
    for k in range(len(cuts) - 1):
        for rl, rh in grid(cuts[k], cuts[k + 1], nvr):
            Rl, Rh = F(rl), F(rh)
            wb2_lo = (vs_lo - Rh) / 2
            wb2_hi = (vs_hi - Rl) / 2
            if wb2_lo.lo > (a_hi * a_hi).hi or wb2_hi.hi < 1:
                continue                                   # infeasible: need 1 < wbar^2 <= alpha^2
            wb_lo = isqrt(Interval(max(wb2_lo.lo, 1)))
            wb_hi = isqrt(Interval(min(wb2_hi.hi, (a_hi * a_hi).hi)))
            # P <= sin^2(pi(wbar-1)/2) exp(-pi^2 v_rem/8)   (increasing in wbar, decreasing in v_rem)
            s = isin(PI * (Interval(wb_hi.hi) - 1) / 2)
            p2 = s * s * iexp(-(PI2 / 8) * Rl)
            # q1 q2 Q_rem >= T
            if rh <= Fr(1, 4):
                cq = icos(PI * (Interval(a_hi.hi) - 1))         # -cos(pi alpha) = cos(pi(alpha-1))
                T = cq * cq * icos(PI * isqrt(Rh))
            elif rh <= 1:
                cq = icos(PI * (Interval(wb_lo.lo) - 1))
                T = cq * cq * (-icos(PI * (1 - isqrt(Rh))))   # cos(pi sqrt(rh)) = -cos(pi(1-sqrt(rh)))
            else:
                cq = icos(PI * (Interval(wb_lo.lo) - 1))
                T = -(cq * cq)
            dl = 1 + T - 12 * p2
            M = b + (fac_hi if dl.lo < 0 else fac_lo) * Interval(dl.lo)
            worst = M.lo if worst is None else min(worst, M.lo)
    return worst


mk2 = min(cert_k2_box(l, h, 100) for l, h in grid("2.10", "2.22", 240))
print(f"Region IIIb  k_- = 2: min M >= {mk2:.6e}")
assert mk2 > 1e-5 > DELTA_UNIF.hi
print("CERTIFIED IIIb: M > 1e-5")

# ------------------------------------------------------------------ Region II constants
# e <= (v-2)/(2v(v-1)) + 2 delta/(v-1), maximised at v = 2.10 (increasing on (2, 2+sqrt 2))
e_max = F(Fr(1, 10)) / (2 * F("2.1") * F("1.1"))
e_maxu = e_max + 2 * DELTA_UNIF
x = 2 * PI2 * e_maxu
c_log = -iln(1 - x) / x                       # -ln(1-x)/x increasing; value at the largest x
print(f"Region II: e <= {float(e_max.hi):.6f} (+2delta: {float(e_maxu.hi):.6f}), 2pi^2 e <= {float(x.hi):.5f}, c <= {float(c_log.hi):.5f}")
assert x.hi < 1 and c_log.hi < 1.3046
normR = isqrt(F(Fr(1, 2))) + isqrt(c_log * e_maxu)
assert normR.hi < 1
a_lo = (F(Fr(1, 4)) - DELTA_UNIF) / F("1.1")
assert a_lo.lo > 0.22727
L2 = 2 * a_lo - e_maxu                         # ||L||^2 = 2a - e
assert L2.lo > (c_log * e_maxu).hi
d_max = (1 + c_log) * e_maxu / 2
print(f"Region II: d <= {float(d_max.hi):.6f}")
assert d_max.hi < 0.024945
loc = Interval(d_max.hi) * (1 + 2 * iln(2 / Interval(d_max.hi)))
print(f"Region II: d(1+2ln(2/d)) <= {float(loc.hi):.6f} < 1/4")
assert loc.hi < 0.25
# bridge (uniform theorem, Case 3(iv)):
r0 = F(Fr(1, 4096))
rhs = ((F("0.005") / a_lo) * (8 + 2 * iln(F(400))) + 4 * r0 * r0 / a_lo) / ((1 - r0) * (1 - r0))
print(f"Case 3(iv), d <= 0.005: aD/(r^2 d) <= {float(rhs.hi):.6f} < 1/2")
assert rhs.hi < 0.44
gap = F("0.005") * (F(Fr(1, 4)) - loc) / F(Fr(1, 4))
print(f"Case 3(iv), d in (0.005, d_max]: a(v-1) <= 1/4 - {float(gap.lo):.4e}")
assert gap.lo > DELTA_UNIF.hi

# ------------------------------------------------------------------ Region IV and Case 3 constants
v474 = F("4.74")
assert (v474 * v474 - 6 * v474 + 6).lo > 0     # v >= 3+sqrt3 region contains [4.74, inf)
m4 = F(Fr(1, 4)) - 3 * (v474 - 1) / (2 * v474 * v474)
print(f"Region IV at v=4.74: 1/4 - 3(v-1)/(2v^2) = {float(m4.lo):.4e}")
assert m4.lo > DELTA_UNIF.hi
# window (2.986, 3.014) forces |a - 1/8| <= 1/1024
lo_a = (F(Fr(1, 4)) - DELTA_UNIF) / F("2.014")
hi_a = F(Fr(1, 4)) / F("1.986")
assert (F(Fr(1, 8)) - lo_a).hi < 1 / 1024 and (hi_a - F(Fr(1, 8))).hi < 1 / 1024
print(f"window: a in [{float(lo_a.lo):.6f}, {float(hi_a.hi):.6f}] subset of [1/8-1/1024, 1/8+1/1024]")
# Case 2 (a <= 1/20): a ln(1/a) - a/2 < 1/8 at a = 1/20 (increasing on (0, e^{-3/2}))
c2 = F(Fr(1, 20)) * iln(F(20)) - F(Fr(1, 40))
assert c2.hi < 0.125
# Case 3 error coefficient at a = 1/20 and at a = 1/10 (decreasing in a)
for a0, bound in ((Fr(1, 20), 10), (Fr(1, 10), 6)):
    A0 = F(a0)
    c3 = F(Fr(1, 2)) + 1 / (2 * isqrt(A0)) + 1 / (3 * A0)
    print(f"remainder coefficient at a = {a0}: {float(c3.hi):.4f} < {bound}")
    assert c3.hi < bound
print("CERTIFIED: Region II, Region IV and Case 2/3 constants")

# ------------------------------------------------------------------ constants of the 2-bit and near-balanced 3-bit theorems
r64 = F(Fr(1, 64))
s3 = ipow(F(3), Fr(1, 4))
assert (s3 / isqrt(F(2)) + 3 * r64).hi < 1                       # ||Z||_4 <= r sqrt(a)
assert (3 * isqrt(F(3)) / 2 + 27 * r64 / isqrt(F(2)) + 27 * r64 * r64).hi < 3   # |E Z^3| coefficient
# eq. (2) numbers, j <= 2: a >= 1/10, d <= 0.018 a
e2 = (F("0.018") * (8 + 2 * iln(2 / F("0.0018"))) + 4 * r64 * r64 / F("0.1")) / ((1 - r64) * (1 - r64))
print(f"local comparison j<=2: {float(e2.hi):.4f} < 0.42"); assert e2.hi < 0.42
r512 = F(Fr(1, 512))
e3 = (F("0.03") * (12 + 2 * iln(2 / F("0.003"))) + 4 * r512 * r512 / F("0.1")) / ((1 - r512) * (1 - r512) * (1 - r512))
print(f"local comparison j=3: {float(e3.hi):.4f} < 0.76"); assert e3.hi < 0.76
# 2-bit: rounding constants
x1 = 2 * PI2 * F("0.016")
assert x1.hi < 0.32 and (-iln(1 - F("0.32")) / F("0.32")).hi < 1.25
assert (F(1) + isqrt(F("1.25") * F("0.016"))).hi < isqrt(F("1.5")).lo
assert (F("0.1") * iln(F(10))).hi < 0.231 and F("0.231").hi < (F("0.25") - F("0.35") / 2000).lo
assert (F("0.002") - 6 * r64 * r64).lo > F("0.5").hi / 2000
# near-balanced 3-bit (r <= 1/512, |a-1/8| <= 1/1024)
amin, amax = F(Fr(1, 8) - Fr(1, 1024)), F(Fr(1, 8) + Fr(1, 1024))
vmin = 1 + (F(Fr(1, 4)) - 12 * r512 * r512) / amax
assert vmin.lo > 2.983
Dl = 3 * PI * ((8 * amax - 1) * (8 * amax - 1) / (4 * amin) + (16 * amax - 1) * 12 * r512 * r512 / amin)
assert Dl.hi < 0.006
assert (12 * iexp(-(PI2 / 8) * F("2.983"))).hi < 1 / 3
assert iexp(-(PI2 / 2) * F("1.983")).hi < 0.65
q = F("0.86")
assert (18 * isqrt(1 - q)).hi < (2 * isqrt(F(2)) * (1 + q + q * q)).lo
assert ipow(F("0.65"), Fr(1, 3)).lo > 0.86
assert (1 + 16 * amin / (16 * amin - 1)).hi < 3.02
assert (-2 * iln(F("0.982")) / PI2).hi < 0.004
assert (isqrt(F("3.02")) + isqrt(F("0.004"))).hi < 2 and (isqrt(F("2.983")) - isqrt(F("0.004"))).lo > isqrt(F(2)).hi
assert ((F(1) / 1024) / amin + F("0.021")).hi < 0.03
print("CERTIFIED: constants of the two-bit and near-balanced three-bit arguments")
print(f"total time {time.time() - t0:.1f} s")
