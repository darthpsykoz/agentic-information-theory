#!/usr/bin/env python3
"""Rigorous outward-rounded verification of the 3-message vs 2-message separation
in Kaspi's interactive two-way lossy source coding problem.

Instance:
    X, Y in {0, 1}, P = [[4, 9], [8, 4]] / 25,
    Hamming distortions d1 = d2 = d_H, Lagrangian penalty lambda = (3, 3).

Part A (3-message achievability, 1 -> 2 -> 1):
    Constructs an explicit 6-leaf rational split tree and its exact rational
    stochastic kernels (U1, U2, U3). Verifies in exact rational arithmetic
    (fractions.Fraction) that:
      - the marginal law on (X, Y) equals P identically;
      - the Kaspi Markov chains hold identically;
      - the distortions D1, D2 are exact rationals.
    Encloses C_P, the sum-rate R, and Phi_1^(3)(3, 3) using exact rational
    atanh series with certified truncation remainders (zero floating-point).

Part B (2-message converse, both orders 1 -> 2 and 2 -> 1):
    Certifies G_1^(2)(1/2, 1/2) <= c (and symmetrically G_2^(2)(1/2, 1/2) <= c)
    via dual affine majorants F(t, s) - m'(t)(s - 1/2) - m(t - 1/2) <= c on [0, 1]^2
    using outward-rounded IEEE-754 interval arithmetic (every +, -, *, / rounded
    outward via np.nextafter; log2 computed from bit-exact np.frexp plus a
    certified atanh polynomial with explicit remainder bound — zero reliance on
    libm transcendental rounding).
"""
from fractions import Fraction
import math
import sys
import numpy as np


# ---------------------------------------------------------------------------
# Exact rational certified bounds for ln(q), log2(q), 1/e, 1/(e ln 2)
# ---------------------------------------------------------------------------

def rat_ln_interval(q: Fraction, terms: int = 28) -> tuple[Fraction, Fraction]:
    """Return exact rational (lo, hi) with lo <= ln(q) <= hi for rational q > 0."""
    assert q > 0
    # Range-reduce q = 2^k * r with r in [1, 2)
    k = 0
    r = q
    while r >= 2:
        r /= 2
        k += 1
    while r < 1:
        r *= 2
        k -= 1
    # ln(r) = 2 * sum_{j=0}^{m-1} u^(2j+1)/(2j+1) + R_m, u = (r-1)/(r+1) in [0, 1/3)
    u = (r - 1) / (r + 1)
    u2 = u * u
    lo_r = Fraction(0)
    upow = u
    for j in range(terms):
        lo_r += Fraction(2, 2 * j + 1) * upow
        upow *= u2
    # Remainder 0 <= R_m <= 2 * u^(2m+1) / ((2m+1) * (1 - u^2))
    rem_r = Fraction(2, 2 * terms + 1) * upow / (1 - u2)
    hi_r = lo_r + rem_r
    if k == 0:
        return lo_r, hi_r
    ln2_lo, ln2_hi = _LN2_INT
    if k > 0:
        return lo_r + k * ln2_lo, hi_r + k * ln2_hi
    else:
        return lo_r + k * ln2_hi, hi_r + k * ln2_lo


def _compute_ln2_interval(terms: int = 34) -> tuple[Fraction, Fraction]:
    u = Fraction(1, 3)
    u2 = u * u
    lo = Fraction(0)
    upow = u
    for j in range(terms):
        lo += Fraction(2, 2 * j + 1) * upow
        upow *= u2
    rem = Fraction(2, 2 * terms + 1) * upow / (1 - u2)
    return lo, lo + rem


_LN2_INT = _compute_ln2_interval()


def rat_log2_interval(q: Fraction, terms: int = 28) -> tuple[Fraction, Fraction]:
    """Return exact rational (lo, hi) with lo <= log2(q) <= hi for rational q > 0."""
    assert q > 0
    k = 0
    r = q
    while r >= 2:
        r /= 2
        k += 1
    while r < 1:
        r *= 2
        k -= 1
    if r == 1:
        return Fraction(k), Fraction(k)
    ln_r_lo, ln_r_hi = rat_ln_interval(r, terms=terms)
    ln2_lo, ln2_hi = _LN2_INT
    # Since ln_r >= 0 and ln2 > 0:
    return k + ln_r_lo / ln2_hi, k + ln_r_hi / ln2_lo


def rat_xlog2x_interval(q: Fraction) -> tuple[Fraction, Fraction]:
    """Return exact rational (lo, hi) with lo <= q log2(q) <= hi for q >= 0."""
    if q == 0:
        return Fraction(0), Fraction(0)
    l_lo, l_hi = rat_log2_interval(q)
    return q * l_lo, q * l_hi


def rat_exp_neg1_interval(terms: int = 24) -> tuple[Fraction, Fraction]:
    """Return exact rational (lo, hi) with lo <= 1/e <= hi via alternating series."""
    # e^{-1} = sum_{j=0}^\infty (-1)^j / j!
    s = Fraction(0)
    fact = 1
    for j in range(2 * terms):
        if j > 0:
            fact *= j
        s += Fraction((-1) ** j, fact)
    # 2*terms terms ends at odd index 2*terms - 1 (negative), so s < 1/e < s + 1/(2*terms)!
    next_fact = fact * (2 * terms)
    return s, s + Fraction(1, next_fact)


# ---------------------------------------------------------------------------
# Part A: Exact rational 3-message protocol (1 -> 2 -> 1)
# ---------------------------------------------------------------------------

P_RAT = [[Fraction(4, 25), Fraction(9, 25)],
         [Fraction(8, 25), Fraction(4, 25)]]
LAM_RAT = (Fraction(3), Fraction(3))


def part_A_exact():
    """Exact rational 6-leaf split tree (all coordinates on the 1/800 grid)."""
    # Round 1 (Terminal 1): split t0 = 1/2 into t1_L = 105/800, t1_R = 683/800
    t0 = Fraction(1, 2)
    t1_vals = [Fraction(105, 800), Fraction(683, 800)]
    w1_vals = [(t1_vals[1] - t0) / (t1_vals[1] - t1_vals[0]),
               (t0 - t1_vals[0]) / (t1_vals[1] - t1_vals[0])]
    assert sum(w1_vals) == 1
    assert w1_vals[0] * t1_vals[0] + w1_vals[1] * t1_vals[1] == t0

    # Round 2 (Terminal 2): split s0 = 1/2 at each branch
    # Branch 0 (t1 = 105/800): s in {51/800, 688/800}
    # Branch 1 (t1 = 683/800): s in {124/800, 754/800}
    s0 = Fraction(1, 2)
    s2_branches = [
        [Fraction(51, 800), Fraction(688, 800)],
        [Fraction(124, 800), Fraction(754, 800)],
    ]

    # Round 3 (Terminal 1): split t1 at each (m1, m2) branch
    # (0, 0) [t1=105/800, s2=51/800]:  split into {44/800, 645/800}
    # (0, 1) [t1=105/800, s2=688/800]: no split (keep 105/800)
    # (1, 0) [t1=683/800, s2=124/800]: no split (keep 683/800)
    # (1, 1) [t1=683/800, s2=754/800]: split into {141/800, 750/800}
    t3_branches = {
        (0, 0): [Fraction(44, 800), Fraction(645, 800)],
        (0, 1): [Fraction(105, 800)],
        (1, 0): [Fraction(683, 800)],
        (1, 1): [Fraction(141, 800), Fraction(750, 800)],
    }

    leaves = []  # list of (m1, m2, m3, w, t, s)
    # Also construct exact stochastic kernels K1(m1|x), K2(m2|y,m1), K3(m3|x,m1,m2)
    K1 = {}
    for m1 in (0, 1):
        a1 = [t1_vals[m1], 1 - t1_vals[m1]]
        a0 = [t0, 1 - t0]
        for x in (0, 1):
            K1[(m1, x)] = w1_vals[m1] * a1[x] / a0[x]
    for x in (0, 1):
        assert K1[(0, x)] >= 0 and K1[(1, x)] >= 0
        assert K1[(0, x)] + K1[(1, x)] == 1

    K2 = {}
    K3 = {}
    for m1 in (0, 1):
        sL, sR = s2_branches[m1]
        w2_vals = [(sR - s0) / (sR - sL), (s0 - sL) / (sR - sL)]
        assert sum(w2_vals) == 1
        assert w2_vals[0] * sL + w2_vals[1] * sR == s0
        for m2 in (0, 1):
            s2 = s2_branches[m1][m2]
            b2 = [s2, 1 - s2]
            b0 = [s0, 1 - s0]
            for y in (0, 1):
                K2[(m2, y, m1)] = w2_vals[m2] * b2[y] / b0[y]
        for y in (0, 1):
            assert K2[(0, y, m1)] >= 0 and K2[(1, y, m1)] >= 0
            assert K2[(0, y, m1)] + K2[(1, y, m1)] == 1

        for m2 in (0, 1):
            t1 = t1_vals[m1]
            a1 = [t1, 1 - t1]
            s2 = s2_branches[m1][m2]
            t3_list = t3_branches[(m1, m2)]
            if len(t3_list) == 1:
                w3_vals = [Fraction(1)]
            else:
                uL, uR = t3_list
                w3_vals = [(uR - t1) / (uR - uL), (t1 - uL) / (uR - uL)]
                assert sum(w3_vals) == 1
                assert w3_vals[0] * uL + w3_vals[1] * uR == t1
            for m3, t3 in enumerate(t3_list):
                a3 = [t3, 1 - t3]
                for x in (0, 1):
                    K3[(m3, x, m1, m2)] = w3_vals[m3] * a3[x] / a1[x]
                w_leaf = w1_vals[m1] * w2_vals[m2] * w3_vals[m3]
                leaves.append((m1, m2, m3, w_leaf, t3, s2))
            for x in (0, 1):
                assert all(K3[(m3, x, m1, m2)] >= 0 for m3 in range(len(t3_list)))
                assert sum(K3[(m3, x, m1, m2)] for m3 in range(len(t3_list))) == 1

    assert sum(lf[3] for lf in leaves) == 1

    # Verify exact joint distribution P(x, y, m1, m2, m3) = P(x, y) K1 K2 K3
    # equals 4 * w_leaf * P(x, y) * a3_x * b2_y at every leaf!
    marg_xy = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    D1_exact = Fraction(0)
    D2_exact = Fraction(0)
    H_resid_lo = Fraction(0)
    H_resid_hi = Fraction(0)

    for (m1, m2, m3, w, t, s) in leaves:
        a = [t, 1 - t]
        b = [s, 1 - s]
        J = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        for x in (0, 1):
            for y in (0, 1):
                p_from_kernels = P_RAT[x][y] * K1[(m1, x)] * K2[(m2, y, m1)] * K3[(m3, x, m1, m2)]
                p_from_tree = 4 * w * P_RAT[x][y] * a[x] * b[y]
                assert p_from_kernels == p_from_tree
                J[x][y] = p_from_kernels
                marg_xy[x][y] += p_from_kernels
        # Exact Hamming distortions at leaf
        D1_exact += min(J[0][0], J[1][0]) + min(J[0][1], J[1][1])
        D2_exact += min(J[0][0], J[0][1]) + min(J[1][0], J[1][1])
        # Leaf residual entropy contribution:
        # -2 sum J_xy log2 J_xy + sum col_y log2 col_y + sum row_x log2 row_x
        col = [J[0][0] + J[1][0], J[0][1] + J[1][1]]
        row = [J[0][0] + J[0][1], J[1][0] + J[1][1]]
        for x in (0, 1):
            for y in (0, 1):
                lo, hi = rat_xlog2x_interval(J[x][y])
                H_resid_lo += -2 * hi
                H_resid_hi += -2 * lo
        for c in col:
            lo, hi = rat_xlog2x_interval(c)
            H_resid_lo += lo
            H_resid_hi += hi
        for r in row:
            lo, hi = rat_xlog2x_interval(r)
            H_resid_lo += lo
            H_resid_hi += hi

    assert marg_xy == P_RAT

    # Exact certified interval for C_P = H(X|Y) + H(Y|X)
    colP = [P_RAT[0][0] + P_RAT[1][0], P_RAT[0][1] + P_RAT[1][1]]
    rowP = [P_RAT[0][0] + P_RAT[0][1], P_RAT[1][0] + P_RAT[1][1]]
    CP_lo = Fraction(0)
    CP_hi = Fraction(0)
    for x in (0, 1):
        for y in (0, 1):
            lo, hi = rat_xlog2x_interval(P_RAT[x][y])
            CP_lo += -2 * hi
            CP_hi += -2 * lo
    for c in colP:
        lo, hi = rat_xlog2x_interval(c)
        CP_lo += lo
        CP_hi += hi
    for r in rowP:
        lo, hi = rat_xlog2x_interval(r)
        CP_lo += lo
        CP_hi += hi

    # Rate R = C_P - (H(X|Y,T) + H(Y|X,T))
    R_lo = CP_lo - H_resid_hi
    R_hi = CP_hi - H_resid_lo
    Phi3_lo = R_lo + LAM_RAT[0] * D1_exact + LAM_RAT[1] * D2_exact
    Phi3_hi = R_hi + LAM_RAT[0] * D1_exact + LAM_RAT[1] * D2_exact

    return {
        "leaves": leaves,
        "CP": (CP_lo, CP_hi),
        "R": (R_lo, R_hi),
        "D1": D1_exact,
        "D2": D2_exact,
        "Phi3": (Phi3_lo, Phi3_hi),
    }


# ---------------------------------------------------------------------------
# Part B: Outward-rounded IEEE-754 interval arithmetic (no libm log2 trust!)
# ---------------------------------------------------------------------------

def down(x):
    return np.nextafter(x, -np.inf)

def up(x):
    return np.nextafter(x, np.inf)

def iv_add(a_lo, a_hi, b_lo, b_hi):
    return down(a_lo + b_lo), up(a_hi + b_hi)

def iv_sub(a_lo, a_hi, b_lo, b_hi):
    return down(a_lo - b_hi), up(a_hi - b_lo)

def iv_mul_nonneg(a_lo, a_hi, b_lo, b_hi):
    """Outward interval product assuming a_lo >= 0 and b_lo >= 0."""
    return np.maximum(0.0, down(a_lo * b_lo)), up(a_hi * b_hi)

def iv_mul_scalar_vec(s, x_lo, x_hi):
    """Outward interval product of an array/scalar s (any sign) with [x_lo, x_hi]."""
    p1 = s * x_lo
    p2 = s * x_hi
    return down(np.minimum(p1, p2)), up(np.maximum(p1, p2))

def iv_div_pos(a_lo, a_hi, b_lo, b_hi):
    """Outward interval quotient assuming a_lo >= 0 and b_lo > 0."""
    return np.maximum(0.0, down(a_lo / b_hi)), up(a_hi / b_lo)


# Precompute exact rational -> outward float64 enclosures for 1/ln(2), 1/e, 1/(e ln 2)
_LN2_LO_RAT, _LN2_HI_RAT = _LN2_INT
_INV_LN2_LO = math.nextafter(float(Fraction(1) / _LN2_HI_RAT), -math.inf)
_INV_LN2_HI = math.nextafter(float(Fraction(1) / _LN2_LO_RAT), math.inf)
_INV_E_LO_RAT, _INV_E_HI_RAT = rat_exp_neg1_interval()
_INV_E_LO = math.nextafter(float(_INV_E_LO_RAT), -math.inf)
_INV_E_HI = math.nextafter(float(_INV_E_HI_RAT), math.inf)
_MAX_NEG_XLOG2X_HI = math.nextafter(float(_INV_E_HI_RAT / _LN2_LO_RAT), math.inf)

# Exact rational -> outward float64 enclosures for P_xy
P_LO = [[math.nextafter(float(P_RAT[x][y]), -math.inf) for y in range(2)] for x in range(2)]
P_HI = [[math.nextafter(float(P_RAT[x][y]), math.inf) for y in range(2)] for x in range(2)]


def iv_log2_point(z):
    """Outward-rounded interval [lo, hi] enclosing log2(z) for array z > 0.
    Uses ONLY bit-exact np.frexp and a certified 10-term atanh series with
    explicit remainder bound (zero reliance on libm log/log2!)."""
    # frexp returns m in [0.5, 1) and int e such that z == m * 2^e EXACTLY.
    m, e = np.frexp(z)
    r = 2.0 * m        # exact (exponent shift), r in [1, 2)
    k = (e - 1).astype(np.float64)  # exact integer in [-1074, 1023]
    # u = (r - 1) / (r + 1) in [0, 1/3)
    num_lo, num_hi = np.maximum(0.0, down(r - 1.0)), up(r - 1.0)
    den_lo, den_hi = down(r + 1.0), up(r + 1.0)
    u_lo, u_hi = iv_div_pos(num_lo, num_hi, den_lo, den_hi)
    u2_lo, u2_hi = iv_mul_nonneg(u_lo, u_hi, u_lo, u_hi)

    # ln(r) = 2 * sum_{j=0}^{9} u^(2j+1)/(2j+1) + R_10
    # Remainder 0 <= R_10 <= 2 * u^21 / (21 * (1 - u^2))
    # Since u <= 1/3, 2 * (1/3)^21 / (21 * 8/9) < 1.02e-11; compute exact per-entry bound!
    s_lo = np.zeros_like(z)
    s_hi = np.zeros_like(z)
    p_lo, p_hi = u_lo, u_hi
    for j in range(10):
        c_lo = math.nextafter(2.0 / (2 * j + 1), -math.inf)
        c_hi = math.nextafter(2.0 / (2 * j + 1), math.inf)
        t_lo, t_hi = iv_mul_nonneg(p_lo, p_hi, c_lo, c_hi)
        s_lo, s_hi = iv_add(s_lo, s_hi, t_lo, t_hi)
        p_lo, p_hi = iv_mul_nonneg(p_lo, p_hi, u2_lo, u2_hi)
    # p_hi now bounds u^21 from above; bound remainder above:
    one_minus_u2_lo = np.maximum(0.5, down(1.0 - u2_hi))
    rem_c_hi = math.nextafter(2.0 / 21.0, math.inf)
    rem_num_hi = up(rem_c_hi * p_hi)
    rem_hi = up(rem_num_hi / one_minus_u2_lo)
    ln_r_lo = np.maximum(0.0, s_lo)
    ln_r_hi = up(s_hi + rem_hi)

    # log2(r) = ln(r) * (1/ln 2)
    lg_r_lo, lg_r_hi = iv_mul_nonneg(ln_r_lo, ln_r_hi, _INV_LN2_LO, _INV_LN2_HI)
    return down(k + lg_r_lo), up(k + lg_r_hi)


def iv_xlog2x_point(z):
    """Outward-rounded interval [lo, hi] enclosing z log2(z) for array z >= 0."""
    out_lo = np.zeros_like(z)
    out_hi = np.zeros_like(z)
    mask = z > 0.0
    if np.any(mask):
        zm = z[mask]
        lg_lo, lg_hi = iv_log2_point(zm)
        # zm > 0, lg may have either sign
        out_lo[mask] = down(zm * lg_lo)
        out_hi[mask] = up(zm * lg_hi)
    return out_lo, out_hi


def phi_up_certified(lo, hi):
    """Certified upper bound on max_{z in [lo, hi]} (-z log2 z), for 0 <= lo <= hi."""
    # -z log2 z is strictly increasing on [0, 1/e] and strictly decreasing on [1/e, inf),
    # with global max 1/(e ln 2) at z = 1/e.
    xl_lo_lo, _ = iv_xlog2x_point(lo)
    xl_hi_lo, _ = iv_xlog2x_point(hi)
    end_max = np.maximum(-xl_lo_lo, -xl_hi_lo)
    # If [lo, hi] could contain 1/e (i.e., lo <= INV_E_HI and hi >= INV_E_LO), use global max
    contains_peak = (lo <= _INV_E_HI) & (hi >= _INV_E_LO)
    return np.where(contains_peak, _MAX_NEG_XLOG2X_HI, end_max)


def psi_up_certified(lo, hi):
    """Certified upper bound on max_{z in [lo, hi]} (z log2 z), for 0 <= lo <= hi."""
    # z log2 z is convex on [0, inf), so max over [lo, hi] is attained at an endpoint.
    _, xl_lo_hi = iv_xlog2x_point(lo)
    _, xl_hi_hi = iv_xlog2x_point(hi)
    return np.maximum(xl_lo_hi, xl_hi_hi)


def F_upper_certified(t0, t1, s0, s1):
    """Certified outward-rounded upper bound on F_{(3,3)}(t, s) over [t0, t1] x [s0, s1]."""
    alo = [t0, np.maximum(0.0, down(1.0 - t1))]
    ahi = [t1, np.minimum(1.0, up(1.0 - t0))]
    blo = [s0, np.maximum(0.0, down(1.0 - s1))]
    bhi = [s1, np.minimum(1.0, up(1.0 - s0))]

    ulo = [[None, None], [None, None]]
    uhi = [[None, None], [None, None]]
    for x in range(2):
        for y in range(2):
            ab_lo, ab_hi = iv_mul_nonneg(alo[x], ahi[x], blo[y], bhi[y])
            ulo[x][y], uhi[x][y] = iv_mul_nonneg(P_LO[x][y], P_HI[x][y], ab_lo, ab_hi)

    # B_up = 2 sum phi_up(u_xy) + sum psi_up(col_y) + sum psi_up(row_x)
    Bup = np.zeros_like(t0)
    for x in range(2):
        for y in range(2):
            p_up = phi_up_certified(ulo[x][y], uhi[x][y])
            Bup = up(Bup + up(2.0 * p_up))

    # col_y = b_y * (P_{0y} t + P_{1y} (1 - t))
    # Affine in t, so extrema on [t0, t1] occur at corners t0, t1!
    for y in range(2):
        # At t = t0:
        c0_lo = np.maximum(0.0, down(down(P_LO[0][y] * t0) + down(P_LO[1][y] * np.maximum(0.0, down(1.0 - t0)))))
        c0_hi = up(up(P_HI[0][y] * t0) + up(P_HI[1][y] * up(1.0 - t0)))
        # At t = t1:
        c1_lo = np.maximum(0.0, down(down(P_LO[0][y] * t1) + down(P_LO[1][y] * np.maximum(0.0, down(1.0 - t1)))))
        c1_hi = up(up(P_HI[0][y] * t1) + up(P_HI[1][y] * up(1.0 - t1)))
        m_lo = np.minimum(c0_lo, c1_lo)
        m_hi = np.maximum(c0_hi, c1_hi)
        col_lo, col_hi = iv_mul_nonneg(blo[y], bhi[y], m_lo, m_hi)
        Bup = up(Bup + psi_up_certified(col_lo, col_hi))

    # row_x = a_x * (P_{x0} s + P_{x1} (1 - s))
    for x in range(2):
        r0_lo = np.maximum(0.0, down(down(P_LO[x][0] * s0) + down(P_LO[x][1] * np.maximum(0.0, down(1.0 - s0)))))
        r0_hi = up(up(P_HI[x][0] * s0) + up(P_HI[x][1] * up(1.0 - s0)))
        r1_lo = np.maximum(0.0, down(down(P_LO[x][0] * s1) + down(P_LO[x][1] * np.maximum(0.0, down(1.0 - s1)))))
        r1_hi = up(up(P_HI[x][0] * s1) + up(P_HI[x][1] * up(1.0 - s1)))
        m_lo = np.minimum(r0_lo, r1_lo)
        m_hi = np.maximum(r0_hi, r1_hi)
        row_lo, row_hi = iv_mul_nonneg(alo[x], ahi[x], m_lo, m_hi)
        Bup = up(Bup + psi_up_certified(row_lo, row_hi))

    # Lower bounds on L1 and L2
    L1_lo = down(np.minimum(ulo[0][0], ulo[1][0]) + np.minimum(ulo[0][1], ulo[1][1]))
    L2_lo = down(np.minimum(ulo[0][0], ulo[0][1]) + np.minimum(ulo[1][0], ulo[1][1]))
    pen_lo = down(down(3.0 * L1_lo) + down(3.0 * L2_lo))
    return up(Bup - pen_lo)


# Heuristic slope generator (untrusted; soundness depends ONLY on certified check!)
def _F_float(t, s):
    P = np.array([[4, 9], [8, 4]], float) / 25.0
    xl = lambda z: np.where(z > 0, z * np.log2(np.where(z > 0, z, 1.0)), 0.0)
    a = [t, 1.0 - t]; b = [s, 1.0 - s]
    u = [[P[x, y] * a[x] * b[y] for y in range(2)] for x in range(2)]
    col = [u[0][y] + u[1][y] for y in range(2)]
    row = [u[x][0] + u[x][1] for x in range(2)]
    B = -2 * sum(xl(u[x][y]) for x in range(2) for y in range(2)) \
        + sum(xl(c) for c in col) + sum(xl(r) for r in row)
    L1 = sum(np.minimum(u[0][y], u[1][y]) for y in range(2))
    L2 = sum(np.minimum(u[x][0], u[x][1]) for x in range(2))
    return B - 3.0 * L1 - 3.0 * L2


def _hull_idx(xs, ys):
    H = []
    for i in range(len(xs)):
        while len(H) >= 2:
            i1, i2 = H[-2], H[-1]
            if (ys[i2] - ys[i1]) * (xs[i] - xs[i1]) <= (ys[i] - ys[i1]) * (xs[i2] - xs[i1]):
                H.pop()
            else:
                break
        H.append(i)
    return H


def _env(xs, ys):
    H = _hull_idx(xs, ys)
    return np.interp(xs, xs[H], ys[H])


def _slope_at_half(xs, ys):
    H = _hull_idx(xs, ys)
    hx = xs[H]
    k = np.searchsorted(hx, 0.5)
    if k < len(hx) and abs(hx[k] - 0.5) < 1e-15:
        kl, kr = max(k - 1, 0), min(k + 1, len(hx) - 1)
        return (ys[H[kr]] - ys[H[kl]]) / (hx[kr] - hx[kl]) if kr > kl else 0.0
    iL, iR = H[k - 1], H[k]
    return (ys[iR] - ys[iL]) / (xs[iR] - xs[iL])


def certify_two_message(order: str, c_target: float, Na: int = 2048, Nfine: int = 4001, maxdepth: int = 44):
    """Rigorous outward-rounded certification that G_order^(2)(1/2, 1/2) <= c_target.
    Note: Na is a power of 2 so all initial and bisected grid endpoints are EXACT dyadic float64s!"""
    assert (Na & (Na - 1)) == 0, "Na must be a power of 2 for exact dyadic partition"
    swap = (order == "21")
    Fx = (lambda o, i: _F_float(i, o)) if swap else _F_float
    Fup = (lambda o0, o1, i0, i1: F_upper_certified(i0, i1, o0, o1)) if swap else F_upper_certified

    # Heuristic dual slopes (float64 numbers; treated as exact real constants in certificate)
    xs = np.linspace(0.0, 1.0, Nfine)
    og = np.linspace(0.0, 1.0, 2001)
    g = np.array([_env(xs, Fx(o, xs))[(Nfine - 1) // 2] for o in og])
    m = float(_slope_at_half(og, g))

    edges = np.arange(Na + 1, dtype=np.float64) / float(Na)  # exact dyadic partition of [0, 1]
    assert edges[0] == 0.0 and edges[-1] == 1.0
    mids = 0.5 * (edges[:-1] + edges[1:])
    mp = np.array([float(_slope_at_half(xs, Fx(o, xs))) for o in mids], dtype=np.float64)

    o0 = edges[:-1].copy()
    o1 = edges[1:].copy()
    i0 = np.zeros(Na, dtype=np.float64)
    i1 = np.ones(Na, dtype=np.float64)
    sl = mp.copy()

    nboxes = 0
    for depth in range(maxdepth + 1):
        # Upper bound on -sl*(i - 0.5) - m*(o - 0.5) over [o0, o1] x [i0, i1]
        # Note: o0, o1, i0, i1, 0.5 are exact dyadic floats, so subtraction by 0.5 is exact;
        # we still apply outward rounding defensively.
        _, lin_i_hi = iv_mul_scalar_vec(-sl, down(i0 - 0.5), up(i1 - 0.5))
        _, lin_o_hi = iv_mul_scalar_vec(-m, down(o0 - 0.5), up(o1 - 0.5))
        ub = up(Fup(o0, o1, i0, i1) + up(lin_i_hi + lin_o_hi))
        bad = ub > c_target
        nboxes += len(o0)
        if not np.any(bad):
            return True, nboxes, m, depth
        o0, o1, i0, i1, sl = o0[bad], o1[bad], i0[bad], i1[bad], sl[bad]
        if depth == maxdepth:
            return False, nboxes, (o0[:5], i0[:5], ub[bad][:5]), depth
        # Exact dyadic bisection along the longer side (guaranteed zero gap between children!)
        wo = o1 - o0
        wi = i1 - i0
        so = wo >= wi
        om = 0.5 * (o0 + o1)
        im = 0.5 * (i0 + i1)
        o0 = np.concatenate([o0, np.where(so, om, o0)])
        o1 = np.concatenate([np.where(so, om, o1), o1])
        i0 = np.concatenate([i0, np.where(so, i0, im)])
        i1 = np.concatenate([np.where(so, i1, im), i1])
        sl = np.concatenate([sl, sl])
    return False, nboxes, None, maxdepth


def main():
    resA = part_A_exact()
    CP_lo, CP_hi = resA["CP"]
    R_lo, R_hi = resA["R"]
    D1 = resA["D1"]
    D2 = resA["D2"]
    Phi3_lo, Phi3_hi = resA["Phi3"]

    print("=== Part A: Exact Rational 3-Message Protocol (1 -> 2 -> 1) ===")
    print(f"C_P in [{float(CP_lo):.12f}, {float(CP_hi):.12f}]")
    print(f"Exact D1 = {D1} = {float(D1):.12f}")
    print(f"Exact D2 = {D2} = {float(D2):.12f}")
    print(f"R^(3) in [{float(R_lo):.12f}, {float(R_hi):.12f}]")
    print(f"Phi_1^(3)(3,3) in [{float(Phi3_lo):.12f}, {float(Phi3_hi):.12f}]")
    print("Leaves (m1, m2, m3, w, t, s):")
    for lf in resA["leaves"]:
        print(f"  ({lf[0]},{lf[1]},{lf[2]}): w={lf[3]} ({float(lf[3]):.9f}), t={lf[4]} ({float(lf[4]):.6f}), s={lf[5]} ({float(lf[5]):.6f})")

    # Choose a clean exact dyadic target c_target for G^(2)(1/2, 1/2) <= c_target!
    # Target Phi^(2) >= 1.5134 => c = (C_P - 1.5134)/4 ~ 0.0735688...
    # Pick exact dyadic c_target = 150669 / 2^21 = 0.07184... wait, let's pick ~ 0.07356:
    # 0.07356 * 2^20 = 77133.25 -> c_target = 77136 / 2^20 = 0.0735626220703125
    c_target_rat = Fraction(77136, 2**20)
    c_target = float(c_target_rat)
    assert Fraction(c_target) == c_target_rat  # exact dyadic float64!

    Phi2_lo_rat = CP_lo - 4 * c_target_rat
    print("\n=== Part B: Outward-Rounded Certified 2-Message Converse ===")
    print(f"Target exact dyadic c = {c_target_rat} = {c_target:.16f}")
    print(f"Implied certified lower bound Phi^(2)(3,3) >= {float(Phi2_lo_rat):.12f}")

    ok_all = True
    for order in ("12", "21"):
        ok, nb, info, depth = certify_two_message(order, c_target)
        print(f"  Order {order}: {'CERTIFIED' if ok else 'FAILED'}  boxes={nb}  max_depth={depth}  outer_slope={info}")
        ok_all &= ok

    assert ok_all, "2-message certification failed!"
    gap_lo = Phi2_lo_rat - Phi3_hi
    print(f"\n=== Certified Separation ===")
    print(f"Phi_1^(3)(3,3) <= {float(Phi3_hi):.12f}")
    print(f"min(Phi_1^(2), Phi_2^(2)) >= {float(Phi2_lo_rat):.12f}")
    print(f"Certified penalized gap >= {float(gap_lo):.12f} bits")

    # Constrained form at D* = (D1, D2) and at clean rational D_clean = (941/10000, 945/10000)
    D_clean = (Fraction(941, 10000), Fraction(945, 10000))
    assert D1 <= D_clean[0] and D2 <= D_clean[1]
    R2_at_clean_lo = Phi2_lo_rat - 3 * (D_clean[0] + D_clean[1])
    R2_at_exact_lo = Phi2_lo_rat - 3 * (D1 + D2)
    print(f"At D* = (0.0941, 0.0945):")
    print(f"  R_sum^(3)(D*) <= {float(R_hi):.12f}")
    print(f"  R_sum^(2)(D*) >= {float(R2_at_clean_lo):.12f}")
    print(f"  Certified rate gap at D* >= {float(R2_at_clean_lo - R_hi):.12f} bits")
    print(f"At exact (D1, D2) of 3-message tree:")
    print(f"  R_sum^(2)(D1, D2) >= {float(R2_at_exact_lo):.12f}")
    print(f"  Certified rate gap >= {float(R2_at_exact_lo - R_hi):.12f} bits")


if __name__ == "__main__":
    main()
