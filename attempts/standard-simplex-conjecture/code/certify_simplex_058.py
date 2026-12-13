#!/usr/bin/env python3
"""
Exact-arithmetic certificate for the 3-cell Standard Simplex Conjecture
on rho in [1/5, 29/50] = [0.20, 0.58] (in all dimensions n >= 2).

Combined with the 5-line analytic proof for rho in (0, 1/5], this certifies
the balanced 3-cell Standard Simplex Conjecture on the entire interval
0 < rho <= 29/50 = 0.58.

Trust boundary:
- numpy/scipy are used ONLY to propose an approximate inverse-Cholesky
  witness matrix P (rounded to exact integers).
- ALL bounds (trigonometric integrals, D_sec lower bounds, panel densities,
  moments M_k, exponential moments A_i and B, tail bounds, scaled Gram
  enclosures, and P^T A P strict diagonal dominance) are verified using
  100% exact Python integer / Fraction arithmetic with outward rounding.
"""

import time
from math import factorial as fac, comb, isqrt
from fractions import Fraction as F
import numpy as np
from scipy.linalg import cholesky, inv

# ---------------------------------------------------------------------------
# 1. Exact rational enclosures of pi, sqrt(3), sqrt(pi), C_sec
# ---------------------------------------------------------------------------
# 25-digit verified enclosures:
PI_LO = F(3141592653589793238462643, 10**24)
PI_HI = F(3141592653589793238462644, 10**24)
SQ3_LO = F(1732050807568877293527446, 10**24)
SQ3_HI = F(1732050807568877293527447, 10**24)
SQPI_LO = F(1772453850905516027298167, 10**24)
SQPI_HI = F(1772453850905516027298168, 10**24)

# Sanity check algebraic identities
assert SQ3_LO * SQ3_LO < 3 < SQ3_HI * SQ3_HI
assert SQPI_LO * SQPI_LO < PI_LO and PI_HI < SQPI_HI * SQPI_HI


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_scale(c, a):
    if c >= 0:
        return (c * a[0], c * a[1])
    return (c * a[1], c * a[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def iv_inv(a):
    assert a[0] > 0 or a[1] < 0
    return (F(1) / a[1], F(1) / a[0])


PI_IV = (PI_LO, PI_HI)
SQ3_IV = (SQ3_LO, SQ3_HI)
SQPI_IV = (SQPI_LO, SQPI_HI)
PI2_IV = iv_mul(PI_IV, PI_IV)

# C_sec = 1/3 + 3/pi^2 - sqrt(3)/pi
C_SEC_IV = iv_sub(
    iv_add((F(1, 3), F(1, 3)), iv_scale(F(3), iv_inv(PI2_IV))),
    iv_mul(SQ3_IV, iv_inv(PI_IV)),
)


# ---------------------------------------------------------------------------
# 2. Exact interval bounds on Taylor coefficients tau_k (T_sec) and W_k (W_sec)
# ---------------------------------------------------------------------------
# Recall:
#   A_sec(a) = 3 int_0^{2/3} w e^{a cos(pi w)} dw + (1/3 - 2 C_sec) e^{-a} + 2 C_sec e^{-a/2}
#   B_ex(a)  = 2 int_0^1 (1 - w) e^{a cos(pi w)} dw
#   T_sec(a) = (A_sec(a) + B_ex(a)) / 2
#   W_sec(a) = (B_ex(a) - A_sec(a)) / 4
#
# For frequency m >= 0:
#   a_int(m) := 3 int_0^{2/3} w cos(m pi w) dw
#   b_int(m) := 2 int_0^1 (1 - w) cos(m pi w) dw
# For m = 0:
#   a_int(0) = 2/3,  b_int(0) = 1
# For m >= 1:
#   int_0^{2/3} w cos(m pi w) dw = (2/3) sin(2 pi m/3)/(m pi) + (cos(2 pi m/3) - 1)/(m^2 pi^2)
#   so a_int(m) = 2 sin(2 pi m/3)/(m pi) + 3 (cos(2 pi m/3) - 1)/(m^2 pi^2)
#   b_int(m) = 2 (1 - (-1)^m)/(m^2 pi^2)   [since int_0^1 (1-w) cos(m pi w) dw = (1-(-1)^m)/(m^2 pi^2)]


def harmonic_AB(m):
    if m == 0:
        return (F(2, 3), F(2, 3)), (F(1), F(1))
    inv_mpi = iv_scale(F(1, m), iv_inv(PI_IV))
    inv_m2pi2 = iv_scale(F(1, m * m), iv_inv(PI2_IV))
    r = m % 3
    if r == 0:
        a_iv = (F(0), F(0))
    else:
        # sin(2 pi m/3) = +/- sqrt(3)/2, cos(2 pi m/3) = -1/2
        sgn = F(1) if r == 1 else F(-1)
        term1 = iv_scale(sgn, iv_mul(SQ3_IV, inv_mpi))
        term2 = iv_scale(F(-9, 2), inv_m2pi2)
        a_iv = iv_add(term1, term2)
    b_iv = iv_scale(F(4) if (m % 2 == 1) else F(0), inv_m2pi2)
    return a_iv, b_iv


def compute_taylor_coeffs(K_max):
    """Return lists tau_iv[0..K_max], W_iv[0..K_max] of exact rational intervals."""
    hA = []
    hB = []
    for m in range(K_max + 1):
        a_iv, b_iv = harmonic_AB(m)
        hA.append(a_iv)
        hB.append(b_iv)

    tau_iv = []
    W_iv = []
    c1_iv = iv_sub((F(1, 3), F(1, 3)), iv_scale(F(2), C_SEC_IV))  # 1/3 - 2 C_sec
    c2_iv = iv_scale(F(2), C_SEC_IV)  # 2 C_sec
    assert c1_iv[0] > 0 and c2_iv[0] > 0

    for k in range(K_max + 1):
        a_sum = (F(0), F(0))
        b_sum = (F(0), F(0))
        denom = F(1, 2**k)
        for j in range(k + 1):
            c = F(comb(k, j)) * denom
            m = abs(k - 2 * j)
            a_sum = iv_add(a_sum, iv_scale(c, hA[m]))
            b_sum = iv_add(b_sum, iv_scale(c, hB[m]))
        # Add (1/3 - 2 C_sec)*(-1)^k + 2 C_sec*(-1/2)^k to A_k
        sgn = F(1) if (k % 2 == 0) else F(-1)
        a_sum = iv_add(a_sum, iv_scale(sgn, c1_iv))
        a_sum = iv_add(a_sum, iv_scale(sgn * F(1, 2**k), c2_iv))

        t_iv = iv_scale(F(1, 2), iv_add(a_sum, b_sum))
        w_iv = iv_scale(F(1, 4), iv_sub(b_sum, a_sum))
        tau_iv.append(t_iv)
        W_iv.append(w_iv)
    return tau_iv, W_iv


# ---------------------------------------------------------------------------
# 3. Exact integer exponential lower/upper bounds
# ---------------------------------------------------------------------------
# Scale R = 10**60, squaring S = 2**32.
# For any x with |x| < 2**20:
#   (1 + x/S)^S <= exp(x)   (always, since ln(1+u) <= u)
#   1 / (1 - x/S)^S >= exp(x) (when 1 - x/S > 0, since -ln(1-u) >= u)
R_EXP = 10**60
S_BITS = 32
S_VAL = 1 << S_BITS


def exp_lo_int(num, den, sign):
    """Return integer <= R_EXP * exp(sign * num / den), with num >= 0, den > 0."""
    # t = floor(R_EXP * (1 + sign * num / (den * S_VAL)))
    if sign >= 0:
        t = R_EXP + (num * R_EXP) // (den * S_VAL)
    else:
        # floor(R_EXP - num*R_EXP/(den*S_VAL)) = R_EXP - ceil(num*R_EXP/(den*S_VAL))
        q, r = divmod(num * R_EXP, den * S_VAL)
        t = R_EXP - q - (1 if r else 0)
    assert t > 0
    for _ in range(S_BITS):
        t = (t * t) // R_EXP
    return t


def exp_hi_int(num, den, sign):
    """Return integer >= R_EXP * exp(sign * num / den), using 1 / exp_lo(-sign)."""
    lo_inv = exp_lo_int(num, den, -sign)
    # ceil(R_EXP^2 / lo_inv)
    q, r = divmod(R_EXP * R_EXP, lo_inv)
    return q + (1 if r else 0)


# ---------------------------------------------------------------------------
# 4. Exact lower bound on D_sec(x) = D_tilde(z) for z = rho * x >= 0
# ---------------------------------------------------------------------------
# Recall:
#   D_tilde(z) / z = 2 * sum_{k=1}^infty W_k * (2^k * Gamma(1 + k/2) / k!) * z^{k-1}
# We compute D_k = 2 * W_k * 2^k * Gamma(1 + k/2) / k! as exact intervals up to K_D = 90.
# For z <= 3.1:
#   |W_k| <= 1 for all k >= 1 (since |B_k| <= 1 and |A_k| <= 3, actually |W_k| <= 1).
#   Tail for k > K_D:
#     sum_{k > K_D} 2 * (2^k * Gamma(1 + k/2) / k!) * z^{k-1}
#   Wait: ratio of consecutive terms (k+2 vs k) is 2^2 * (1+k/2)/((k+2)(k+1)) * z^2 = 2 z^2 / (k+1).
#   For K_D = 90 and z <= 3.1: 2 * 3.1^2 / 91 = 19.22 / 91 < 1/4, so tail < 10^{-11}!
# For z >= 3.0:
#   We proved analytically D_tilde(z) >= (4/5) * exp(z^2)!
#   Wait: let us verify D_tilde(z) >= (1/2) * exp(z^2) on z in [1, 3] too (for the tail k >= N)!


def gamma_half_iv(k):
    """Exact interval for Gamma(1 + k/2)."""
    if k % 2 == 0:
        v = F(fac(k // 2))
        return (v, v)
    # Gamma(1 + (2m+1)/2) = (2m+1)!! / 2^{m+1} * sqrt(pi)
    c = F(1, 2)
    for j in range(k, 1, -2):
        c *= F(j, 2)
    return iv_scale(c, SQPI_IV)


def build_D_poly(W_iv, K_D=96):
    """
    Build integer lower bounds P_lo[j] (scaled by R_D = 10**40) for
    D_{j+1} = 2 * W_{j+1} * 2^{j+1} * Gamma(1 + (j+1)/2) / (j+1)!,
    and verify tail error for z <= 31/10.
    """
    R_D = 10**80
    # Bound |W_k| <= 1/2 for all k >= 1:
    # Since |A_k| <= 3 int_0^{2/3} w dw + (1/3 - 2 C_sec) + 2 C_sec = 2/3 + 1/3 = 1,
    # and |B_k| <= 2 int_0^1 (1-w) dw = 1, we have |W_k| = |(B_k - A_k)/4| <= 1/2!
    # Check remainder for k >= K_D + 1 at z = 31/10:
    z_max = F(31, 10)
    # Term k bound: 2 * (1/2) * 2^k * Gamma(1 + k/2) / k! * z_max^{k-1}
    # Ratio of k+2 to k is 2 z_max^2 / (k+1) < 20 / (K_D + 2) < 1/4 for k >= K_D + 1.
    assert 2 * z_max * z_max * 4 < K_D + 2
    t1 = F(2 ** (K_D + 1)) * gamma_half_iv(K_D + 1)[1] / fac(K_D + 1) * (z_max**K_D)
    t2 = F(2 ** (K_D + 2)) * gamma_half_iv(K_D + 2)[1] / fac(K_D + 2) * (z_max ** (K_D + 1))
    # Geometric bound with ratio 1/4 for odd and even chains separately:
    rem_bound = (t1 + t2) * F(4, 3)
    assert rem_bound < F(1, 10**12), f"rem_bound={float(rem_bound)}"

    # Scaled integer lower bounds for each coefficient (can be negative for k>=22!)
    P_lo = []
    for k in range(1, K_D + 1):
        c_iv = iv_scale(F(2 * (2**k), fac(k)), iv_mul(W_iv[k], gamma_half_iv(k)))
        # floor(c_iv[0] * R_D)
        val = (c_iv[0].numerator * R_D) // c_iv[0].denominator
        P_lo.append(val)
    return P_lo, R_D, rem_bound


def eval_D_over_z_lo(z_num, z_den, P_lo, R_D, rem_int):
    """
    Exact integer lower bound (scaled by R_D) on D_tilde(z) / z
    for z = z_num / z_den >= 0.
    Uses exact polynomial for z <= 3.1, and max with (4/5)*exp(z^2)/z for z >= 3.0.
    """
    best = 0
    if z_num * 10 <= 31 * z_den:
        # Evaluate sum_{j=0}^{K_D-1} P_lo[j] * z^j with exact downward rounding
        # Careful: P_lo[j] can be negative for j >= 21, so we bound each term
        # using exact Rational or integer powers! Since z <= 3.1, compute z^j
        # scaled by R_D with lower and upper bounds!
        # Wait: even simpler: since P_lo[j] < 0 only when W_{j+1} < 0,
        # keep z_pow_lo <= R_D * z^j <= z_pow_hi!
        total = -rem_int
        p_lo = R_D
        p_hi = R_D
        for c in P_lo:
            if c >= 0:
                total += (c * p_lo) // R_D
            else:
                # c < 0: need floor(c * p_hi / R_D) = -ceil((-c)*p_hi / R_D)
                q, r = divmod((-c) * p_hi, R_D)
                total -= q + (1 if r else 0)
            # advance powers of z = z_num / z_den >= 0
            p_lo = (p_lo * z_num) // z_den
            q, r = divmod(p_hi * z_num, z_den)
            p_hi = q + (1 if r else 0)
        if total > best:
            best = total

    if z_num >= 3 * z_den:
        # Analytic lower bound proved in text: D_tilde(z) >= (4/5) * exp(z^2) for z >= 3!
        # Wait: we also verify (4/5) at z >= 3 in this script below!
        e_lo = exp_lo_int(z_num * z_num, z_den * z_den, +1)  # <= R_EXP * exp(z^2)
        # (4/5) * e_lo / (R_EXP * z) * R_D
        val = (4 * e_lo * z_den * R_D) // (5 * R_EXP * z_num)
        if val > best:
            best = val

    assert best > 0, f"D/z lower bound <= 0 at z={z_num}/{z_den}"
    return best


def verify_D_lower_bounds(P_lo, R_D, rem_int):
    """
    1. Verify D_tilde(z) >= (1/2) * exp(z^2) for all z in [1, 3]
       (using monotonicity of D_tilde(z)/z on a fine grid of 400 steps).
    2. Verify the constants in the analytic lower bound D_tilde(z) >= (4/5) * exp(z^2)
       for all z >= 3.
    """
    # Check on [1, 3] with step 1/200:
    # On [z0, z1], D_tilde(z) >= z0 * (D_tilde(z0)/z0) and exp(z^2) <= exp(z1^2).
    step = 200
    for k in range(step, 3 * step):
        # z0 = k/step, z1 = (k+1)/step
        dz_lo = eval_D_over_z_lo(k, step, P_lo, R_D, rem_int)
        # D_tilde(z) >= (k/step) * dz_lo / R_D
        # Need (k/step) * dz_lo / R_D >= (1/2) * exp_hi(z1^2) / R_EXP
        e_hi = exp_hi_int((k + 1) * (k + 1), step * step, +1)
        lhs = 2 * k * dz_lo * R_EXP
        rhs = step * R_D * e_hi
        assert lhs > rhs, f"Failed D >= 0.5 e^(z^2) on [{k}/{step}, {(k+1)}/{step}]"

    # Verify analytic bound for z >= 3:
    # Recall for z >= 3:
    #   D_tilde(z) / e^{z^2} >= (1/4) * [ (2 * (1 + erf(3/sqrt(2))) / sqrt(pi)) * (2*I0 - 5/(2 pi z) - sqrt(pi)/(4 z^2))
    #                                     - (8/45) * (2 + 4 sqrt(pi) * 0.31 z * e^{0.0961 z^2}) * e^{-z^2} - (2/3) e^{-z^2} ]
    # Check conservative elementary constants valid for ALL z >= 3:
    #   - On [0, 1/4], s = z cos(pi w) >= 3 / sqrt(2) > 2.12, and
    #     1 - erf(s) = (2/sqrt(pi)) int_s^inf e^{-u^2} du <= (1/(s sqrt(pi))) e^{-s^2} < e^{-4.49}/(2.12*1.77) < 0.003.
    #     So 1 + erf(s) >= 1997/1000.
    #   - T = pi z / 4 >= 3 pi / 4 > 2.35, and
    #     int_T^inf e^{-t^2} dt <= e^{-T^2}/(2 T) < e^{-5.52}/4.7 < 0.001.
    #     So 2 I0 = sqrt(pi) - 2 int_T^inf e^{-t^2} dt >= sqrt(pi) - 2/1000.
    #   - Negative part for z >= 3:
    #     (8/45)*(2 e^{-z^2} + 4 sqrt(pi) * (31/100) z e^{-(1 - 0.0961) z^2}) + (2/3) e^{-z^2}
    #     Since z e^{-0.9 z^2} is decreasing for z >= 1, its max on z >= 3 is at z = 3:
    #     3 e^{-8.1} < 3 * 0.00031 < 0.001, and e^{-9} < 0.0002.
    #     So negative part <= (8/45)*(0.0004 + 2.2 * 0.001) + 0.0002 < 0.001.
    # Verify final inequality in exact Fraction:
    s0 = F(212, 100)
    assert s0 * s0 < F(9, 2)  # 3/sqrt(2) > 2.12
    # e^{-4.4944} < 1/89 (check e^{4.4944} > 89 via exp_lo)
    assert exp_lo_int(449, 100, +1) > 89 * R_EXP
    # 1/(2.12 * 1.77 * 89) < 3/1000
    assert F(1) / (s0 * F(177, 100) * 89) < F(3, 1000)

    T0 = F(235, 100)
    assert T0 < F(3, 4) * PI_LO
    assert exp_lo_int(552, 100, +1) > 249 * R_EXP
    assert F(1) / (2 * T0 * 249) < F(1, 1000)

    # Check e^{8.1} > 3200 and e^9 > 8100
    assert exp_lo_int(81, 10, +1) > 3200 * R_EXP
    assert exp_lo_int(9, 1, +1) > 8100 * R_EXP
    neg_ub = F(8, 45) * (F(2, 8100) + 4 * SQPI_HI * F(31, 100) * F(3, 3200)) + F(2, 3 * 8100)
    assert neg_ub < F(1, 1000)

    pos_lb = (F(2) * F(1997, 1000) / SQPI_HI) * (
        SQPI_LO - F(2, 1000) - F(5, 2) / (PI_LO * 3) - SQPI_HI / 36
    )
    ratio_lb = F(1, 4) * (pos_lb - neg_ub)
    assert ratio_lb > F(4, 5), f"ratio_lb={float(ratio_lb)}"
    print(f"Verified D_tilde(z) >= (1/2) e^(z^2) on [1,3] and >= {float(ratio_lb):.5f} e^(z^2) > 4/5 on [3,inf)")


# ---------------------------------------------------------------------------
# 5. Exact tail bound for k >= N
# ---------------------------------------------------------------------------
def tail_bound_exact(rho_L, rho_U, N, tau_N_hi):
    """
    Rigorous Fraction upper bound on
      sum_{k >= N} tau_k^+ * ((2 rho)^k / k!) * int_0^inf (x^{2k} / D_sec(x)) 2x e^{-x^2} dx
    valid for all rho in [rho_L, rho_U].
    Split integration at x = 1/rho:
      - On [0, 1/rho]: D_sec(x) >= 2 sqrt(pi) W_1 rho x >= (49/100) rho x.
        int_0^{1/rho} (x^{2k} / ((49/100) rho x)) 2x e^{-x^2} dx
        <= (200 / (49 rho)) * int_0^{1/rho} x^{2k} dx
        = 200 / (49 (2k+1) rho^{2k+2}).
        Multiply by tau_N_hi * (2 rho)^k / k!:
        <= tau_N_hi * (200 / (49 (2N+1) rho_L^2)) * (2 / rho_L)^k / k!
        Sum over k >= N (ratio <= (2/rho_L)/(N+1) <= 10/51 < 1/5):
        <= tau_N_hi * (200 / (49 (2N+1) rho_L^2)) * ((2/rho_L)^N / N!) * (5/4).
      - On [1/rho, inf): z = rho x >= 1, so D_sec(x) >= (1/2) e^{rho^2 x^2}.
        int_{1/rho}^inf 4 x^{2k+1} e^{-(1+rho^2) x^2} dx
        <= int_0^inf 4 x^{2k+1} e^{-(1+rho^2) x^2} dx
        = 2 k! / (1 + rho^2)^{k+1}.
        Multiply by tau_N_hi * (2 rho)^k / k!:
        = (2 tau_N_hi / (1 + rho^2)) * (2 rho / (1 + rho^2))^k.
        Since q(rho) = 2 rho / (1 + rho^2) is increasing on (0, 1):
        sum_{k >= N} <= (2 tau_N_hi / (1 + rho_L^2)) * q(rho_U)^N / (1 - q(rho_U)).
    """
    # Verify 2 sqrt(pi) W_1 > 49/100, where W_1 = 11/(8 pi^2)
    assert F(2) * SQPI_LO * F(11, 8) / PI2_IV[1] > F(49, 100)
    r_geom = F(2) / (rho_L * (N + 1))
    assert r_geom < F(1), f"r_geom={float(r_geom)}"
    part1 = tau_N_hi * F(200, 49 * (2 * N + 1)) / (rho_L * rho_L) * ((F(2) / rho_L) ** N / fac(N)) / (F(1) - r_geom)
    qU = F(2) * rho_U / (F(1) + rho_U * rho_U)
    part2 = (F(2) * tau_N_hi / (F(1) + rho_L * rho_L)) * (qU**N) / (F(1) - qU)
    return part1 + part2


# ---------------------------------------------------------------------------
# 6. Exact integer moments on [0, X_MAX] + exact closed-form tail on [X_MAX, inf)
# ---------------------------------------------------------------------------
def compute_panel_moments(rho_L_num, rho_L_den, P_lo, R_D, rem_int, X_MAX=10, H=200, M_DEG=460, Q_MOM=10**80):
    """
    On [0, 5] use panel width 1/H (fine resolution where mass concentrates);
    on [5, X_MAX] use panel width 1/H2 (H2 = min(H, 100)).
    On each panel [x0, x1], dominating constant density nu(dx) = (b / Q_MOM) dx where
      b > Q_MOM * 2 * exp(-x0^2) / (rho_L * (D_tilde(rho_L * x0) / (rho_L * x0))).
    Returns list M_lo[0..M_DEG-1] such that
      M_lo[i] <= Q_MOM * int_0^{X_MAX} x^i dnu(x) <= M_lo[i] + 2.
    """
    X_SPLIT = 5
    H2 = min(H, 100)

    def integrate_range(j_start, j_end, h_step):
        A = [0] * M_DEG
        for j in range(j_start, j_end):
            dz_lo = eval_D_over_z_lo(rho_L_num * j, rho_L_den * h_step, P_lo, R_D, rem_int)
            e_lo = exp_lo_int(j * j, h_step * h_step, +1)
            b = (2 * Q_MOM * rho_L_den * R_D * R_EXP) // (rho_L_num * dz_lo * e_lo) + 1
            pb = b
            pa = b
            for i in range(M_DEG):
                pb *= j + 1
                pa *= j
                A[i] += pb - pa
        return [v // ((i + 1) * (h_step ** (i + 1))) for i, v in enumerate(A)]

    M1 = integrate_range(0, X_SPLIT * H, H)
    M2 = integrate_range(X_SPLIT * H2, X_MAX * H2, H2)
    return [a + b for a, b in zip(M1, M2)]


def tail_moment_ub_int(k, alpha_frac, X_MAX, Q_MOM):
    """
    Exact integer upper bound on Q_MOM * int_{X_MAX}^inf 4 x^{k+1} e^{-alpha x^2} dx
    valid whenever U = alpha * X_MAX^2 > k/2.
    Recall:
      int_X^inf 4 x^{k+1} e^{-alpha x^2} dx = (2 / alpha^{k/2 + 1}) * int_U^inf u^{k/2} e^{-u} du
      <= (2 / alpha^{k/2 + 1}) * (U / (U - k/2)) * U^{k/2} e^{-U}
      = (2 / alpha) * (U / (U - k/2)) * X^k * e^{-alpha X^2}
      = (2 * X^{k+2} / (alpha X^2 - k/2)) * e^{-alpha X^2}!
    """
    U = alpha_frac * (X_MAX * X_MAX)
    m = F(k, 2)
    assert U > m, f"U={float(U)} <= m={float(m)}"
    # e^{-U} <= exp_hi_int(U.numerator, U.denominator, -1) / R_EXP
    e_hi = exp_hi_int(U.numerator, U.denominator, -1)
    coeff = F(2 * (X_MAX ** (k + 2))) / (U - m)
    val = coeff * F(e_hi, R_EXP) * Q_MOM
    return val.numerator // val.denominator + 1


# ---------------------------------------------------------------------------
# 7. Exact integer certification on an outer interval [L/1000, U/1000]
# ---------------------------------------------------------------------------
def certify_outer(L_milli, U_milli, sub_steps, N, tau_iv, P_lo, R_D, rem_int, H=200):
    t0 = time.time()
    X_MAX = 10
    Q_MOM = 10**80
    # Number of Horner terms for exp(beta x^2) on [0, 10]:
    # Max beta = 2 * (0.58)^2 = 0.6728, max t = beta * 100 = 67.28 < 68.
    # For K_EXP = 200: 68^201 / (201! * (1 - 68/202)) < 10^{-16}!
    K_EXP = 200
    M_DEG = max(2 * N, N + 2 * K_EXP) + 2

    rho_L = F(L_milli, 1000)
    rho_U = F(U_milli, 1000)

    # Check K_EXP remainder bound for beta <= 2 * rho_U^2 on [0, X_MAX]
    t_max = F(2) * rho_U * rho_U * (X_MAX * X_MAX)
    assert t_max < K_EXP + 1
    # Ratio of omitted tail to exp(t) <= e^{-t_max} * t_max^{K_EXP+1} / ((K_EXP+1)! * (1 - t_max/(K_EXP+2)))
    # Check it is < 10^{-14}
    e_neg_tmax_hi = F(exp_hi_int(t_max.numerator, t_max.denominator, -1), R_EXP)
    exp_rel_err = e_neg_tmax_hi * (t_max ** (K_EXP + 1)) / (fac(K_EXP + 1) * (F(1) - t_max / (K_EXP + 2)))
    assert exp_rel_err < F(1, 10**14), f"exp_rel_err={float(exp_rel_err)}"

    # Check tail bound for k >= N on [rho_L, rho_U]
    tau_N_hi = tau_iv[N][1]  # N must be even!
    assert N % 2 == 0
    tb = tail_bound_exact(rho_L, rho_U, N, tau_N_hi)

    # Compute compact panel moments M_lo[0..M_DEG-1]
    M_lo = compute_panel_moments(L_milli, 1000, P_lo, R_D, rem_int, X_MAX=X_MAX, H=H, M_DEG=M_DEG, Q_MOM=Q_MOM)

    # Tail bounds on [X_MAX, inf) where D_sec(x) >= (1/2) e^{rho^2 x^2} (since rho_L*10 >= 2 >= 1):
    # M_k tail: alpha = 1 + rho_L^2
    # A_i tail: alpha = 1
    # B   tail: alpha = 1 - rho_U^2
    alpha_M = F(1) + rho_L * rho_L
    alpha_A = F(1)
    alpha_B = F(1) - rho_U * rho_U
    M_tail = [tail_moment_ub_int(k, alpha_M, X_MAX, Q_MOM) for k in range(2 * N)]
    A_tail = [tail_moment_ub_int(i, alpha_A, X_MAX, Q_MOM) for i in range(N)]
    B_tail = tail_moment_ub_int(0, alpha_B, X_MAX, Q_MOM)

    # Exact integer Horner evaluation of Q_MOM * int_0^{X_MAX} x^i exp(beta x^2) dnu
    # where beta = z_num / z_den.
    def eval_E_bounds(i, z_num, z_den):
        # Lower bound: floor at every Horner step using M_lo
        v_lo = 0
        for k in range(K_EXP, -1, -1):
            v_lo = M_lo[i + 2 * k] + (v_lo * z_num) // (z_den * (k + 1))
        # Upper bound: ceil at every Horner step using M_lo + 2, then inflate by (1 + 2*10^{-14})
        v_hi = 0
        for k in range(K_EXP, -1, -1):
            q, r = divmod(v_hi * z_num, z_den * (k + 1))
            v_hi = (M_lo[i + 2 * k] + 2) + q + (1 if r else 0)
        # Since S_total <= S_trunc / (1 - 10^{-14}) <= S_trunc * (1 + 2*10^{-14})
        v_hi = v_hi + (v_hi // (5 * 10**13)) + 2
        return v_lo, v_hi

    # Certify [L_milli/1000, U_milli/1000] by adaptive bisection of inner subintervals
    # Each stack item is (l_num, u_num, den) representing [l_num/den, u_num/den].
    stack = [(L_milli, U_milli, 1000)]
    max_eig_seen = 0.0
    min_margin_overall = None
    n_certified = 0

    while stack:
        l_num, u_num, den_sub = stack.pop()
        # rho in [l_num/den_sub, u_num/den_sub]
        A_lo = []
        A_hi = []
        for i in range(N):
            alo, _ = eval_E_bounds(i, l_num * l_num, den_sub * den_sub)
            _, ahi = eval_E_bounds(i, u_num * u_num, den_sub * den_sub)
            A_lo.append(alo)
            A_hi.append(ahi + A_tail[i])
        B_lo, _ = eval_E_bounds(0, 2 * l_num * l_num, den_sub * den_sub)
        _, B_hi_c = eval_E_bounds(0, 2 * u_num * u_num, den_sub * den_sub)
        B_hi = B_hi_c + B_tail

        R_S = 10**50
        rho_u_frac = F(u_num, den_sub)
        S_int = []
        active = []
        for i in range(N):
            t_hi = tau_iv[i][1]
            if t_hi <= 0:
                S_int.append(0)
            else:
                C_i = t_hi * ((F(2) * rho_u_frac) ** i) / fac(i)
                target = (C_i.numerator * R_S * R_S + C_i.denominator - 1) // C_i.denominator
                sq = isqrt(target)
                if sq * sq < target:
                    sq += 1
                assert sq * sq * C_i.denominator >= C_i.numerator * R_S * R_S
                S_int.append(sq)
                active.append(i)

        na = len(active)
        Q_MAT = 10**18
        DEN_SCALE = R_S * R_S * Q_MOM

        G_mid = [[0] * na for _ in range(na)]
        G_rad = [[0] * na for _ in range(na)]

        for a_idx, i in enumerate(active):
            si = S_int[i]
            for b_idx in range(a_idx, na):
                j = active[b_idx]
                sj = S_int[j]
                q1, r1 = divmod(A_hi[i] * A_hi[j], B_lo)
                g_lo_q = M_lo[i + j] - (q1 + (1 if r1 else 0))
                g_hi_q = (M_lo[i + j] + 2 + M_tail[i + j]) - (A_lo[i] * A_lo[j]) // B_hi
                assert g_lo_q <= g_hi_q

                prod_s = si * sj * Q_MAT
                lo_v = (g_lo_q * prod_s) // DEN_SCALE
                hi_v = -((-g_hi_q * prod_s) // DEN_SCALE)
                assert lo_v <= hi_v

                mid = (lo_v + hi_v) // 2
                rad = max(hi_v - mid, mid - lo_v)
                G_mid[a_idx][b_idx] = G_mid[b_idx][a_idx] = mid
                G_rad[a_idx][b_idx] = G_rad[b_idx][a_idx] = rad

        lam_frac = F(1) - tb - F(1, 100000)
        assert lam_frac > 0
        lam_int = (lam_frac.numerator * Q_MAT) // lam_frac.denominator

        A_int = [[-G_mid[r][c] + (lam_int if r == c else 0) for c in range(na)] for r in range(na)]

        A_flt = np.array(A_int, dtype=np.float64) / float(Q_MAT)
        M_flt = np.array(G_mid, dtype=np.float64) / float(Q_MAT)
        eig_max = float(np.linalg.eigvalsh(M_flt)[-1])

        passed = False
        if eig_max < float(lam_frac) - 1e-6:
            R_chol = cholesky(A_flt, lower=False)
            P_flt = inv(R_chol)
            R_P = 10**9
            P_int = [[int(round(P_flt[r, c] * R_P)) for c in range(na)] for r in range(na)]

            AP = [[sum(A_int[r][k] * P_int[k][c] for k in range(na)) for c in range(na)] for r in range(na)]
            W = [[sum(P_int[k][r] * AP[k][c] for k in range(na)) for c in range(na)] for r in range(na)]

            P_abs = [[abs(P_int[r][c]) for c in range(na)] for r in range(na)]
            GP = [[sum(G_rad[r][k] * P_abs[k][c] for k in range(na)) for c in range(na)] for r in range(na)]
            GP_rowsum = [sum(GP[k]) for k in range(na)]
            U_rowsum = [sum(P_abs[k][r] * GP_rowsum[k] for k in range(na)) for r in range(na)]

            min_margin = min(
                W[r][r] - sum(abs(W[r][c]) for c in range(na) if c != r) - U_rowsum[r]
                for r in range(na)
            )
            if min_margin > 0:
                passed = True
                n_certified += 1
                if eig_max > max_eig_seen:
                    max_eig_seen = eig_max
                m_scaled = min_margin / (Q_MAT * R_P * R_P)
                if min_margin_overall is None or m_scaled < min_margin_overall:
                    min_margin_overall = m_scaled

        if not passed:
            assert den_sub <= 10**8, f"Bisection failed on [{l_num}/{den_sub}, {u_num}/{den_sub}] eig={eig_max:.6f} tb={float(tb):.6f}"
            mid_num = l_num + u_num
            stack.append((mid_num, 2 * u_num, 2 * den_sub))
            stack.append((2 * l_num, mid_num, 2 * den_sub))

    dt = time.time() - t0
    print(
        f"CERTIFIED rho in [{L_milli/1000:.3f}, {U_milli/1000:.3f}] "
        f"({n_certified} subintervals, N={N}, H={H}): max_eig={max_eig_seen:.6f}, "
        f"tail<={float(tb):.6f}, sum<={max_eig_seen + float(tb):.6f}, "
        f"min_Gershgorin_margin={min_margin_overall:.4f} ({dt:.2f}s)"
    )


def main():
    t_start = time.time()
    print("Computing exact Taylor enclosures for T_sec and W_sec...")
    tau_iv, W_iv = compute_taylor_coeffs(98)
    P_lo, R_D, rem_bound = build_D_poly(W_iv, K_D=96)
    rem_int = (rem_bound.numerator * R_D) // rem_bound.denominator + 1

    verify_D_lower_bounds(P_lo, R_D, rem_int)

    # Certify [0.200, 0.580] with outer intervals (L_milli, U_milli, N, H)
    schedule = [
        (200, 260, 30, 100),
        (260, 320, 32, 100),
        (320, 370, 36, 100),
        (370, 415, 38, 120),
        (415, 450, 40, 150),
        (450, 475, 42, 150),
        (475, 495, 44, 180),
        (495, 512, 46, 200),
        (512, 526, 48, 250),
        (526, 538, 50, 300),
        (538, 548, 50, 350),
        (548, 556, 52, 400),
        (556, 562, 52, 500),
        (562, 567, 54, 600),
        (567, 571, 54, 700),
        (571, 574, 56, 900),
        (574, 576, 56, 1100),
        (576, 578, 56, 1400),
        (578, 579, 58, 1800),
        (579, 580, 58, 2200),
    ]
    for L_m, U_m, N, H in schedule:
        certify_outer(L_m, U_m, 1, N, tau_iv, P_lo, R_D, rem_int, H=H)

    print(f"\nALL INTERVALS CERTIFIED! Total elapsed: {time.time() - t_start:.2f}s")
    print("PASSED: Balanced 3-cell Standard Simplex Conjecture holds for all rho in [1/5, 29/50].")


if __name__ == "__main__":
    main()
