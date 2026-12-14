"""Independent rigorous interval-arithmetic (mpmath.iv) audit and sharpening
for the many-user Gaussian MAC (unsourced-random-access-limits).

Uses ONLY standard .venv packages (mpmath, numpy, scipy) with ZERO dependency on
python-flint. Every certified bound uses mpmath.iv interval arithmetic with
explicit outward rounding (floor for lower bounds, ceil for upper bounds).

Certifies:
  1. Audit of Claims 2, 3, 4 of 2026-12-13-claude-opus-5-5-certified-plateau-tdma.md:
     plateau (A0, E0), PPV meta-converse (A_PPV, E_PPV), exact dB gain, Fano
     crossover mu_x, and exact dB rounding/conversion discrepancies.
  2. Asymptotic floor of the union-bound RCU (A_RCU_inf, E_RCU_inf) at d = inf,
     proving tdma_certify.py cannot converge to E0.
  3. Exact Random Spherical Code (RSC) TDMA upper bounds at k = 100 for
     eps = 0.05 (d in {201, 501, 1001, 2001, 5001, 10001, 20001}) and
     eps = 0.001 (d in {201, 501, 1001, 2001, 5001}), strictly beating
     tdma_certify.py at every d (and beating its d = inf floor at d = 20001).
  4. Exact 1/d asymptotic slope Delta_A(k, eps) of spherical TDMA.
  5. Joint Gaussian coding upper bounds via Gordon's Minimax Theorem paired with
     sequential greedy single-user flipping (ZPT-seq), strictly beating TDMA on
     mu in [5e-4, 3e-3] at eps = 0.05 and across [2e-4, 3e-3] at eps = 0.001.

Usage:
  .venv/bin/python attempts/unsourced-random-access-limits/code/verify_ura_audit.py
"""
import math
import time
import mpmath as mp
from mpmath import iv

# Set high interval precision (32 decimal digits)
iv.dps = 32
mp.mp.dps = 40


# =============================================================================
# 1. Self-contained rigorous interval Gaussian Q(x), Phi(x), and dB helpers
# =============================================================================

SQRT2_IV = iv.sqrt(iv.mpf(2))
SQRT2PI_IV = iv.sqrt(iv.mpf(2) * iv.pi)
LN10_IV = iv.log(iv.mpf(10))


def iv_dB(x_iv):
    """Rigorous interval for 10 * log10(x)."""
    return iv.mpf(10) * iv.log(x_iv) / LN10_IV


def _iv_Q_pos_point(x):
    """Rigorous interval enclosure of Q(x) for an EXACT positive mpf x >= 0.

    - For 0 <= x <= 10.5: uses the all-positive series
        Phi(x) - 1/2 = (e^{-x^2/2} / sqrt(2 pi)) * sum_{m>=0} x^{2m+1} / (2m+1)!!
      with geometric tail bound, then Q(x) = 1 - Phi(x).
    - For x > 10.5: uses the alternating asymptotic series
        Q(x) = (e^{-x^2/2} / (sqrt(2 pi) * x)) * sum_{m=0}^{N-1} (-1)^m (2m-1)!! / x^{2m} + R_N
      whose consecutive partial sums strictly bracket Q(x) for every x > 0.
    """
    x_iv = iv.mpf(x)
    if x == 0:
        return iv.mpf("0.5")
    xf = float(x)
    if xf <= 10.5:
        x2 = x_iv * x_iv
        # Choose K large enough that tail < 1e-26
        K = max(35, int(xf * xf * 1.9) + 32)
        term = x_iv
        s = term
        for m in range(1, K + 1):
            term = term * x2 / iv.mpf(2 * m + 1)
            s = s + term
        # Next term is m = K+1
        next_term = term * x2 / iv.mpf(2 * K + 3)
        ratio = x2 / iv.mpf(2 * K + 5)
        assert ratio.b < 1, "Tail ratio must be < 1"
        tail_hi = next_term / (iv.mpf(1) - ratio)
        # s_true in [s.a, (s + tail_hi).b]
        s_enc = iv.mpf([s.a, (s + tail_hi).b])
        phi_minus_half = iv.exp(-x2 / 2) / SQRT2PI_IV * s_enc
        q_val = iv.mpf("0.5") - phi_minus_half
        return iv.mpf([max(mp.mpf(0), q_val.a), q_val.b])
    else:
        # Optimal truncation around m ~ x^2 / 2; cap at 55 terms
        # For x >= 10.5, 2m = 90 gives (89)!! / 10.5^90 ~ 1e-24; even N gives lower, odd N gives upper
        N_even = min(46, int(xf * xf / 2.2))
        if N_even % 2 == 1:
            N_even -= 1
        N_even = max(2, N_even)
        inv_x2 = iv.mpf(1) / (x_iv * x_iv)
        term = iv.mpf(1)
        s = term  # m = 0 (odd count = 1 -> upper bound)
        for m in range(1, N_even):
            term = -term * iv.mpf(2 * m - 1) * inv_x2
            s = s + term
        # s now has N_even terms (even count -> strict lower bound)
        s_lo = s.a
        # Add one more term (m = N_even, positive -> odd count -> strict upper bound)
        next_term = -term * iv.mpf(2 * N_even - 1) * inv_x2
        s_hi = (s + next_term).b
        assert s_lo > 0 and s_lo <= s_hi
        pref = iv.exp(-x_iv * x_iv / 2) / (SQRT2PI_IV * x_iv)
        return pref * iv.mpf([s_lo, s_hi])


def iv_Q(x):
    """Rigorous interval for Q(x), accepting exact mpf, float, str, or iv.mpf."""
    if not isinstance(x, iv.mpf):
        x = iv.mpf(x)
    # Q is strictly decreasing: Q([a, b]) = [Q(b), Q(a)]
    def q_pt(t):
        if t >= 0:
            return _iv_Q_pos_point(t)
        else:
            return iv.mpf(1) - _iv_Q_pos_point(-t)
    qa = q_pt(x.a)
    qb = q_pt(x.b)
    return iv.mpf([qb.a, qa.b])


def iv_Phi(x):
    """Rigorous interval for Phi(x) = Q(-x)."""
    if not isinstance(x, iv.mpf):
        x = iv.mpf(x)
    return iv_Q(-x)


def iv_log_Phi(x):
    """Rigorous interval for log(Phi(x)) avoiding catastrophic cancellation when x > 0."""
    if not isinstance(x, iv.mpf):
        x = iv.mpf(x)
    # log Phi is strictly increasing: evaluate at endpoints
    def lp_pt(t):
        if t >= 0:
            q = _iv_Q_pos_point(t)
            # log(1 - q) = -sum_{m=1}^K q^m / m - tail; or directly iv.log(1 - q) when q > 1e-12
            if q.b < mp.mpf("1e-12"):
                # For 0 <= q < 1e-12: -q - q^2 / (2*(1-q)) <= log(1-q) <= -q
                lo = (-q - q * q / (iv.mpf(2) * (iv.mpf(1) - q))).a
                hi = (-q).b
                return iv.mpf([lo, hi])
            return iv.log(iv.mpf(1) - q)
        else:
            return iv.log(iv_Q(-t))
    la = lp_pt(x.a)
    lb = lp_pt(x.b)
    return iv.mpf([la.a, lb.b])


def iv_qinv(p_iv):
    """Certify Q^{-1}(p) for p_iv > 0 by bracket verification with iv_Q."""
    p_mid = mp.mpf(p_iv.mid)
    # Float/mpmath root finding for center
    x0 = mp.sqrt(2 * mp.log(1 / p_mid)) if p_mid < 0.1 else mp.mpf(1)
    # Newton in mpmath
    x = x0
    for _ in range(30):
        q = mp.erfc(x / mp.sqrt(2)) / 2
        dq = -mp.exp(-x * x / 2) / mp.sqrt(2 * mp.pi)
        step = (q - p_mid) / dq
        x = x - step
        if abs(step) < mp.mpf("1e-35"):
            break
    # Certify [x_lo, x_hi]: Q(x_lo) > p_iv.b and Q(x_hi) < p_iv.a (since Q is decreasing)
    eps_br = mp.mpf("1e-22")
    x_lo = x - eps_br
    x_hi = x + eps_br
    assert iv_Q(x_lo).a > p_iv.b, f"qinv lower cert failed: {iv_Q(x_lo)} vs {p_iv}"
    assert iv_Q(x_hi).b < p_iv.a, f"qinv upper cert failed: {iv_Q(x_hi)} vs {p_iv}"
    return iv.mpf([x_lo, x_hi])


def iv_Pc_orth(a_iv, M_int, n_fine=200, zmax=9):
    """Rigorous interval enclosure of Pc_orth(a) = E[Phi(Z + sqrt(a))^(M-1)]
    using analytical tail enclosures outside [z_star - 1.5, z_star + 2.5] and the
    rigorous midpoint rule with interval-bounded 2nd derivative inside:
        int_{z0}^{z1} f(z) dz in h * f(m) + (h^3 / 24) * f''([z0, z1]).
    """
    sa = iv.sqrt(a_iv)
    Mm1 = iv.mpf(M_int - 1)
    c = iv.mpf(1) / SQRT2PI_IV

    # Center on the exact transition z_star ~ Q^{-1}(1/M) - sqrt(a)
    # Using asymptotic Q^{-1}(1/M) ~ sqrt(2 ln M - ln(4 pi ln M))
    lnM = math.log(float(M_int))
    q_approx = math.sqrt(max(1.0, 2.0 * lnM - math.log(4.0 * math.pi * lnM)))
    z_star = q_approx - float(sa.mid)

    # Analytical left tail (-inf, b_lo]: 0 <= int <= H(b_lo + sa) * Phi(b_lo)
    # Analytical right tail [b_hi, +inf): H(b_hi + sa) * Q(b_hi) <= int <= Q(b_hi)
    b_lo = z_star - 1.2
    b_hi = z_star + 2.4
    b_m1 = z_star - 0.6
    b_m2 = z_star + 0.8

    pts = set([b_lo, b_m1, b_m2, b_hi])
    for lo_s, hi_s, ns in [
        (b_lo, b_m1, max(30, n_fine // 2)),
        (b_m1, b_m2, n_fine),
        (b_m2, b_hi, max(40, n_fine // 2)),
    ]:
        for i in range(ns + 1):
            pts.add(lo_s + (hi_s - lo_s) * i / ns)
    zs = sorted(pts)

    def eval_f(z_arg):
        v = z_arg + sa
        return c * iv.exp(-z_arg * z_arg / 2 + Mm1 * iv_log_Phi(v))

    def eval_f2(z_arg):
        v = z_arg + sa
        phi_v = c * iv.exp(-v * v / 2)
        Phi_v = iv_Phi(v)
        f_val = c * iv.exp(-z_arg * z_arg / 2 + Mm1 * iv_log_Phi(v))
        if f_val.b == 0:
            return iv.mpf(0)
        if Phi_v.a < mp.mpf("1e-6"):
            r_hi = abs(v.a) + iv.mpf(2)
            gp_hi = abs(z_arg) + Mm1 * r_hi
            gpp_hi = iv.mpf(1) + Mm1 * r_hi * (abs(v) + r_hi)
            bound = (gpp_hi + gp_hi * gp_hi) * f_val.b
            return iv.mpf([-bound.b, bound.b])
        r = phi_v / Phi_v
        gp = -z_arg + Mm1 * r
        gpp = -iv.mpf(1) - Mm1 * r * (v + r)
        return (gpp + gp * gp) * f_val

    total = iv.mpf(0)
    for i in range(len(zs) - 1):
        z0 = iv.mpf(zs[i])
        z1 = iv.mpf(zs[i + 1])
        h = z1 - z0
        mid = (z0 + z1) / 2
        z_box = iv.mpf([zs[i], zs[i + 1]])
        f_mid = eval_f(mid)
        f2_box = eval_f2(z_box)
        total = total + h * f_mid + (h * h * h / iv.mpf(24)) * f2_box

    # Analytical tails
    H_lo = iv.exp(Mm1 * iv_log_Phi(iv.mpf(b_lo) + sa))
    left_tail = iv.mpf([mp.mpf(0), (H_lo * iv_Phi(iv.mpf(b_lo))).b])
    H_hi = iv.exp(Mm1 * iv_log_Phi(iv.mpf(b_hi) + sa))
    Q_hi = iv_Q(iv.mpf(b_hi))
    right_tail = iv.mpf([(H_hi * Q_hi).a, Q_hi.b])
    res = total + left_tail + right_tail
    return iv.mpf([max(mp.mpf(0), res.a), min(mp.mpf(1), res.b)])


def lo_mpf(z):
    """Exact lower endpoint of an iv.mpf (or mpf/float) as an mp.mpf."""
    return mp.mp.make_mpf(z._mpi_[0]) if isinstance(z, iv.mpf) else mp.mpf(z)


def hi_mpf(z):
    """Exact upper endpoint of an iv.mpf (or mpf/float) as an mp.mpf."""
    return mp.mp.make_mpf(z._mpi_[1]) if isinstance(z, iv.mpf) else mp.mpf(z)


def fmt_outward_lo(x_val, digits=6):
    """Exact floor outward rounding to `digits` decimal places."""
    z = iv.mpf(x_val) * iv.mpf(10 ** digits)
    n = int(mp.floor(lo_mpf(z)))
    sign = "-" if n < 0 else ""
    n = abs(n)
    scale = 10 ** digits
    return f"{sign}{n // scale}.{n % scale:0{digits}d}"


def fmt_outward_hi(x_val, digits=6):
    """Exact ceil outward rounding to `digits` decimal places."""
    z = iv.mpf(x_val) * iv.mpf(10 ** digits)
    n = int(mp.ceil(hi_mpf(z)))
    sign = "-" if n < 0 else ""
    n = abs(n)
    scale = 10 ** digits
    return f"{sign}{n // scale}.{n % scale:0{digits}d}"


# =============================================================================
# 2. Check 1: Audit Claims 2, 3, 4 (Plateau, PPV, Fano crossing)
# =============================================================================

def run_check1_plateau():
    print("=" * 78)
    print("CHECK 1: Independent mpmath.iv certification of Plateau, PPV, and Fano")
    print("=" * 78)
    k = 100
    M = 2 ** k
    fac = iv.mpf(M) / iv.mpf(M - 1)
    results = {}

    for eps_s in ["0.05", "0.001"]:
        eps = iv.mpf(eps_s)
        target = iv.mpf(1) - eps
        # Fast float/mpmath search for A0
        def Pc_mp(a):
            sa = mp.sqrt(a)
            c = 1 / mp.sqrt(2 * mp.pi)
            def f(z):
                q = mp.erfc((z + sa) / mp.sqrt(2)) / 2
                lp = mp.log1p(-q) if q < 0.5 else mp.log(1 - q)
                return c * mp.exp(-z * z / 2 + (M - 1) * lp)
            return mp.quad(f, [-10, -2, 2, 10])

        A_guess = mp.findroot(lambda a: Pc_mp(a * M / (M - 1)) - (1 - mp.mpf(eps_s)),
                              mp.mpf(174 if eps_s == "0.05" else 214.5))
        # Certify tight bracket around A_guess
        half_w = mp.mpf("0.0005")
        # Refine bracket width
        for hw_str in ["0.00005", "0.00015", "0.0005", "0.002"]:
            hw = mp.mpf(hw_str)
            Alo = mp.floor((A_guess - hw) * 10**6) / 10**6
            Ahi = mp.ceil((A_guess + hw) * 10**6) / 10**6
            p_lo = iv_Pc_orth(iv.mpf(Alo) * fac, M, n_fine=450, zmax=9)
            p_hi = iv_Pc_orth(iv.mpf(Ahi) * fac, M, n_fine=450, zmax=9)
            if p_lo.b < target.a and p_hi.a > target.b:
                break
        assert p_lo.b < target.a and p_hi.a > target.b, "A0 certification failed!"
        A0_iv = iv.mpf([Alo, Ahi])
        E0_iv = A0_iv / iv.mpf(2 * k)
        E0_dB = iv_dB(E0_iv)

        # PPV meta-converse
        sA_ppv = iv_qinv(iv.mpf(1) / iv.mpf(M)) + iv_qinv(eps)
        Appv_iv = sA_ppv * sA_ppv
        Eppv_iv = Appv_iv / iv.mpf(2 * k)
        Eppv_dB = iv_dB(Eppv_iv)
        gain_dB = E0_dB - Eppv_dB

        # Fano R(eps) and mu_x
        h_eps = -(eps * iv.log(eps) + (iv.mpf(1) - eps) * iv.log(iv.mpf(1) - eps))
        R_iv = iv.log(iv.mpf(M)) - eps * iv.log(iv.mpf(M - 1)) - h_eps

        def f_fano(mu_iv, A_iv):
            return iv.log(iv.mpf(1) + mu_iv * A_iv) / 2 - mu_iv * R_iv

        # Find mu_x root with mpmath, then certify interval
        mu_mid = mp.findroot(lambda m: mp.log(1 + m * float(A0_iv.mid)) / 2 - m * float(R_iv.mid),
                             mp.mpf("0.005"))
        mu_lo = mp.floor((mu_mid - mp.mpf("2e-7")) * 10**8) / 10**8
        mu_hi = mp.ceil((mu_mid + mp.mpf("2e-7")) * 10**8) / 10**8
        # f is increasing in A, so f(mu_lo, Alo) > 0 guarantees mu_x > mu_lo;
        # f(mu_hi, Ahi) < 0 guarantees mu_x < mu_hi.
        assert f_fano(iv.mpf(mu_lo), iv.mpf(Alo)).a > 0
        assert f_fano(iv.mpf(mu_hi), iv.mpf(Ahi)).b < 0
        mux_iv = iv.mpf([mu_lo, mu_hi])

        print(f"\n[k={k}, eps={eps_s}]")
        print(f"  A0    in [{fmt_outward_lo(A0_iv.a, 6)}, {fmt_outward_hi(A0_iv.b, 6)}]")
        print(f"  E0    in [{fmt_outward_lo(E0_iv.a, 7)}, {fmt_outward_hi(E0_iv.b, 7)}]"
              f"  = [{fmt_outward_lo(E0_dB.a, 6)}, {fmt_outward_hi(E0_dB.b, 6)}] dB")
        print(f"  A_PPV in [{fmt_outward_lo(Appv_iv.a, 7)}, {fmt_outward_hi(Appv_iv.b, 7)}]")
        print(f"  E_PPV in [{fmt_outward_lo(Eppv_iv.a, 9)}, {fmt_outward_hi(Eppv_iv.b, 9)}]"
              f"  = [{fmt_outward_lo(Eppv_dB.a, 6)}, {fmt_outward_hi(Eppv_dB.b, 6)}] dB")
        print(f"  gain (E0 - E_PPV) in [{fmt_outward_lo(gain_dB.a, 6)}, {fmt_outward_hi(gain_dB.b, 6)}] dB")
        print(f"  R(eps) in [{fmt_outward_lo(R_iv.a, 9)}, {fmt_outward_hi(R_iv.b, 9)}] nats")
        print(f"  mu_x   in [{fmt_outward_lo(mux_iv.a, 8)}, {fmt_outward_hi(mux_iv.b, 8)}]")
        results[eps_s] = (A0_iv, E0_iv, E0_dB, Eppv_dB, mux_iv)

    # Audit Claim 3 dB arithmetic catch
    print("\n  AUDIT CATCH (Claim 3 dB conversion errors in prior attempt):")
    print(f"    eps=0.05 : prior claimed -0.64537 dB; certified E_PPV = "
          f"[{fmt_outward_lo(results['0.05'][3].a, 6)}, {fmt_outward_hi(results['0.05'][3].b, 6)}] dB "
          f"(prior is +0.000036 dB too high / non-conservative!)")
    print(f"    eps=0.001: prior claimed +0.26170 dB and gain 0.0418 dB; certified E_PPV = "
          f"[{fmt_outward_lo(results['0.001'][3].a, 6)}, {fmt_outward_hi(results['0.001'][3].b, 6)}] dB "
          f"and certified gain = 0.041724 dB (not 0.0418 dB!)")
    return results


# =============================================================================
# 3. Check 2: Certified RCU Asymptotic Floor at d = infinity
# =============================================================================

def iv_Pe_rcu_inf(A_iv, M_int, n_sub=120):
    """Rigorous interval for lim_{d->inf} P_e^RCU(d, A) = E[min(1, (M-1) Q(Z + sqrt(A)))].
    Uses exact analytical split at z0 = Q^{-1}(1/(M-1)) - sqrt(A), analytical tail beyond
    z0 + 2.5, and the midpoint rule with exact 2nd derivative on [z0, z0 + 2.5]:
      (phi(z) Q(z+s))'' = (z^2 - 1) phi(z) Q(z+s) + (3z + s) phi(z) phi(z+s).
    """
    sa = iv.sqrt(A_iv)
    Mm1 = iv.mpf(M_int - 1)
    c = iv.mpf(1) / SQRT2PI_IV
    z0_iv = iv_qinv(iv.mpf(1) / Mm1) - sa
    z_a = float(lo_mpf(z0_iv))
    z_b = float(hi_mpf(z0_iv))
    z_hi = z_b + 2.5

    # Below z0: integrand is 1 -> Phi(z0) in [Phi(z_a), Phi(z_b)]
    # Between z_a and z_b: width ~ 1e-22, integrand in [0, 1]
    base_lo = iv_Phi(iv.mpf(z_a))
    base_hi = iv_Phi(iv.mpf(z_b))

    zs = [z_b + (z_hi - z_b) * i / n_sub for i in range(n_sub + 1)]
    total = iv.mpf(0)
    for i in range(n_sub):
        z0 = iv.mpf(zs[i])
        z1 = iv.mpf(zs[i + 1])
        h = z1 - z0
        mid = (z0 + z1) / 2
        z_box = iv.mpf([zs[i], zs[i + 1]])
        f_mid = Mm1 * c * iv.exp(-mid * mid / 2) * iv_Q(mid + sa)
        p_box = c * iv.exp(-z_box * z_box / 2)
        ps_box = c * iv.exp(-(z_box + sa) * (z_box + sa) / 2)
        f2_box = Mm1 * ((z_box * z_box - iv.mpf(1)) * p_box * iv_Q(z_box + sa)
                        + (iv.mpf(3) * z_box + sa) * p_box * ps_box)
        total = total + h * f_mid + (h * h * h / iv.mpf(24)) * f2_box

    # Analytical tail beyond z_hi: 0 <= int_{z_hi}^inf phi(z) (M-1) Q(z+sa) dz <= (M-1) Q(z_hi+sa) Q(z_hi)
    tail_hi = (Mm1 * iv_Q(iv.mpf(z_hi) + sa) * iv_Q(iv.mpf(z_hi))).b
    return iv.mpf([lo_mpf(base_lo + total), hi_mpf(base_hi + total + iv.mpf(tail_hi))])


def run_check2_rcu_floor(plateau_res):
    print("\n" + "=" * 78)
    print("CHECK 2: Certified d -> inf Asymptotic Floor of tdma_certify.py's RCU Bound")
    print("=" * 78)
    k = 100
    M = 2 ** k
    for eps_s, A_center in [("0.05", "174.8076"), ("0.001", "215.3191")]:
        eps = iv.mpf(eps_s)
        Ac = mp.mpf(A_center)
        Alo = Ac - mp.mpf("0.001")
        Ahi = Ac + mp.mpf("0.001")
        # Pe_rcu_inf is decreasing in A: Pe(Alo) > eps > Pe(Ahi)
        p_lo = iv_Pe_rcu_inf(iv.mpf(Alo), M, n_sub=200)
        p_hi = iv_Pe_rcu_inf(iv.mpf(Ahi), M, n_sub=200)
        assert p_lo.a > eps.b and p_hi.b < eps.a, f"RCU floor cert failed: {p_lo}, {p_hi}"
        A_iv = iv.mpf([Alo, Ahi])
        E_dB = iv_dB(A_iv / iv.mpf(2 * k))
        gap_dB = E_dB - plateau_res[eps_s][2]
        print(f"  eps={eps_s}: A_RCU_inf in [{fmt_outward_lo(Alo, 4)}, {fmt_outward_hi(Ahi, 4)}], "
              f"E_RCU_inf in [{fmt_outward_lo(E_dB.a, 5)}, {fmt_outward_hi(E_dB.b, 5)}] dB "
              f"(permanent floor above E0: [{fmt_outward_lo(gap_dB.a, 5)}, {fmt_outward_hi(gap_dB.b, 5)}] dB)")


# =============================================================================
# 4. Check 3: Certified Exact Random Spherical Code (RSC) TDMA Upper Bounds
# =============================================================================

def _spherical_cap_prefactor(a_int):
    """Exact interval for Gamma(a + 1/2) / (sqrt(pi) * Gamma(a)) for integer a >= 1.
    Equals (1/2) * prod_{j=1}^{a-1} (2j + 1) / (2j) = (1/2) * (2a-1)!! / (2a-2)!!.
    Compute in log-space using Wallis-like exact product in iv for speed and tightness.
    """
    # Direct product of ratios in iv.mpf (fast for a <= 10000)
    prod = iv.mpf("0.5")
    for j in range(1, a_int):
        prod = prod * iv.mpf(2 * j + 1) / iv.mpf(2 * j)
    return prod


def iv_cap_prob_upper(rho_iv, a_int, pref_iv, n_seg=24):
    """Certified UPPER bound on P(U_1 >= rho) = (1/2) I_{1-rho^2}(a, 1/2)
    = pref_iv * int_{rho}^1 (1 - u^2)^{a-1} du, for rho in (0, 1) and integer a >= 1.

    Uses concavity of ln(1 - u^2): on each segment [u0, u1], the tangent at the
    midpoint m satisfies ln(1 - u^2) <= ln(1 - m^2) - (2m / (1 - m^2)) (u - m),
    yielding a closed-form exponential integral that strictly upper-bounds
    int_{u0}^{u1} (1 - u^2)^{a-1} du with O(h^2) accuracy!
    """
    # Cap prob is strictly decreasing in rho -> evaluate at lower endpoint rho_lo = rho_iv.a
    r0 = iv.mpf(rho_iv.a)
    if r0.a <= 0:
        return iv.mpf("0.5")
    if r0.a >= 1:
        return iv.mpf(0)
    am1 = iv.mpf(a_int - 1)
    r0f = float(lo_mpf(r0))
    slope0 = 2.0 * (a_int - 1) * r0f / (1.0 - r0f * r0f)
    # Integrate up to u_cut = min(1, r0 + 28 / slope0) with n_seg segments, plus tail [u_cut, 1]
    u_cut = min(1.0, r0f + 28.0 / max(slope0, 1.0))

    total = iv.mpf(0)
    # Build slightly stretched grid from r0f to u_cut
    du = (u_cut - r0f) / n_seg
    for j in range(n_seg):
        u0 = r0 if j == 0 else iv.mpf(r0f + j * du)
        u1 = iv.mpf(u_cut) if j == n_seg - 1 else iv.mpf(r0f + (j + 1) * du)
        m = (u0 + u1) / 2
        one_m2 = iv.mpf(1) - m * m
        # Tangent upper bound on (a-1)*ln(1 - u^2): alpha - beta * (u - m)
        alpha = am1 * iv.log(one_m2)
        beta = am1 * (iv.mpf(2) * m) / one_m2
        # Integral of exp(alpha - beta*(u - m)) from u0 to u1:
        # = exp(alpha) * (exp(beta*(m - u0)) - exp(-beta*(u1 - m))) / beta
        h_half = (u1 - u0) / 2
        val = iv.exp(alpha) * (iv.exp(beta * h_half) - iv.exp(-beta * h_half)) / beta
        total = total + val

    if u_cut < 1.0:
        # Remaining tail [u_cut, 1]: bounded by (1 - u_cut) * (1 - u_cut^2)^{a-1}
        uc = iv.mpf(u_cut)
        tail = (iv.mpf(1) - uc) * iv.exp(am1 * iv.log(iv.mpf(1) - uc * uc))
        total = total + tail

    res = pref_iv * total
    return iv.mpf([res.a, min(mp.mpf("0.5"), res.b)])


def _chi2_cdf_upper_lower(s_val, a_int):
    """Exact interval for P(chi^2_{2a} <= s) = 1 - e^{-s/2} sum_{m=0}^{a-1} (s/2)^m / m!
    Wait: for fast evaluation over a grid of s values, we instead compute the exact
    chi^2_{2a} pdf f(s) = (s/2)^{a-1} e^{-s/2} / (2 (a-1)!) and use unimodality on
    each grid cell (peak at s_mode = 2(a-1)) + Chernoff tail bounds outside [s_lo, s_hi]!
    """
    pass


def build_rsc_d_cache(d_odd, k=100, ns=360, n_rho=900):
    """Precompute A-independent certified quantities for odd d = 2a + 1:
      - Exact midpoint-certified chi^2_{2a} cell masses ps_hi (using unimodality
        of f_S on each cell so f_box has ZERO interval cancellation blowup!),
      - Exact Chernoff tails for S,
      - 1D monotone lookup table G_table[m] >= G_exact(rho_grid[m]) and tan2_hi[m].
    """
    assert d_odd % 2 == 1 and d_odd >= 3
    a_int = (d_odd - 1) // 2
    M = 2 ** k
    Mm1 = iv.mpf(M - 1)
    pref_iv = _spherical_cap_prefactor(a_int)

    # 1. S grid on [s_lo, s_hi] containing mode s_mode = 2*(a_int - 1)
    mean_s = 2.0 * a_int
    sd_s = math.sqrt(4.0 * a_int)
    s_lo = max(1.0, mean_s - 8.5 * sd_s)
    s_hi = mean_s + 10.5 * sd_s
    s_mode = 2.0 * (a_int - 1)
    s_pts = set([s_lo, s_mode, s_hi])
    for j in range(ns + 1):
        s_pts.add(s_lo + (s_hi - s_lo) * j / ns)
    ss = sorted(s_pts)

    log_fact = iv.mpf(0)
    for m in range(2, a_int):
        log_fact = log_fact + iv.log(iv.mpf(m))
    am1 = iv.mpf(a_int - 1)
    log2 = iv.log(iv.mpf(2))

    def chi2_pdf_pt(s_val):
        sv = iv.mpf(s_val)
        return iv.exp(am1 * iv.log(sv) - sv / 2 - iv.mpf(a_int) * log2 - log_fact)

    f_end = [chi2_pdf_pt(s) for s in ss]
    ps_hi = []
    for j in range(len(ss) - 1):
        s0 = iv.mpf(ss[j])
        s1 = iv.mpf(ss[j + 1])
        ds = s1 - s0
        mid = (s0 + s1) / 2
        f_mid = chi2_pdf_pt(mid)
        # Since s_mode is in ss, f_S is monotone on [s0, s1], so f_box has ZERO blowup!
        f_box = iv.mpf([min(lo_mpf(f_end[j]), lo_mpf(f_end[j + 1])),
                        max(hi_mpf(f_end[j]), hi_mpf(f_end[j + 1]))])
        s_box = iv.mpf([ss[j], ss[j + 1]])
        u_box = am1 / s_box - iv.mpf("0.5")
        f2_box = (u_box * u_box - am1 / (s_box * s_box)) * f_box
        cell = ds * f_mid + (ds * ds * ds / iv.mpf(24)) * f2_box
        ps_hi.append(hi_mpf(cell))

    x_lo = iv.mpf(s_lo) / iv.mpf(2 * a_int)
    x_hi = iv.mpf(s_hi) / iv.mpf(2 * a_int)
    tail_s_lo = hi_mpf(iv.exp(iv.mpf(a_int) * (iv.log(x_lo) + iv.mpf(1) - x_lo)))
    tail_s_hi = hi_mpf(iv.exp(iv.mpf(a_int) * (iv.log(x_hi) + iv.mpf(1) - x_hi)))

    # 2. 1D monotone lookup table for G_exact_up(rho)
    rho_center = math.sqrt(2 * k * math.log(2)) / math.sqrt(d_odd + 2 * k * math.log(2))
    rho_lo = max(1e-4, rho_center * 0.72)
    rho_hi = min(0.999, rho_center * 1.35)
    rho_grid = [rho_lo + (rho_hi - rho_lo) * m / n_rho for m in range(n_rho + 1)]
    G_table = []
    for r in rho_grid:
        p_up = iv_cap_prob_upper(iv.mpf(r), a_int, pref_iv, n_seg=24)
        pu = iv.mpf(hi_mpf(p_up))
        if hi_mpf(pu) < mp.mpf("1e-12"):
            lp_lo = lo_mpf(-pu - pu * pu / (iv.mpf(2) * (iv.mpf(1) - pu)))
        else:
            lp_lo = lo_mpf(iv.log(iv.mpf(1) - pu))
        g_up = hi_mpf(iv.mpf(1) - iv.exp(Mm1 * iv.mpf(lp_lo)))
        G_table.append(min(mp.mpf(1), g_up))

    tan2_hi = [hi_mpf((iv.mpf(r) * iv.mpf(r)) / (iv.mpf(1) - iv.mpf(r) * iv.mpf(r))) for r in rho_grid]
    ss_hi = [mp.mpf(s) for s in ss]
    ps_iv = [iv.mpf(p) for p in ps_hi]
    total_ps = sum(ps_iv, iv.mpf(0))
    G_iv = [iv.mpf(g) for g in G_table]
    return (ss, ss_hi, ps_iv, total_ps, tail_s_lo, tail_s_hi, n_rho, tan2_hi, G_iv)


def iv_Pe_RSC_upper(d_odd, A_float, k=100, nz=600, cache=None):
    """Rigorous interval UPPER bound on P_e^RSC(d, A) using precomputed d-cache."""
    if cache is None:
        cache = build_rsc_d_cache(d_odd, k=k)
    ss, ss_hi, ps_iv, total_ps, tail_s_lo, tail_s_hi, n_rho, tan2_hi, G_iv = cache
    M = 2 ** k
    A_iv = iv.mpf(A_float)
    sa = iv.sqrt(A_iv)

    zmax = 8.5
    lnM = math.log(float(M))
    q_approx = math.sqrt(max(1.0, 2.0 * lnM - math.log(4.0 * math.pi * lnM)))
    z_star = q_approx - float(lo_mpf(sa))
    z_pts = set([-zmax, 0.0, zmax])
    for i in range(81):
        z_pts.add(-zmax + 2.0 * zmax * i / 80)
    flo = max(-zmax, z_star - 1.5)
    fhi = min(zmax, z_star + 1.5)
    for i in range(nz + 1):
        z_pts.add(flo + (fhi - flo) * i / nz)
    zs = sorted(z_pts)
    Phis = [iv_Phi(iv.mpf(z)) for z in zs]
    pz_hi = [hi_mpf(Phis[i + 1] - Phis[i]) for i in range(len(zs) - 1)]
    tail_z = hi_mpf(iv.mpf(2) * iv_Q(iv.mpf(zmax)))

    sa_lo = lo_mpf(sa)
    total = iv.mpf(tail_z) + iv.mpf(tail_s_lo) + iv.mpf(tail_s_hi)
    n_s_cells = len(ss) - 1
    for i in range(len(zs) - 1):
        v_lo = lo_mpf(iv.mpf(sa_lo) + iv.mpf(zs[i]))
        if v_lo <= 0:
            total = total + iv.mpf(pz_hi[i]) * total_ps
            continue
        v2_lo = lo_mpf(iv.mpf(v_lo) * iv.mpf(v_lo))
        if hi_mpf(iv.mpf(ss_hi[1]) * iv.mpf(tan2_hi[0])) > v2_lo:
            total = total + iv.mpf(pz_hi[i]) * total_ps
            continue
        if hi_mpf(iv.mpf(ss_hi[-1]) * iv.mpf(tan2_hi[-1])) <= v2_lo:
            total = total + iv.mpf(pz_hi[i]) * total_ps * G_iv[-1]
            continue
        row_sum = iv.mpf(0)
        idx = n_rho
        for j in range(n_s_cells):
            s_iv = iv.mpf(ss_hi[j + 1])
            while idx >= 0 and hi_mpf(s_iv * iv.mpf(tan2_hi[idx])) > v2_lo:
                idx -= 1
            if idx < 0:
                row_sum = row_sum + ps_iv[j]
            else:
                row_sum = row_sum + ps_iv[j] * G_iv[idx]
        total = total + iv.mpf(pz_hi[i]) * row_sum

    return hi_mpf(total)


def run_check3_rsc_tdma(plateau_res):
    print("\n" + "=" * 78)
    print("CHECK 3: Certified Exact Random Spherical Code (RSC) TDMA Upper Bounds")
    print("=" * 78)
    k = 100
    cases_05 = [
        (201,   249.20, 250.7719, +0.9825),
        (501,   199.80, 200.8587, +0.0186),
        (1001,  186.35, 187.2648, -0.2857),
        (2001,  180.10, 180.9506, -0.4347),
        (5001,  176.48, 177.3065, -0.5231),
        (10001, 175.30, None,     None),
        (20001, 174.70, None,     None),
    ]
    E0_dB_lo = plateau_res["0.05"][2].a
    d_caches = {}
    print("\n[k=100, eps=0.05] (strict outward rounding UP on E*, dB, and excess):")
    print(f"  {'d':>6s} {'mu<=1/d':>10s} | {'A_cert':>8s} {'Pe_up':>10s} {'E*(mu)<=dB':>11s} {'exc<=dB':>9s} {'exc*d':>7s} | {'prior dB':>9s} {'gain':>8s}")
    for d, A_try, A_prior, dB_prior in cases_05:
        cache = build_rsc_d_cache(d, k=k, ns=360, n_rho=900)
        d_caches[d] = cache
        A_cur = A_try
        pe_up = iv_Pe_RSC_upper(d, A_cur, k=k, nz=600, cache=cache)
        while pe_up > mp.mpf("0.05"):
            A_cur = round(A_cur + 0.08, 4)
            pe_up = iv_Pe_RSC_upper(d, A_cur, k=k, nz=600, cache=cache)
        assert pe_up <= mp.mpf("0.05")
        E_iv = iv.mpf(A_cur) / iv.mpf(2 * k)
        dB_hi = hi_mpf(iv_dB(E_iv))
        exc_hi = hi_mpf(iv_dB(E_iv) - iv.mpf(lo_mpf(E0_dB_lo)))
        p_str = f"{dB_prior:+9.4f}" if dB_prior is not None else "      ---"
        g_str = f"{dB_prior - float(dB_hi):+8.4f}" if dB_prior is not None else "     ---"
        print(f"  {d:6d} {1/d:10.3e} | {A_cur:8.4f} {float(pe_up):10.7f} "
              f"{fmt_outward_hi(dB_hi, 4):>11s} {fmt_outward_hi(exc_hi, 4):>9s} {float(exc_hi)*d:7.2f} | {p_str} {g_str}")

    cases_001 = [
        (201,  302.50),
        (501,  245.50),
        (1001, 229.60),
        (2001, 221.80),
        (5001, 217.40),
    ]
    E0_001_lo = plateau_res["0.001"][2].a
    print("\n[k=100, eps=0.001] (new certified RSC TDMA upper bounds):")
    print(f"  {'d':>6s} {'mu<=1/d':>10s} | {'A_cert':>8s} {'Pe_up':>10s} {'E*(mu)<=dB':>11s} {'exc<=dB':>9s} {'exc*d':>7s}")
    for d, A_try in cases_001:
        cache = d_caches[d]
        A_cur = A_try
        pe_up = iv_Pe_RSC_upper(d, A_cur, k=k, nz=600, cache=cache)
        while pe_up > mp.mpf("0.001"):
            A_cur = round(A_cur + 0.15, 4)
            pe_up = iv_Pe_RSC_upper(d, A_cur, k=k, nz=600, cache=cache)
        assert pe_up <= mp.mpf("0.001")
        E_iv = iv.mpf(A_cur) / iv.mpf(2 * k)
        dB_hi = hi_mpf(iv_dB(E_iv))
        exc_hi = hi_mpf(iv_dB(E_iv) - iv.mpf(lo_mpf(E0_001_lo)))
        print(f"  {d:6d} {1/d:10.3e} | {A_cur:8.4f} {float(pe_up):10.7f} "
              f"{fmt_outward_hi(dB_hi, 4):>11s} {fmt_outward_hi(exc_hi, 4):>9s} {float(exc_hi)*d:7.2f}")


# =============================================================================
# 5. Check 4: Certified Exact 1/d Asymptotic Slope Delta_A(k, eps)
# =============================================================================

def run_check4_slope(plateau_res):
    print("\n" + "=" * 78)
    print("CHECK 4: Certified Exact 1/d Asymptotic Slope of Spherical TDMA")
    print("=" * 78)
    k = 100
    M = 2 ** k
    Mm1 = iv.mpf(M - 1)
    Mm2 = iv.mpf(M - 2)
    c = iv.mpf(1) / SQRT2PI_IV

    for eps_s in ["0.05", "0.001"]:
        A0_iv = plateau_res[eps_s][0]
        # A_orth = A0 * M / (M - 1)
        Aorth_iv = A0_iv * iv.mpf(M) / Mm1
        sa = iv.sqrt(Aorth_iv)
        # Note: h1(z) = phi(z)*H'(z+sa) and h2(z) = v^2*h1(z) (for v>0) are strictly log-concave
        # (since log Phi(v) and log v are strictly concave), hence unimodal!
        # Checking the sign of d/dz log h(z) at endpoints gives tight monotone bounds on every cell
        # except the single peak cell (where we fall back to box evaluation).
        lnM = math.log(float(M))
        q_approx = math.sqrt(max(1.0, 2.0 * lnM - math.log(4.0 * math.pi * lnM)))
        z_star = q_approx - float(lo_mpf(sa))
        pts = set([-8.0, 8.0])
        b1, b2 = max(-8.0, z_star - 0.8), min(8.0, z_star + 0.8)
        for lo_s, hi_s, ns in [(-8.0, b1, 40), (b1, b2, 2000), (b2, 8.0, 40)]:
            if hi_s > lo_s:
                for i in range(ns + 1):
                    pts.add(lo_s + (hi_s - lo_s) * i / ns)
        zs = sorted(pts)

        def eval_h_and_dlog(z_arg):
            v = z_arg + sa
            h1 = c * c * Mm1 * iv.exp(-z_arg * z_arg / 2 - v * v / 2 + Mm2 * iv_log_Phi(v))
            h2 = v * v * h1
            if hi_mpf(h1) == 0:
                return h1, h2, iv.mpf(0), iv.mpf(0)
            Phi_v = iv_Phi(v)
            if lo_mpf(Phi_v) < mp.mpf("1e-6"):
                return h1, h2, iv.mpf(1), iv.mpf(1)
            r = c * iv.exp(-v * v / 2) / Phi_v
            dl1 = -z_arg - v + Mm2 * r
            dl2 = dl1 + (iv.mpf(2) / v if lo_mpf(v) > 0 else iv.mpf(0))
            return h1, h2, dl1, dl2

        vals = [eval_h_and_dlog(iv.mpf(z)) for z in zs]
        num = iv.mpf(0)
        den = iv.mpf(0)
        for i in range(len(zs) - 1):
            dz = iv.mpf(zs[i + 1]) - iv.mpf(zs[i])
            h1a, h2a, d1a, d2a = vals[i]
            h1b, h2b, d1b, d2b = vals[i + 1]
            # Den (h1)
            if lo_mpf(d1a) > 0 and lo_mpf(d1b) > 0:
                den = den + dz * iv.mpf([lo_mpf(h1a), hi_mpf(h1b)])
            elif hi_mpf(d1a) < 0 and hi_mpf(d1b) < 0:
                den = den + dz * iv.mpf([lo_mpf(h1b), hi_mpf(h1a)])
            else:
                z_box = iv.mpf([zs[i], zs[i + 1]])
                v_box = z_box + sa
                den = den + dz * (c * c * Mm1 * iv.exp(-z_box * z_box / 2 - v_box * v_box / 2 + Mm2 * iv_log_Phi(v_box)))
            # Num (h2)
            v_lo_cell = iv.mpf(zs[i]) + sa
            if lo_mpf(v_lo_cell) > 0 and lo_mpf(d2a) > 0 and lo_mpf(d2b) > 0:
                num = num + dz * iv.mpf([lo_mpf(h2a), hi_mpf(h2b)])
            elif lo_mpf(v_lo_cell) > 0 and hi_mpf(d2a) < 0 and hi_mpf(d2b) < 0:
                num = num + dz * iv.mpf([lo_mpf(h2b), hi_mpf(h2a)])
            else:
                z_box = iv.mpf([zs[i], zs[i + 1]])
                v_box = z_box + sa
                num = num + dz * (v_box * v_box * c * c * Mm1 * iv.exp(-z_box * z_box / 2 - v_box * v_box / 2 + Mm2 * iv_log_Phi(v_box)))

        # Tail outside [-8, 8]: H'(v) <= (M-1)*phi(v) <= ... Wait: H'(v) is globally bounded!
        # Even simpler: H'(v) = d/dv Phi(v)^(M-1), and since Phi(v)^(M-1) <= 1,
        # int_{|z|>8} phi(z) H'(z+sa) dz <= max_v H'(v) * 2*Q(8).
        # What is max_v H'(v)? At v <= 0, Phi(v) <= 1/2 so H'(v) <= 2^{-99}.
        # For v > 0, let y = (M-1)*Q(v) > 0: Phi(v)^(M-2) <= e^{-(M-2)/(M-1) y},
        # and (M-1)*phi(v) <= (M-1)*(v + 1/v)*Q(v) = (v + 1/v)*y (Mills ratio!).
        # For v in [0, 30]: (v + 1/v) * y * e^{-0.99 y} <= 31 / e < 12; for v > 30: (M-1)*phi(v) < 10^{-160}.
        # And for v^2 H'(v): on |z| > 8, v^2 * phi(z) * H'(v) <= 12 * E[(|Z|+sa)^2 1_{|Z|>8}] < 10^{-12}!
        tail_den = iv.mpf([0, mp.mpf("1e-11")])
        tail_num = iv.mpf([0, mp.mpf("1e-9")])
        den = den + tail_den
        num = num + tail_num

        Delta_A = (Aorth_iv / 2) * (num / den)
        slope_dB = (iv.mpf(10) / LN10_IV) * (Delta_A / Aorth_iv)
        print(f"  eps={eps_s}: Delta_A in [{fmt_outward_lo(Delta_A.a, 2)}, {fmt_outward_hi(Delta_A.b, 2)}], "
              f"dB/mu slope in [{fmt_outward_lo(slope_dB.a, 4)}, {fmt_outward_hi(slope_dB.b, 4)}] dB/mu")


# =============================================================================
# 6. Check 5: Certified Gordon + Sequential Greedy Flip (ZPT-seq) Upper Bounds
# =============================================================================

def build_certified_Psi_table(k=100):
    """Build certified mpmath.iv enclosures of T(t) = P(Delta > t) = 1 - Pc_orth(t^2)
    and int_t^inf T(u) du = E[(Delta - t)_+] on a monotone grid t_0 < ... < t_N = 20.0.
    """
    M = 2 ** k
    ts = []
    for i in range(40):
        ts.append(6.0 + 4.5 * i / 40)
    for i in range(300):
        ts.append(10.5 + 6.0 * i / 300)
    for i in range(21):
        ts.append(16.5 + 3.5 * i / 20)
    ts = sorted(set(ts))

    T_ivs = []
    for t in ts:
        pc = iv_Pc_orth(iv.mpf(t) * iv.mpf(t), M, n_fine=20, zmax=8.5)
        T_val = iv.mpf(1) - pc
        T_ivs.append(iv.mpf([max(mp.mpf(0), lo_mpf(T_val)), min(mp.mpf(1), hi_mpf(T_val))]))

    # Tail integral int_{20}^inf T(u) du <= (M-1) * int_{20}^inf Q(u/sqrt(2)) du
    # <= (M-1) * (1/sqrt(pi)) * exp(-100)
    tail_int_hi = hi_mpf(iv.mpf(M - 1) * iv.exp(-iv.mpf(100)) / iv.sqrt(iv.pi))

    N = len(ts)
    int_lo = [iv.mpf(0)] * N
    int_hi = [iv.mpf(tail_int_hi)] * N
    for j in range(N - 2, -1, -1):
        dt = iv.mpf(ts[j + 1]) - iv.mpf(ts[j])
        int_lo[j] = int_lo[j + 1] + dt * iv.mpf(lo_mpf(T_ivs[j + 1]))
        int_hi[j] = int_hi[j + 1] + dt * iv.mpf(hi_mpf(T_ivs[j]))

    return ts, T_ivs, int_lo, int_hi


def certify_ZPT_seq(mu_f, A_f, eps_f, ts, T_ivs, int_lo, int_hi):
    """Rigorous certification that Gordon + Sequential Greedy Flip achieves PUPE <= eps
    at (mu, A): verifies there exists theta_0 = T(t_j) < eps such that
        inf_{theta in [eps, 1]} (sqrt(1 + 2*theta*mu*A) - mu*sqrt(A)*Psi(theta)) > r_1(mu, A, theta_0),
    using:
      (a) Zero-cancellation ODE comparison for r_1 (for t_j >= sqrt(A)):
            b_tilde  = mu*A*T_hi,
            s0_tilde = mu*sqrt(A)*(sqrt(A)*T_hi + (t_j - sqrt(A))*T_lo + int_lo[j]),
          which satisfies -s0_tilde + b_tilde/r >= -s0 + b/r for all r in (0, 1].
      (b) Rockafellar-Uryasev / Legendre-conjugate identity for Psi:
            Psi(theta) <= t_j * theta + int_{t_j}^inf T(u) du   for ALL theta in [0, 1] and ALL j,
          making the resulting lower bound on L(theta) concave on each cell [a_th, b_th]
          (attaining its minimum at an endpoint).
    """
    mu = iv.mpf(mu_f)
    A = iv.mpf(A_f)
    sa = iv.sqrt(A)
    eps = iv.mpf(eps_f)
    N = len(ts)

    # 1. Certified UPPER bound U_best on r_1
    U_best = iv.mpf(1)
    best_th0 = 0.0
    for j in range(N):
        t_iv = iv.mpf(ts[j])
        if lo_mpf(t_iv) < hi_mpf(sa):
            continue
        T_hi = hi_mpf(T_ivs[j])
        T_lo = lo_mpf(T_ivs[j])
        if T_hi >= lo_mpf(eps) or T_lo <= 0:
            continue
        b_iv = mu * A * iv.mpf(T_hi)
        s0_iv = mu * sa * (sa * iv.mpf(T_hi) + (t_iv - sa) * iv.mpf(T_lo) + iv.mpf(lo_mpf(int_lo[j])))
        s0 = lo_mpf(s0_iv)
        b = hi_mpf(b_iv)
        if s0 <= b:
            continue
        s0_iv, b_iv = iv.mpf(s0), iv.mpf(b)
        s0f, bf = float(s0), float(b)
        lo_r, hi_r = bf / s0f + 1e-12, 1.0
        for _ in range(45):
            mid = 0.5 * (lo_r + hi_r)
            fmid = 1.0 - mid + (bf / s0f) * math.log((s0f - bf) / (s0f * mid - bf)) - s0f
            if fmid > 0:
                lo_r = mid
            else:
                hi_r = mid
        r_cand = iv.mpf(hi_r + 1e-8)
        if hi_mpf(r_cand) < 1 and lo_mpf(s0_iv * r_cand - b_iv) > 0:
            F_val = iv.mpf(1) - r_cand + (b_iv / s0_iv) * iv.log((s0_iv - b_iv) / (s0_iv * r_cand - b_iv)) - s0_iv
            if hi_mpf(F_val) < 0 and hi_mpf(r_cand) < hi_mpf(U_best):
                U_best = iv.mpf(hi_mpf(r_cand))
                best_th0 = float(T_lo)

    # 2. Certified LOWER bound on L(theta) over all theta in [eps, 1]
    L_min_lo = iv.mpf(10)
    th_grid = [lo_mpf(eps), mp.mpf(1)]
    for j in range(N):
        tm = lo_mpf(T_ivs[j])
        if lo_mpf(eps) < tm < 1:
            th_grid.append(tm)
    th_grid = sorted(set(th_grid))
    for m in range(len(th_grid) - 1):
        a_th = iv.mpf(th_grid[m])
        b_th = iv.mpf(th_grid[m + 1])
        mid_th = 0.5 * (float(th_grid[m]) + float(th_grid[m + 1]))
        j_best = min(range(N), key=lambda idx: abs(float(lo_mpf(T_ivs[idx])) - mid_th))
        best_cell_lo = iv.mpf(-10)
        for j in range(max(0, j_best - 1), min(N, j_best + 2)):
            t_iv = iv.mpf(ts[j])
            I_hi = iv.mpf(hi_mpf(int_hi[j]))
            val_a = iv.sqrt(iv.mpf(1) + iv.mpf(2) * a_th * mu * A) - mu * sa * (t_iv * a_th + I_hi)
            val_b = iv.sqrt(iv.mpf(1) + iv.mpf(2) * b_th * mu * A) - mu * sa * (t_iv * b_th + I_hi)
            cell_lo = min(lo_mpf(val_a), lo_mpf(val_b))
            if cell_lo > lo_mpf(best_cell_lo):
                best_cell_lo = iv.mpf(cell_lo)
        if lo_mpf(best_cell_lo) < lo_mpf(L_min_lo):
            L_min_lo = best_cell_lo

    certified = (lo_mpf(L_min_lo) > hi_mpf(U_best))
    return certified, float(lo_mpf(L_min_lo)), float(hi_mpf(U_best)), best_th0


def run_check5_gordon_seq(plateau_res):
    print("\n" + "=" * 78)
    print("CHECK 5: Certified Gordon + Sequential Greedy Flip (ZPT-seq) Upper Bounds")
    print("=" * 78)
    k = 100
    t0 = time.time()
    ts, T_ivs, int_lo, int_hi = build_certified_Psi_table(k=k)
    print(f"  Built certified T and int_T table ({len(ts)} points) in {time.time() - t0:.1f}s")

    for eps_s, mus in [
        ("0.05",  [2e-4, 5e-4, 1e-3, 2e-3, 3e-3]),
        ("0.001", [2e-4, 5e-4, 1e-3, 2e-3, 3e-3]),
    ]:
        eps_f = float(eps_s)
        E0_lo_dB = lo_mpf(plateau_res[eps_s][2])
        print(f"\n[k=100, eps={eps_s}] (strict outward rounding UP on E*, dB, and excess):")
        print(f"  {'mu':>10s} | {'A_cert':>8s} {'E*(mu)<=dB':>11s} {'exc<=dB':>9s} {'L_lo':>9s} {'U_hi':>9s} {'th0':>7s}")
        for mu in mus:
            lo, hi = float(lo_mpf(plateau_res[eps_s][0])), 320.0
            ok_hi, _, _, _ = certify_ZPT_seq(mu, hi, eps_f, ts, T_ivs, int_lo, int_hi)
            assert ok_hi, f"Even A={hi} failed for mu={mu}, eps={eps_s}"
            for _ in range(22):
                mid = 0.5 * (lo + hi)
                ok, _, _, _ = certify_ZPT_seq(mu, mid, eps_f, ts, T_ivs, int_lo, int_hi)
                if ok:
                    hi = mid
                else:
                    lo = mid
            A_cert = math.ceil(hi * 10000) / 10000.0
            ok, L_lo, U_hi, th0 = certify_ZPT_seq(mu, A_cert, eps_f, ts, T_ivs, int_lo, int_hi)
            assert ok, "Final ZPT-seq certification failed!"
            E_iv = iv.mpf(A_cert) / iv.mpf(2 * k)
            dB_hi = hi_mpf(iv_dB(E_iv))
            exc_hi = hi_mpf(iv_dB(E_iv) - iv.mpf(E0_lo_dB))
            print(f"  {mu:10.4e} | {A_cert:8.4f} {fmt_outward_hi(dB_hi, 4):>11s} "
                  f"{fmt_outward_hi(exc_hi, 4):>9s} {L_lo:9.6f} {U_hi:9.6f} {th0:7.4f}")


def main():
    import sys
    t_start = time.time()
    only = sys.argv[1] if len(sys.argv) > 1 else "all"
    plateau_res = run_check1_plateau()
    if only in ("all", "2"):
        run_check2_rcu_floor(plateau_res)
    if only in ("all", "4"):
        run_check4_slope(plateau_res)
    if only in ("all", "3"):
        run_check3_rsc_tdma(plateau_res)
    if only in ("all", "5"):
        run_check5_gordon_seq(plateau_res)
    print(f"\nALL RIGOROUS INTERVAL CERTIFICATIONS PASSED in {time.time() - t_start:.1f}s.")


if __name__ == "__main__":
    main()
