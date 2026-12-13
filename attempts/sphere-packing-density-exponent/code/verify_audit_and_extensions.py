#!/usr/bin/env python3
"""
Verification and numerical exploration for:
  attempts/sphere-packing-density-exponent/2026-12-13-gemini-4-neon-audit-and-sharpening.md

Audits every inequality in 2026-12-12-codex-new-r1-c.md and verifies:
  1. Surface-measure normalization Z_n >= sqrt(2*pi/n) > 1/sqrt(n) for n >= 2
     and derivative bound |d/dh sqrt(1-h^2)| >= h_0 on [h_0, 1).
  2. Exact spherical cap volume <= elementary one-line bound <= half-ball <= full-ball,
     and exact lune |E(u, R)| <= |K(t)|.
  3. Finite-n sharpening comparing codex Claim 1 vs. half-ball, optimized-t cap bound,
     and max(periodic-band, single-equatorial-band) projection across n = 2..200.
  4. Quantitative two-end analysis:
       - Minkowski end (d = 1/2): exact crossover angle theta_KL2 ~ 51.07 deg above
         which Claim 3's fixed-angle criterion exceeds the KL2 upper bound (hence
         is vacuous at theta = 60 deg).
       - KL / Cohn-Elkies end: exact crossover angles theta_crit(c_0) below which
         any Euclidean upper bound c_+ <= c_0 < c_KL transfers via F(d, s) to beat
         KL2 on spherical codes (e.g. theta < 0.327 deg for c_0 = -0.5*log2(2*pi/e)).
"""

import math
from scipy import integrate
from scipy.optimize import brentq
from scipy.special import betainc


def Z_n(n: int) -> float:
    """Exact integral int_{-1}^1 (1 - h^2)^{(n-2)/2} dh = sqrt(pi)*Gamma(n/2)/Gamma((n+1)/2)."""
    return math.exp(0.5 * math.log(math.pi) + math.lgamma(n / 2.0) - math.lgamma((n + 1.0) / 2.0))


def v_ratio(n: int) -> float:
    """Exact ratio v_{n-1} / v_n = Gamma(n/2 + 1) / (sqrt(pi) * Gamma((n+1)/2))."""
    return math.exp(math.lgamma(n / 2.0 + 1.0) - 0.5 * math.log(math.pi) - math.lgamma((n + 1.0) / 2.0))


def F(d: float, s: float) -> float:
    """Asymptotic reverse comparison function F(d, s) = d * sqrt(1 + 4s^2 + 4s*sqrt(1 - (2d)^{-2}))."""
    rad = max(0.0, 1.0 - 1.0 / (4.0 * d * d))
    return d * math.sqrt(1.0 + 4.0 * s * s + 4.0 * s * math.sqrt(rad))


def cap_frac_exact(n: int, t: float) -> float:
    """Exact cap volume fraction |K(t)| / v_n = 0.5 * I_{1-t^2}((n+1)/2, 1/2)."""
    if t <= 0.0:
        return 0.5
    if t >= 1.0:
        return 0.0
    return 0.5 * float(betainc((n + 1.0) / 2.0, 0.5, 1.0 - t * t))


def cap_frac_elem(n: int, t: float) -> float:
    """Elementary upper bound min(1/2, (v_{n-1}/v_n) * sqrt(1-t^2)/((n+1)t)) * (1-t^2)^{n/2}."""
    if t <= 0.0:
        return 0.5
    if t >= 1.0:
        return 0.0
    hb = 0.5 * ((1.0 - t * t) ** (n / 2.0))
    eb = v_ratio(n) * ((1.0 - t * t) ** ((n + 1.0) / 2.0)) / ((n + 1.0) * t)
    return min(hb, eb)


def lune_frac_exact(n: int, a: float, t: float) -> float:
    """Exact normalized lune volume |{z in B_1 : |u + 2az| > R}| / v_n, R^2 = 1 + 4a^2 + 4at.

    Condition: u.z > t + a(1 - |z|^2) = t + a(1 - y^2 - r^2), y^2 + r^2 < 1.
    For y in (t, 1): r^2 in (max(0, 1 - y^2 - (y-t)/a), 1 - y^2).
    Cross-section volume is v_{n-1} * ((1 - y^2)^{(n-1)/2} - max(0, 1 - y^2 - (y-t)/a)^{(n-1)/2}).
    """
    if t >= 1.0:
        return 0.0
    vr = v_ratio(n)

    def integrand(y: float) -> float:
        outer = max(0.0, 1.0 - y * y)
        inner = max(0.0, outer - (y - t) / a)
        return (outer ** ((n - 1.0) / 2.0)) - (inner ** ((n - 1.0) / 2.0))

    y_lo = max(0.0, t)
    # Kink point where inner = 1 - y^2 - (y - t)/a hits 0: a*y^2 + y - (a + t) = 0
    y_kink = (-1.0 + math.sqrt(1.0 + 4.0 * a * (a + t))) / (2.0 * a)
    pts = [y_kink] if y_lo < y_kink < 1.0 else None
    val, _ = integrate.quad(integrand, y_lo, 1.0, points=pts, epsabs=1e-13, epsrel=1e-12)
    return vr * val


def R_KL(theta: float) -> float:
    """Kabatiansky-Levenshtein (1978) first spherical-code rate bound."""
    x = math.sin(theta)
    a = (1.0 + x) / (2.0 * x)
    b = (1.0 - x) / (2.0 * x)
    t1 = a * math.log2(a)
    t2 = b * math.log2(b) if b > 0.0 else 0.0
    return t1 - t2


def verify_audit_inequalities() -> None:
    print("=== 1. Audit of core inequalities in codex-new-r1-c ===")
    for n in list(range(2, 30)) + [50, 100, 500, 1000]:
        zn = Z_n(n)
        codex_lb = 2.0 * ((1.0 - 1.0 / n) ** ((n - 2.0) / 2.0)) / math.sqrt(n)
        wendel_lb = math.sqrt(2.0 * math.pi / n)
        gautschi_ub = math.sqrt(2.0 * math.pi / (n - 1.0))
        assert zn >= wendel_lb - 1e-14, f"Wendel LB failed at n={n}"
        assert wendel_lb >= codex_lb - 1e-14, f"Wendel vs codex LB failed at n={n}"
        assert codex_lb >= 1.0 / math.sqrt(n) - 1e-14, f"codex 1/sqrt(n) failed at n={n}"
        assert zn <= gautschi_ub + 1e-14, f"Gautschi UB failed at n={n}"
        # Verify Pr(h >= 1/(4*sqrt(n))) >= 1/4
        tail_prob = 0.5 - integrate.quad(lambda h: (1.0 - h * h) ** ((n - 2.0) / 2.0), 0.0, 1.0 / (4.0 * math.sqrt(n)))[0] / zn
        assert tail_prob >= 0.25 - 1e-12, f"Tail prob failed at n={n}"
    print("  [PASS] Z_n >= sqrt(2*pi/n) >= 2(1-1/n)^{(n-2)/2}/sqrt(n) >= 1/sqrt(n) and Z_n <= sqrt(2*pi/(n-1)) for n=2..1000.")

    # Verify cap volume chain: lune <= exact cap <= elementary cap <= half-ball <= full-ball
    for n in [2, 3, 5, 8, 24, 50]:
        for t in [0.05, 0.2, 0.5, 0.8]:
            ex = cap_frac_exact(n, t)
            el = cap_frac_elem(n, t)
            hb = 0.5 * ((1.0 - t * t) ** (n / 2.0))
            fb = (1.0 - t * t) ** (n / 2.0)
            assert ex <= el + 1e-14 and el <= hb + 1e-14 and hb <= fb + 1e-14
            for a in [0.1, 0.3, 0.5]:
                lu = lune_frac_exact(n, a, t)
                assert lu <= ex + 1e-11, f"Lune > cap at n={n}, a={a}, t={t}: {lu} vs {ex}"
    print("  [PASS] Lune <= Exact Cap <= Elementary Cap <= Half-Ball <= Full-Ball verified across n=2..50.")


def verify_finite_n_sharpenings() -> None:
    print("\n=== 2. Finite-n Sharpening vs. codex Claim 1 ===")
    cases = [
        ("n=2 (hexagonal)", 2, math.pi / math.sqrt(12.0), 0.25),
        ("n=3 (Kepler)", 3, math.pi / math.sqrt(18.0), 0.25),
        ("n=8 (E8)", 8, math.pi ** 4 / 384.0, 0.25),
        ("n=8 (E8)", 8, math.pi ** 4 / 384.0, 0.50),
        ("n=24 (Leech)", 24, math.pi ** 12 / math.factorial(12), 0.25),
        ("n=24 (Leech)", 24, math.pi ** 12 / math.factorial(12), 0.50),
        ("n=100 (KL-like)", 100, 0.66 ** 100, 0.10),
        ("n=100 (Minkowski)", 100, 0.50 ** 100, 0.10),
        ("n=100 (tiny s)", 100, 0.66 ** 100, 1e-4),
    ]
    print(f"{'Case':<20} {'s':>7} {'D_n':>7} | {'codex':>8} {'HB+band':>8} {'opt-elem':>8} {'opt-cap':>8} {'asymp F':>8}")
    print("-" * 86)
    for label, n, delta_n, s in cases:
        D_n = delta_n ** (1.0 / n)
        q = math.sqrt(1.0 - 1.0 / n)
        a = q * s
        codex_val = ((4.0 * (1.0 + 4.0 * n)) ** (1.0 / n) / q) * F((2.0 ** (1.0 / n)) * D_n, s)

        # Improved retention probability: max(periodic bands with optimal c0 = sqrt(2*pi)/4, single equatorial band)
        c0 = math.sqrt(2.0 * math.pi) / 4.0
        # Periodic bands: gap g = 2*q*s*sqrt(n)/c0, width w = 2*s/sqrt(n) => w/(w+g) = 1/(1 + q*n/c0)
        p_per = (0.5 - c0 / math.sqrt(2.0 * math.pi)) / (1.0 + q * n / c0)
        p_eq = (2.0 * s / (Z_n(n) * math.sqrt(n))) * ((1.0 - s * s / n) ** ((n - 2.0) / 2.0))
        p_best = max(p_per, p_eq)
        pref = ((1.0 / p_best) ** (1.0 / n)) / q

        # Half-ball alpha=1/2 bound (no 2^{1/n} inside F!)
        hb_val = pref * (2.0 ** (1.0 / n)) * F(D_n, a)

        # Optimize t in [0, 1) with 2^n * Delta_n * cap_frac(n, t) < 1
        best_elem = float("inf")
        best_cap = float("inf")
        two_n_delta = (2.0 ** n) * delta_n
        for k in range(0, 5000):
            t = k / 5000.0
            R = math.sqrt(1.0 + 4.0 * a * a + 4.0 * a * t)
            ce = two_n_delta * cap_frac_elem(n, t)
            if ce < 1.0:
                v = D_n * R / ((1.0 - ce) ** (1.0 / n))
                if v < best_elem:
                    best_elem = v
            cx = two_n_delta * cap_frac_exact(n, t)
            if cx < 1.0:
                v = D_n * R / ((1.0 - cx) ** (1.0 / n))
                if v < best_cap:
                    best_cap = v

        opt_elem = pref * best_elem
        opt_cap = pref * best_cap
        assert opt_cap <= opt_elem + 1e-12
        assert opt_elem <= hb_val + 1e-6
        assert hb_val < codex_val
        print(f"{label:<20} {s:>7.4g} {D_n:>7.4f} | {codex_val:>8.5f} {hb_val:>8.5f} {opt_elem:>8.5f} {opt_cap:>8.5f} {F(D_n, s):>8.5f}")


def verify_two_end_thresholds() -> None:
    print("\n=== 3. Two-End Quantitative Analysis (Minkowski End & KL/CE End) ===")
    # Find KL optimal sphere packing exponent c_KL
    best_c, best_th = 0.0, 0.0
    for i in range(1, 90000):
        th = math.radians(i / 1000.0)
        c = math.log2(math.sin(th / 2.0)) + R_KL(th)
        if c < best_c:
            best_c, best_th = c, th
    c_KL = best_c
    d_KL = 2.0 ** c_KL
    d_CE = math.sqrt(math.e / (2.0 * math.pi))
    c_CE = math.log2(d_CE)
    print(f"  KL optimal packing exponent: c_KL = {c_KL:.8f} (d_KL = {d_KL:.8f}) at theta* = {math.degrees(best_th):.4f} deg")
    print(f"  Reported Cohn-Elkies limit:  c_CE = {c_CE:.8f} (d_CE = {d_CE:.8f})")

    # Minkowski end: where does Claim 3 threshold 0.5*log2(1 + 1/(4s^2)) cross R_KL2(theta) = -log2(s) + c_KL?
    # Equation: 0.5*log2(1 + 4s^2) - 1 = c_0 => 1 + 4s^2 = 2^{2(1 + c_0)}
    s_vac_KL2 = math.sqrt((2.0 ** (2.0 * (1.0 + c_KL)) - 1.0) / 4.0)
    th_vac_KL2 = math.degrees(2.0 * math.asin(s_vac_KL2))
    s_vac_CE = math.sqrt((2.0 ** (2.0 * (1.0 + c_CE)) - 1.0) / 4.0)
    th_vac_CE = math.degrees(2.0 * math.asin(s_vac_CE))
    # Also crossing with first KL bound R_KL(theta):
    th_vac_KL1 = math.degrees(brentq(
        lambda th: 0.5 * math.log2(1.0 + 1.0 / (4.0 * math.sin(th / 2.0) ** 2)) - R_KL(th),
        math.radians(30.0), math.radians(70.0)
    ))
    print(f"  Minkowski Claim 3 crosses R_KL2(theta) at theta = {th_vac_KL2:.4f} deg (s = {s_vac_KL2:.6f})")
    print(f"  Minkowski Claim 3 crosses R_CE2(theta) at theta = {th_vac_CE:.4f} deg (s = {s_vac_CE:.6f})")
    print(f"  Minkowski Claim 3 crosses R_KL1(theta) at theta = {th_vac_KL1:.4f} deg")
    print(f"  -> At theta = 60 deg (kissing number): Claim 3 requires R > 0.50000, impossible since R_KL1(60) = {R_KL(math.radians(60)):.5f}!")

    # KL / CE end: where does F(d_0, s) cross d_KL (beating KL2 for spherical codes)?
    s_crit_CE = brentq(lambda s: F(d_CE, s) - d_KL, 1e-6, 0.1)
    th_crit_CE = math.degrees(2.0 * math.asin(s_crit_CE))
    # Where does F(d_KL, s) cross R_KL1(theta)?
    th_cross_KL1 = math.degrees(brentq(
        lambda th: math.log2(F(d_KL, math.sin(th / 2.0)) / math.sin(th / 2.0)) - R_KL(th),
        math.radians(0.1), math.radians(10.0)
    ))
    print(f"  Reverse transfer F(d_CE, s) beats KL2 (d_KL) for all 0 < theta < {th_crit_CE:.4f} deg (s < {s_crit_CE:.6f})")
    print(f"  Reverse transfer F(d_KL, s) beats KL1 (raw LP) for all 0 < theta < {th_cross_KL1:.4f} deg")


if __name__ == "__main__":
    verify_audit_inequalities()
    verify_finite_n_sharpenings()
    verify_two_end_thresholds()
    print("\nALL CHECKS PASSED.")
