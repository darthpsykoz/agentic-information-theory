"""Independent audit and exact-rational certificates for symmetric q-stability high-noise bounds.

This script independently verifies:
1. All exact rational inequalities in 2026-12-13-codex-scheduled.md and
   2026-12-14-codex-scheduled.md (using independent series truncations).
2. Spot-checks of 2026-12-12-codex-new-r1-f.md, including the odd-lattice
   inversion sign convention (sinh(lambda - ia) vs sinh(lambda + ia)) and
   the joint-limit exponent -(nu+1)(nu+2)D/3.
3. Exact rational certificates (fractions.Fraction, zero floating-point trust
   in assertions) for three new sharpenings:
   - Theorem 1: Sharpened fourth-power Rademacher constant C = 47/100 (from 7/10)
     and adaptive Fourier bound C_F(b_0).
   - Theorem 2: Gaussian-phase cutoff lowered from c >= 5 to c >= 17/5 = 3.4
     via the exact Jensen entropy inequality and piecewise-linear tangent bounds.
   - Theorem 3: Complementary small-c dictator phase on 0 < c <= 3/2 (leading-order
     and exact finite-q dimension-uniform dictator optimality for all real q >= q_0).
"""

from fractions import Fraction as F
import math
from math import comb, factorial


# ---------------------------------------------------------------------------
# Exact rational transcendental enclosures
# ---------------------------------------------------------------------------

def atan_inv_bounds(inv: int, pairs: int) -> tuple[F, F]:
    """Enclose arctan(1/inv) via alternating Gregory series (2*pairs terms)."""
    assert inv >= 2 and pairs >= 1
    n = 2 * pairs
    lo = sum((F((-1) ** k, (2 * k + 1) * inv ** (2 * k + 1)) for k in range(n)), F(0))
    hi = lo + F(1, (2 * n + 1) * inv ** (2 * n + 1))
    return lo, hi


def pi_bounds() -> tuple[F, F]:
    """Machin's formula pi = 16*atan(1/5) - 4*atan(1/239) with outward rounding."""
    a5_lo, a5_hi = atan_inv_bounds(5, 8)
    a239_lo, a239_hi = atan_inv_bounds(239, 4)
    return 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo


PI_LO, PI_HI = pi_bounds()
MU_LO = F(7978845, 10**7)
MU_HI = F(7978846, 10**7)
assert MU_LO**2 * PI_HI < 2 < MU_HI**2 * PI_LO


def exp_bounds(x: F, terms: int = 30) -> tuple[F, F]:
    """Enclose exp(x) for x >= 0 using Taylor partial sum and geometric tail."""
    assert x >= 0
    lo = sum((x**k / factorial(k) for k in range(terms)), F(0))
    first_omitted = x**terms / factorial(terms)
    ratio = x / (terms + 1)
    assert ratio < 1
    hi = lo + first_omitted / (1 - ratio)
    return lo, hi


def cosh_bounds(x: F, pairs: int = 20) -> tuple[F, F]:
    """Enclose cosh(x) for x >= 0 using even Taylor terms and geometric tail."""
    assert x >= 0
    lo = sum((x ** (2 * k) / factorial(2 * k) for k in range(pairs)), F(0))
    first_omitted = x ** (2 * pairs) / factorial(2 * pairs)
    ratio = x**2 / ((2 * pairs + 1) * (2 * pairs + 2))
    assert ratio < 1
    hi = lo + first_omitted / (1 - ratio)
    return lo, hi


def log_lower(y: F, terms: int = 40) -> F:
    """Strict rational lower bound on log(y) for y >= 1 via 2*atanh((y-1)/(y+1))."""
    assert y >= 1
    z = (y - 1) / (y + 1)
    return 2 * sum((z ** (2 * k + 1) / (2 * k + 1) for k in range(terms)), F(0))


def sqrt_lower_rational(x: F, scale: int = 10**7) -> F:
    """Certified rational lower bound s > 0 with s^2 < x."""
    assert x > 0
    # Compute integer square root of floor(x * scale^2) using exact integer math
    num = (x.numerator * (scale * scale)) // x.denominator
    r = math.isqrt(num)
    if F(r, scale) ** 2 >= x:
        r -= 1
    s = F(r, scale)
    assert s > 0 and s**2 < x
    return s


# ---------------------------------------------------------------------------
# Section 1: Independent Audit of 2026-12-13 and 2026-12-14
# ---------------------------------------------------------------------------

def audit_2026_12_13() -> int:
    """Re-verify Claim 2 rational certificates in 2026-12-13-codex-scheduled.md."""
    checks = 0

    def maj_exp_bounds(m: int, c: F) -> tuple[F, F]:
        bm = F(comb(m - 1, (m - 1) // 2), 2 ** (m - 1))
        lo, hi = cosh_bounds(c * bm, 22)
        return lo**m, hi**m

    def gauss_exp_bounds(c: F) -> tuple[F, F]:
        lo, _ = exp_bounds(c * c / PI_HI, 28)
        _, hi = exp_bounds(c * c / PI_LO, 28)
        return lo, hi

    # Golden ratio exact root check for h_1 = h_3: cosh(c/2) = (1 + sqrt(5))/2
    phi_lo, phi_hi = F(161803398, 10**8), F(161803399, 10**8)
    assert (2 * phi_lo - 1) ** 2 < 5 < (2 * phi_hi - 1) ** 2
    assert cosh_bounds(F("2.1225") / 2)[1] < phi_lo
    assert cosh_bounds(F("2.1226") / 2)[0] > phi_hi
    checks += 3

    # Crossings 1/3, 3/5, 5/inf
    for left, right, lo, hi in [
        (1, 3, F("2.1225"), F("2.1226")),
        (3, 5, F("2.1733"), F("2.1734")),
        (5, None, F("2.1764"), F("2.1765")),
    ]:
        r_lo = maj_exp_bounds(right, lo) if right else gauss_exp_bounds(lo)
        r_hi = maj_exp_bounds(right, hi) if right else gauss_exp_bounds(hi)
        assert maj_exp_bounds(left, lo)[0] > r_lo[1]
        assert maj_exp_bounds(left, hi)[1] < r_hi[0]
        checks += 2

    # Exclude odd widths 7..23 at c0 = 2.1764
    c0 = F("2.1764")
    g_lo, _ = gauss_exp_bounds(c0)
    for m in range(7, 25, 2):
        assert maj_exp_bounds(m, c0)[1] < g_lo
        checks += 1

    # Tail bound for m >= 25 and recurrence check for W_m
    k_lo, k_hi = F("3.015"), F("3.016")
    assert k_lo < 2 * c0**2 / PI_HI and 2 * c0**2 / PI_LO < k_hi
    b25 = 1 + F(1, 50) + F(1, 8 * 25**2)
    quad_coeff = F(1, 8) - k_lo / 6 + 2 * k_hi**2 * b25**3 / 45
    assert 0 < quad_coeff < 25 * (k_lo / 6 - F(1, 2))
    checks += 3

    # Algebraic identities for A_m and B_m tested for odd m in 1..51
    for m in range(1, 52, 2):
        rm = F(m * (m + 2), (m + 1) ** 2)
        Am, Am2 = 1 + F(1, 2 * m), 1 + F(1, 2 * (m + 2))
        Bm, Bm2 = Am + F(1, 8 * m**2), Am2 + F(1, 8 * (m + 2) ** 2)
        assert Am2 - rm * Am == F(1, 2 * (m + 2) * (m + 1) ** 2)
        assert rm * Bm - Bm2 == F(3 * m + 8, 8 * m * (m + 1) ** 2 * (m + 2) ** 2)
    checks += 2
    return checks


def audit_2026_12_14() -> int:
    """Re-verify all scalar rational inequalities in 2026-12-14-codex-scheduled.md."""
    checks = 0
    assert F(25, 8) < PI_LO < PI_HI < F(22, 7)
    assert F(79, 100) < MU_LO < MU_HI < F(4, 5)
    assert PI_HI**2 < 10
    checks += 3

    b0, C0 = F(3, 5), F(7, 10)
    assert F(1, 2) < 4 * C0 * b0**3
    assert F(3, 4) * b0 + F(1, 4) / b0 - C0 * b0**4 < F(79, 100)
    assert PI_LO / (2 * b0) > F(13, 5)
    assert exp_bounds(F(169, 50), 12)[0] > 25
    assert 2 * F(16, 25) ** 5 * F(13, 5) / 25 < F(3, 125)
    assert F(25, 128) + F(3, 125) + F(12, 25) < C0
    checks += 6

    assert F(39, 128) * PI_HI < 1
    mu_lo = F(79, 100)
    s2_lo, s2_hi = F(1414, 1000), F(1415, 1000)
    assert s2_lo**2 < 2 < s2_hi**2
    assert mu_lo * (4 - s2_lo) / 7 < F(3, 8)
    r_lo, r_hi = F(611, 1000), F(612, 1000)
    assert r_lo < mu_lo * (4 + s2_lo) / 7 and mu_lo * (4 + s2_hi) / 7 < r_hi
    for xl, xr in [(F(3, 8), F(3, 8)), (r_lo, r_hi)]:
        assert xl * ((mu_lo - xr) ** 2 / 2 + xl**2 / 12) > F(1, 35)
    assert F(25, 35) > C0 and F(7, 10) ** 3 * 25 / 12 > C0
    checks += 7
    return checks


def spotcheck_2026_12_12() -> None:
    """Numerical spot-check of 2026-12-12-codex-new-r1-f.md (sign convention + exponent)."""
    # Odd-lattice inversion check for m = 5, t = 3/5 (four +1 bits, one -1 bit), r = 0.6
    m, r = 5, 0.6
    d = 1.0 - r * r
    m_plus, m_minus = 4, 1
    t = (m_plus - m_minus) / m
    lam = 0.5 * math.asinh(2.0 * r * t / d)
    Kt = 0.5 * math.log(1.0 + d * math.sinh(lam) ** 2) - t * math.atanh(r * math.tanh(lam))
    J = -Kt

    # Exact distribution of S = sum Y_i
    p_keep = (1.0 + r) / 2.0
    p_flip = (1.0 - r) / 2.0
    dist = {}
    for k1 in range(m_plus + 1):
        p1 = comb(m_plus, k1) * (p_keep**k1) * (p_flip ** (m_plus - k1))
        for k2 in range(m_minus + 1):
            p2 = comb(m_minus, k2) * (p_flip**k2) * (p_keep ** (m_minus - k2))
            s = 2 * (k1 + k2) - m
            dist[s] = dist.get(s, 0.0) + p1 * p2

    ex_exact = sum(p for s, p in dist.items() if s < 0)
    lhs = math.exp(m * J) * ex_exact
    # Positive-side weighted sum sum_{s>0} e^{-2 lam s} P(S=s) * e^{mJ}
    pos_side = math.exp(m * J) * sum(math.exp(-2 * lam * s) * p for s, p in dist.items() if s > 0)

    # Trapezoidal quadrature on [-pi/2, pi/2] (exact to machine precision for periodic analytic integrand)
    N = 400
    da = math.pi / N
    int_minus = 0.0 + 0.0j
    int_plus = 0.0 + 0.0j
    for j in range(N):
        a = -0.5 * math.pi + (j + 0.5) * da
        # Standard characteristic function chi(a) = E_tilde[e^{i a S}]
        chi = math.exp(m * J) * sum(
            math.exp(-lam * s) * complex(math.cos(a * s), math.sin(a * s)) * p
            for s, p in dist.items()
        )
        int_minus += (chi / (complex(math.sinh(lam) * math.cos(a), -math.cosh(lam) * math.sin(a)))) * da
        int_plus += (chi / (complex(math.sinh(lam) * math.cos(a), +math.cosh(lam) * math.sin(a)))) * da
    int_minus /= 2.0 * math.pi
    int_plus /= 2.0 * math.pi

    assert abs(int_minus.real - lhs) < 1e-13 and abs(int_minus.imag) < 1e-13
    assert abs(int_plus.real - pos_side) < 1e-13 and abs(int_plus.real - lhs) > 1e-3
    print(
        f"2026-12-12 sign-convention check (m=5, t=3/5, r=0.6): "
        f"e^(mJ)*e_x = {lhs:.10f}, int with sinh(lam-ia) = {int_minus.real:.10f}, "
        f"int with sinh(lam+ia) = {int_plus.real:.10f} (matches positive-side sum {pos_side:.10f})"
    )


# ---------------------------------------------------------------------------
# Section 2: Certified Rational Upper Bound for Adaptive Fourier Constant C_F(b_0)
# ---------------------------------------------------------------------------

def C_fourier_upper(b0: F) -> F:
    """Exact rational upper bound on C_F(b0) for b0 in (0, 1).

    C_F(b0) = mu / (12*(1 - b0^2)^(3/2))
            + 2*(2/pi)^5 * t0 * exp(-t0^2/2)
            + 2*mu * (1/6 + 3*(pi^2 - 8)/pi^4 * b0^2),
    where t0 = pi / (2*b0) > 1.
    """
    assert 0 < b0 < 1
    s_lo = sqrt_lower_rational(1 - b0**2)
    c1 = MU_HI / (12 * s_lo**3)

    t0_lo = PI_LO / (2 * b0)
    assert t0_lo > 1
    exp_lo, _ = exp_bounds(t0_lo**2 / 2, 32)
    c2 = 2 * (2 / PI_LO) ** 5 * t0_lo / exp_lo

    K_hi = 3 * (PI_HI**2 - 8) / (PI_LO**4)
    c3 = 2 * MU_HI * (F(1, 6) + K_hi * b0**2)
    return c1 + c2 + c3


# ---------------------------------------------------------------------------
# Section 3: Exact Rational Certificate for Theorem 1 (C = 47/100)
# ---------------------------------------------------------------------------

def certify_theorem1() -> int:
    """Certify E|sum b_i X_i| <= mu + (47/100) sum b_i^4 for all sum b_i^2 = 1."""
    checks = 0
    b0 = F(5, 8)
    C_new = F(47, 100)

    # 1. Elementary cosine inequality margin: (pi/2)^2 < 112/15
    assert (PI_HI / 2) ** 2 < F(112, 15)
    checks += 1

    # 2. For b_* <= 5/8: C_F(5/8) < 47/100
    cf_58 = C_fourier_upper(b0)
    assert cf_58 < C_new
    checks += 1

    # 3. For b_* in [5/8, 1]: g(u) = 3u/4 + 1/(4u) - (47/100)u^4
    #    g''(u) = 1/(2u^3) - (141/25)u^2 is strictly decreasing; negative at u = 5/8 => g'' < 0 on [5/8, 1]
    assert F(1, 2) / (b0**3) < F(141, 25) * (b0**2)
    #    g'(5/8) = 3/4 - 1/(4*(5/8)^2) - (47/25)*(5/8)^3 < 0 => g strictly decreasing on [5/8, 1]
    assert F(3, 4) - F(1, 4) / (b0**2) - 4 * C_new * (b0**3) < 0
    #    g(5/8) < MU_LO < mu
    assert F(3, 4) * b0 + F(1, 4) / b0 - C_new * (b0**4) < MU_LO
    checks += 3

    # 4. Elementary FKN constant check for b_* <= 5/8: mu + (47/100)*(5/8)^2 < 982/1000
    assert MU_HI + C_new * (b0**2) < F(982, 1000)
    checks += 1

    print(
        f"Theorem 1 certified: C_F(5/8) <= {float(cf_58):.6f} < 47/100 = 0.47 "
        f"(slashing 7/10 = 0.70 by 32.9%). [{checks} exact checks]"
    )
    return checks


# ---------------------------------------------------------------------------
# Section 4: Exact Rational Certificate for Theorem 2 (Gaussian Phase c >= 17/5)
# ---------------------------------------------------------------------------

def psi_and_deriv_lower(th: F, N: int = 50) -> tuple[F, F]:
    """Strict lower bounds on psi(th) and psi'(th) from positive power series."""
    p = sum((th ** (k - 1) / (2 * k * (2 * k - 1)) for k in range(2, N + 1)), F(0))
    d = sum(((k - 1) * th ** (k - 2) / (2 * k * (2 * k - 1)) for k in range(2, N + 1)), F(0))
    return p, d


def certify_theorem2() -> int:
    """Certify Gaussian phase V(c) = c^2/pi, O(q^-2) gap, and rigidity for c >= 17/5 = 3.4."""
    checks = 0
    c_star = F(17, 5)
    x0 = F(39, 100)
    alpha = F(76, 100)
    C_glob = F(47, 100)

    # Regime 1: 0 <= x <= 39/100 via Cauchy-Schwarz (x - x^2/2 < 1/pi)
    assert (x0 - x0**2 / 2) * PI_HI < 1
    checks += 1

    # Regime 2: x >= 76/100 via b_* <= 1/(alpha * c_star) and I(s) >= s^2/2 + s^4/12
    b_hi = 1 / (alpha * c_star)
    C_hi = C_fourier_upper(b_hi)
    kappa_lo = F(1, 12) - C_hi / (alpha**3 * c_star**2)
    assert kappa_lo > 0
    checks += 1

    # Regime 3: 39/100 <= x <= 76/100 via exact Jensen entropy + tangent lower bounds on psi(th)
    thetas = [F(k, 20) for k in range(19)] + [F(97, 100), F(99, 100), F(1, 1)]
    psi_lo = []
    dpsi_lo = []
    for th in thetas[:-1]:
        p, d = psi_and_deriv_lower(th, N=50)
        psi_lo.append(p)
        dpsi_lo.append(d)

    M = 37  # width 0.01 subintervals covering [0.39, 0.76]
    min_margin = F(100)
    for j in range(M):
        xa = x0 + (alpha - x0) * j / M
        xb = x0 + (alpha - x0) * (j + 1) / M
        b_cap = 1 / (xa * c_star)
        C_use = min(C_glob, C_fourier_upper(b_cap)) if b_cap < F(5, 8) else C_glob
        y_hi = C_use / (c_star**2 * xa)

        max_surplus = F(0)
        for m in range(len(thetas) - 1):
            ta, tb = thetas[m], thetas[m + 1]
            v_a = y_hi * ta - xa**2 * psi_lo[m]
            v_b = y_hi * tb - xa**2 * (psi_lo[m] + dpsi_lo[m] * (tb - ta))
            if v_a > max_surplus:
                max_surplus = v_a
            if v_b > max_surplus:
                max_surplus = v_b

        quad_lo = (MU_LO - xb) ** 2 / 2
        margin = quad_lo - max_surplus
        assert margin > 0
        if margin < min_margin:
            min_margin = margin
        checks += 1

    print(
        f"Theorem 2 certified for c >= 17/5 = 3.4: "
        f"kappa_lo(3.4) >= {float(kappa_lo):.6f} > 0, "
        f"min middle-interval gap >= {float(min_margin):.6f} * c^2 > 0. "
        f"[{checks} exact checks]"
    )
    return checks


# ---------------------------------------------------------------------------
# Section 5: Exact Rational Certificate for Theorem 3 (Dictator Phase 0 < c <= 3/2)
# ---------------------------------------------------------------------------

def certify_theorem3() -> int:
    """Certify small-c dictator phase D(s) <= log cosh(c) with uniform gap on 0 < c <= 3/2."""
    checks = 0

    # Part 1: 0 < c <= 27/20 = 1.35 using b_cut = 47/100 (pure quadratic bound)
    b1 = F(47, 100)
    C_b1 = C_fourier_upper(b1)
    alpha_b1 = MU_HI + C_b1 * (b1**2)
    h_b1 = F(3, 4) * b1 + F(1, 4) / b1
    c1 = F(27, 20)
    ratio1_lo = log_lower(cosh_bounds(c1, 20)[0], 40) / (c1**2)
    assert alpha_b1**2 / 2 < ratio1_lo
    assert h_b1**2 / 2 < ratio1_lo
    checks += 2

    # Part 2: 27/20 <= c <= 3/2 = 1.50 using b_cut = 1/2 (k = 3) on 3 subintervals
    b2 = F(1, 2)
    C_b2 = C_fourier_upper(b2)
    A_hi = MU_HI + C_b2 / 4
    min_margin = F(100)

    for ca, cb in [(F(27, 20), F(7, 5)), (F(7, 5), F(29, 20)), (F(29, 20), F(3, 2))]:
        ratio_lo = log_lower(cosh_bounds(cb, 20)[0], 40) / (cb**2)
        # Case B1 branch 1 (max = 0): mu^2/2 = 1/pi < ratio_lo
        assert 1 / PI_LO < ratio_lo

        # Case B1 branch 2: strictly concave F_hi(t) = A_hi*t - t^2/2 - ca^2*t^4/48
        def F_hi(t: F) -> F:
            return A_hi * t - t**2 / 2 - ca**2 * t**4 / 48

        def dF_hi(t: F) -> F:
            return A_hi - t - ca**2 * t**3 / 12

        ta = F(78, 100)
        while dF_hi(ta + F(1, 200)) > 0:
            ta += F(1, 200)
        tb = ta + F(1, 200)
        assert dF_hi(ta) > 0 > dF_hi(tb)
        B1_ub = F_hi(ta) + dF_hi(ta) * (tb - ta)
        assert B1_ub < ratio_lo

        # Case B2: strictly concave g(u) = (7/4)*u - 2*u^2 - ca^2*u^4/12
        def g(u: F) -> F:
            return F(7, 4) * u - 2 * u**2 - ca**2 * u**4 / 12

        def dg(u: F) -> F:
            return F(7, 4) - 4 * u - ca**2 * u**3 / 3

        ua = F(40, 100)
        while dg(ua + F(1, 200)) > 0:
            ua += F(1, 200)
        ub = ua + F(1, 200)
        assert dg(ua) > 0 > dg(ub)
        B2_ub = g(ua) + dg(ua) * (ub - ua)
        assert B2_ub < ratio_lo

        min_margin = min(min_margin, ratio_lo - B1_ub, ratio_lo - B2_ub)
        checks += 5

    # Also verify tanh(3/2) > 3/4 (so c/2 < tanh(c) for all c in (0, 3/2])
    # tanh(x) = sinh(x)/cosh(x) > 1/2 * x <=> 2 sinh(x) > x cosh(x).
    # At x = 3/2: check sinh(3/2) > (3/4)*cosh(3/2).
    x = F(3, 2)
    sinh_lo = sum((x ** (2 * k + 1) / factorial(2 * k + 1) for k in range(15)), F(0))
    _, cosh_hi = cosh_bounds(x, 15)
    assert sinh_lo > F(3, 4) * cosh_hi
    checks += 1

    print(
        f"Theorem 3 certified for 0 < c <= 3/2: "
        f"min Case-B gap >= {float(min_margin):.6f} * c^2 > 0, "
        f"tanh(3/2) > 3/4. [{checks} exact checks]"
    )
    return checks


def main() -> None:
    c13 = audit_2026_12_13()
    c14 = audit_2026_12_14()
    print(f"Independent audit of 2026-12-13 ({c13} exact checks) and 2026-12-14 ({c14} exact checks): PASSED.")
    spotcheck_2026_12_12()
    t1 = certify_theorem1()
    t2 = certify_theorem2()
    t3 = certify_theorem3()
    total = c13 + c14 + t1 + t2 + t3
    print(f"ALL {total} EXACT RATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
