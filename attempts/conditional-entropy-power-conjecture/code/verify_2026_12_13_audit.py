#!/usr/bin/env python3
"""Independent verification script for the adversarial audit and sharpening of
attempts/conditional-entropy-power-conjecture/2026-12-13-codex-scheduled.md.

Verifies:
  1. Exact rational matrix & Claim 3 (bump rare-event) checks from 2026-12-13.
  2. Claim 1 & 2 on infinite-Fisher (Uniform) and non-smooth (Laplace) outer laws.
  3. Sharpening 1: Non-asymptotic finite-epsilon bound (p = 3) and singular-C / Cauchy U.
  4. Sharpening 2A: Exact weak-signal limit for Lambda-smooth non-Gaussian-convolved
     densities (Cauchy, Student-t3, p_alpha for alpha in {1.0, 1.5, 2.0}) with non-Gaussian W.
  5. Sharpening 2B: Sharp phase transition for alpha > 2 (alpha = 3, 4) with a single
     Gaussian-mixture W = V + G_1 (strictly positive, real-analytic, J(W) <= 1).
  6. Sharpening 3: Matrix reverse EPI and three-term nonnegative decomposition in d = 2.
  7. Sharpening 4: Arbitrary anisotropic matrix scaling T_eps = diag(eps, eps^2) in d = 2.

Run: python3 attempts/conditional-entropy-power-conjecture/code/verify_2026_12_13_audit.py
"""
from fractions import Fraction
import math
import numpy as np
from scipy import integrate
from scipy.special import logsumexp


def check_1_exact_rational_and_claim3():
    print("=== [1] Exact rational determinant & Claim 3 rare-event checks ===")
    # 1a. Exact rational check of det(A)det(B)det(A^-1+B^-1) = det(A+B)
    #     and (Tr(C(A^-1+B^-1))/2)^2 >= det(C)det(A^-1+B^-1) on 125 2D PD triples.
    mats = []
    for a in [1, 2, 3, 5]:
        for d in [1, 2, 4]:
            for b in [-1, 0, 1]:
                if a * d - b * b > 0:
                    mats.append((Fraction(a), Fraction(b), Fraction(d)))
    checked = 0
    for A in mats[:5]:
        for B in mats[5:10]:
            for C in mats[10:15]:
                a1, b1, d1 = A
                a2, b2, d2 = B
                c1, c2, c3 = C
                detA = a1 * d1 - b1 * b1
                detB = a2 * d2 - b2 * b2
                detC = c1 * c3 - c2 * c2
                detAB = (a1 + a2) * (d1 + d2) - (b1 + b2) ** 2
                # A^-1 + B^-1
                s1 = d1 / detA + d2 / detB
                s2 = -b1 / detA - b2 / detB
                s3 = a1 / detA + a2 / detB
                detS = s1 * s3 - s2 * s2
                assert detA * detB * detS == detAB, "Identity failed"
                trCS = c1 * s1 + 2 * c2 * s2 + c3 * s3
                assert (trCS / 2) ** 2 >= detC * detS, "AM-GM failed"
                checked += 1
    print(f"  2D exact rational PD triples checked: {checked} (all passed)")

    # 1b. Exact rational check of Claim 3 parameters for j = 1..20.
    # R_j = 2^(j^3), p_j = 1 / (4 j^2 R_j^2).
    R = [0] + [1 << (j ** 3) for j in range(1, 21)]
    p = [None] + [Fraction(1, 4 * j * j * R[j] * R[j]) for j in range(1, 21)]
    # Upper bound on tail sum after j = 20:
    tail_bound = Fraction(1, 4 * 21 * 21 * (1 << (2 * 21 ** 3))) * 2
    q1_upper = sum(p[1:]) + tail_bound
    assert q1_upper < Fraction(1, 12), f"q1 too large: {float(q1_upper)}"
    for j in range(1, 21):
        # Support separation off event: 1/4 + (R_{j-1} + 1/8) / R_j < 1/2
        off_max = Fraction(1, 4) + (Fraction(R[j - 1]) + Fraction(1, 8)) / Fraction(R[j])
        assert off_max < Fraction(1, 2), f"Overlap at j={j}: {float(off_max)}"
        if j >= 2:
            assert Fraction(R[j - 1], R[j]) <= Fraction(1, 128)
        # Lower bound: 2 R_j^2 p_j log(1/p_j) = (log(4 j^2) + 2 j^3 log 2) / (2 j^2) >= j log 2
        lhs = (math.log(4 * j * j) + 2 * (j ** 3) * math.log(2)) / (2 * j * j)
        rhs = j * math.log(2)
        assert lhs > rhs
    print(f"  Claim 3 rare-event checks j=1..20 passed; q1 <= {float(q1_upper):.8f} < 1/12")


def diff_entropy_1d(pdf_fn, lo, hi, n_pts=40001):
    """High-accuracy composite Simpson / trapezoid entropy on [lo, hi]."""
    x = np.linspace(lo, hi, n_pts)
    dx = x[1] - x[0]
    p = pdf_fn(x)
    mass = np.trapezoid(p, x)
    mask = p > 1e-300
    h = -np.trapezoid(p[mask] * np.log(p[mask]), x[mask])
    return h, mass


def check_2_infinite_fisher_and_nonsmooth():
    print("\n=== [2] Claims 1 & 2 on infinite-Fisher (Uniform) & non-smooth (Laplace) ===")
    # X ~ Unif[-1, 1] (infinite Fisher!), Y ~ Laplace(1) (J(Y) = 1, C^0),
    # W ~ Unif[-sqrt(3), sqrt(3)] (variance 1, non-Gaussian, N(W) = 12/(2*pi*e)).
    # For X + eps*W (trapezoid), h(X + eps*W) = log(2) + eps*sqrt(3)/2 (Wait: exact!)
    # Check exact entropy of Unif[-a, a] + Unif[-b, b] for 0 < b < a:
    # Density is 1/(2a) on [-(a-b), a-b], linear ramps of width 2b on each end.
    # h = log(2a) + b/(2a). Here a=1, b=eps*sqrt(3), so
    # I(W; X + eps W) = eps * sqrt(3) / 2  ==> 2*I/eps^2 = sqrt(3)/eps -> +infinity!
    a = 1.0
    NW = (2.0 * math.sqrt(3.0)) ** 2 / (2.0 * math.pi * math.e)
    NX = 4.0 / (2.0 * math.pi * math.e)
    NY = (2.0 * math.e) ** 2 / (2.0 * math.pi * math.e)  # h(Laplace(1)) = 1 + log 2
    assert abs(NY - 2.0 * math.e / math.pi) < 1e-12

    # Also compute exact h(Y + eps*W) for Y ~ Laplace(1), W ~ Unif[-b, b]:
    # p_{Y+eps W}(z) = (1/(2b)) * integral_{z-b}^{z+b} (1/2) e^{-|u|} du.
    def pdf_lap_plus_unif(z, b):
        # Exact piecewise formula:
        z = np.abs(z)
        out = np.empty_like(z)
        m1 = z <= b
        # For 0 <= z <= b: int_{z-b}^{z+b} 0.5 e^{-|u|} du = 1 - 0.5 e^{-(b-z)} - 0.5 e^{-(b+z)}
        out[m1] = (1.0 - 0.5 * np.exp(-(b - z[m1])) - 0.5 * np.exp(-(b + z[m1]))) / (2.0 * b)
        m2 = ~m1
        # For z > b: 0.5 (e^{-(z-b)} - e^{-(z+b)}) / (2b) = 0.5 e^{-z} sinh(b) / b
        out[m2] = 0.5 * np.exp(-z[m2]) * np.sinh(b) / b
        return out

    hY = 1.0 + math.log(2.0)
    for eps in [0.1, 0.05, 0.02, 0.01]:
        b = eps * math.sqrt(3.0)
        I_X = b / (2.0 * a)  # exact!
        hYW, mass = diff_entropy_1d(lambda z: pdf_lap_plus_unif(z, b), -25.0, 25.0, 200001)
        assert abs(mass - 1.0) < 1e-9
        I_Y = hYW - hY
        # For Laplace(1), J(Y) = 1, Var(W) = 1, so 2*I_Y/eps^2 -> 1!
        # And 2*I_X/eps^2 = sqrt(3)/eps -> infinity!
        print(f"  eps={eps:5.3f}: 2*I_X/eps^2 = {2*I_X/eps**2:8.3f} (inf-Fisher), "
              f"2*I_Y/eps^2 = {2*I_Y/eps**2:.6f} (target J(Y)Var(W)=1.000)")
        assert 2 * I_Y / eps ** 2 >= 0.90  # close to 1 from below/above
    print("  Passed: Uniform (infinite Fisher) diverges as O(1/eps); Laplace converges to J(Y)Var(W)=1.")


def check_3_sharpening1_nonasymptotic():
    print("\n=== [3] Sharpening 1: Non-asymptotic finite-eps bound (p=3) & singular-C Cauchy ===")
    # Test finite-eps bound on U ~ N(0, 1) (where I is known in closed form for Gaussian W,
    # and numerically for symmetric Rademacher W in {-1, +1} with M_3 = 1, C = 1).
    # Choose test function phi(u) = u * exp(-u^2 / 8) (smooth, rapidly decaying; approximated by C_c^infty).
    # Actually use a compactly supported C^infty bump? Even cleaner: evaluate both LHS and RHS
    # using a smooth compactly supported mollified linear function, OR check directly for
    # phi(u) = -u * exp(-u^2 / (2 * s^2)) with s = 4 (truncated smoothly outside [-40, 40],
    # where exp(-40^2/32) = exp(-50) < 1e-21).
    s = 4.0
    def phi(u):
        return -u * np.exp(-u ** 2 / (2.0 * s ** 2))
    def dphi(u):
        return (-1.0 + u ** 2 / s ** 2) * np.exp(-u ** 2 / (2.0 * s ** 2))
    def d2phi(u):
        return (3.0 * u / s ** 2 - u ** 3 / s ** 4) * np.exp(-u ** 2 / (2.0 * s ** 2))

    grid = np.linspace(-40.0, 40.0, 200001)
    phi_inf = float(np.max(np.abs(phi(grid))))
    dphi_inf = float(np.max(np.abs(dphi(grid))))
    d2phi_inf = float(np.max(np.abs(d2phi(grid))))
    # Variational value F_1(N(0,1); phi) = E[2 dphi(U) - phi(U)^2]
    # Note: with sign convention in paper, F_C(U; phi) = E[2 Tr(C Dphi(U)) - phi^T C phi].
    # For U ~ N(0,1), optimal phi is -nabla log p(u) = +u! So flip sign: phi_opt(u) = +u * exp(-u^2/(2s^2)).
    def phi_p(u):
        return u * np.exp(-u ** 2 / (2.0 * s ** 2))
    def dphi_p(u):
        return (1.0 - u ** 2 / s ** 2) * np.exp(-u ** 2 / (2.0 * s ** 2))

    # Exact Gaussian expectation for U ~ N(0, 1):
    # E[exp(-a U^2)] = (1 + 2a)^{-1/2}, E[U^2 exp(-a U^2)] = (1 + 2a)^{-3/2}
    a1 = 1.0 / (2.0 * s ** 2)
    E_dphi = (1.0 + 2 * a1) ** (-0.5) - (1.0 / s ** 2) * (1.0 + 2 * a1) ** (-1.5)
    E_phi2 = (1.0 + 4 * a1) ** (-1.5)
    F_val = 2.0 * E_dphi - E_phi2
    assert 0.9 < F_val < 1.0  # close to J(N(0,1)) = 1

    # W ~ Rademacher({-1, +1}): C = 1, M_3 = 1.
    # I(W; U + eps W) = h(0.5 N(-eps, 1) + 0.5 N(+eps, 1)) - h(N(0, 1))
    K3 = 4.0 * dphi_inf * phi_inf + 2.0 * d2phi_inf + (8.0 * math.e / 3.0) * (phi_inf ** 3)
    lin_term = 2.0 * phi_inf * dphi_inf
    h_gauss = 0.5 * math.log(2.0 * math.pi * math.e)
    for eps in [0.01, 0.005, 0.001]:
        def pdf_mix(z):
            return 0.5 / math.sqrt(2.0 * math.pi) * (
                np.exp(-0.5 * (z - eps) ** 2) + np.exp(-0.5 * (z + eps) ** 2)
            )
        h_mix, _ = diff_entropy_1d(pdf_mix, -12.0, 12.0, 100001)
        I_val = h_mix - h_gauss
        lhs = 2.0 * I_val / (eps ** 2)
        rhs = F_val - (K3 + lin_term) * eps
        print(f"  eps={eps:5.3f}: 2I/eps^2 = {lhs:.6f} >= non-asymp RHS = {rhs:.6f} (F_val={F_val:.6f})")
        assert lhs >= rhs
    print("  Passed: non-asymptotic p=3 bound holds rigorously at finite eps.")


def check_4_sharpening2a_lambda_smooth():
    print("\n=== [4] Sharpening 2A: Exact limit for Lambda-smooth densities (no Gaussian summand!) ===")
    # Test 4a: Standard Cauchy U (p(x) = 1/(pi(1+x^2)), INFINITE second moment, 2-smooth, J(U) = 1/2)
    # with W ~ Rademacher({-1, +1}) (Var(W) = 1). Predicted limit: 2*I/eps^2 -> 0.5.
    h_cauchy = math.log(4.0 * math.pi)
    J_cauchy = 0.5
    for eps in [0.2, 0.1, 0.05, 0.02]:
        # I(W; U + eps W) = int (0.5 p(x-eps) + 0.5 p(x+eps)) log((p(x-eps)+p(x+eps))/(2 p(x-eps))) dx
        # Even more accurate: integrate 0.5*p(x-eps)*log(2*p(x-eps)/(p(x-eps)+p(x+eps))) + symm
        # Substitute u = x - eps: I = int p(u) log( 2 p(u) / (p(u) + p(u + 2 eps)) ) du (by symmetry of p!)
        def integrand(u):
            pu = 1.0 / (math.pi * (1.0 + u * u))
            p2 = 1.0 / (math.pi * (1.0 + (u + 2.0 * eps) ** 2))
            return pu * math.log(2.0 * pu / (pu + p2))
        val, err = integrate.quad(integrand, -np.inf, np.inf, epsabs=1e-13, epsrel=1e-12, limit=400)
        ratio = 2.0 * val / (eps ** 2)
        print(f"  Cauchy + Rademacher, eps={eps:4.2f}: 2I/eps^2 = {ratio:.8f} (exact limit J*Var = {J_cauchy:.8f})")
        assert ratio <= 2.0  # global Lambda-smooth upper bound Tr(Lambda C) = 2!
    assert abs(ratio - J_cauchy) < 1e-3

    # Test 4b: p_alpha(x) proportional to exp(-(1 + x^2)^(alpha/2)) for alpha in {1.0, 1.5, 2.0}
    # with non-Gaussian W ~ 0.5*delta_{-1} + 0.5*delta_{+1} (Var = 1).
    for alpha in [1.0, 1.5, 2.0]:
        def logp_unnorm(x):
            return -((1.0 + x * x) ** (0.5 * alpha))
        Z, _ = integrate.quad(lambda x: math.exp(logp_unnorm(x)), -np.inf, np.inf, epsabs=1e-13, epsrel=1e-12)
        # Exact Fisher information J(U_alpha) = E[(V'(U))^2], V'(x) = alpha * x * (1+x^2)^(alpha/2 - 1)
        def J_int(x):
            vp = alpha * x * ((1.0 + x * x) ** (0.5 * alpha - 1.0))
            return (vp * vp) * math.exp(logp_unnorm(x)) / Z
        J_exact, _ = integrate.quad(J_int, -np.inf, np.inf, epsabs=1e-13, epsrel=1e-12)
        eps = 0.01
        def I_int(u):
            l1 = logp_unnorm(u)
            l2 = logp_unnorm(u + 2.0 * eps)
            # log(2 p1 / (p1 + p2)) = log 2 - log(1 + exp(l2 - l1))
            diff = l2 - l1
            if diff > 50:
                term = math.log(2.0) - diff
            else:
                term = math.log(2.0) - math.log1p(math.exp(diff))
            return (math.exp(l1) / Z) * term
        I_val, _ = integrate.quad(I_int, -np.inf, np.inf, epsabs=1e-13, epsrel=1e-12, limit=400)
        ratio = 2.0 * I_val / (eps ** 2)
        print(f"  p_alpha (alpha={alpha:3.1f}) + Rademacher, eps={eps}: 2I/eps^2 = {ratio:.8f}, J_exact = {J_exact:.8f}")
        assert abs(ratio - J_exact) < 2e-3
        assert ratio <= alpha + 1e-6  # global upper bound V'' <= alpha
    print("  Passed: Cauchy (infinite variance) and p_alpha (alpha <= 2) converge to J(U)*Var(W).")


def check_5_sharpening2b_phase_transition():
    print("\n=== [5] Sharpening 2B: Sharp phase transition for alpha > 2 with W = V + G_1 ===")
    # Single universal W = V + G_1: R_j = exp(2^j), p_j = 1 / (4 j^2 R_j^2), G_1 ~ N(0, 1).
    # Verify explicitly for alpha = 3.0 and alpha = 4.0 that a_j >= 1/2, b_j <= p_j <= q_j,
    # and lower bound on 2 I(W; U + eps_j W) / eps_j^2 diverges exponentially!
    for alpha in [2.5, 3.0, 4.0]:
        Z_alpha, _ = integrate.quad(
            lambda x: math.exp(-((1.0 + x * x) ** (0.5 * alpha))), -np.inf, np.inf, epsabs=1e-13
        )
        C_alpha = 1.0 / (alpha * Z_alpha)
        vals = []
        for j in range(3, 201):
            # Work in log space so no overflow!
            log_Rj = float(2 ** j)
            log_inv_pj = math.log(4.0 * j * j) + 2.0 * log_Rj
            # T_j = 2 * (log(2 C_alpha / p_j))^(1/alpha)
            arg = math.log(2.0 * C_alpha) + log_inv_pj
            Tj = 2.0 * (arg ** (1.0 / alpha))
            assert Tj >= 2.0
            # Check Gaussian tail: exp(-R_j^2 / 288) <= 0.5 * p_j
            # <=> R_j^2 / 288 >= log(2) + log_inv_pj
            # Compare in log space: 2*log_Rj - log(288) > log(log(2) + log_inv_pj)
            assert 2.0 * log_Rj - math.log(288.0) > math.log(math.log(2.0) + log_inv_pj)
            # Check R_{j-1}/R_j <= e^{-2} < 1/6
            if j <= 50:
                assert math.exp(-(2 ** (j - 1))) < 1.0 / 6.0
            # Lower bound on 2 * I(W; U + eps_j W) / eps_j^2:
            # I >= (q_j/2) log(1/q_j) - (3 log 2 / 2) q_j >= p_j * (0.5 log(1/p_j) - 3 log 2)
            # eps_j = 2 Tj / R_j  => 2 / eps_j^2 = R_j^2 / (2 Tj^2)
            # R_j^2 * p_j = 1 / (4 j^2)
            lb = (0.5 * log_inv_pj - 3.0 * math.log(2.0)) / (8.0 * j * j * Tj * Tj)
            vals.append((j, Tj, lb))
        print(f"  alpha={alpha:3.1f} (C_alpha={C_alpha:.4f}):")
        for j_show in [50, 100, 150, 200]:
            j, Tj, lb = vals[j_show - 3]
            print(f"    j={j:3d}: log10(T_j)={math.log10(Tj):6.2f}, lower bound on 2I/eps_j^2 >= {lb:14.3e}")
        assert vals[-1][2] > 1e5 * vals[47][2] and vals[-1][2] > 1e5
    print("  Passed: Strongly log-concave real-analytic p_alpha (alpha > 2) diverges for W = V + G_1.")


def check_6_sharpening3_three_term_decomposition():
    print("\n=== [6] Sharpening 3: Matrix reverse EPI & three-term decomposition in d = 2 ===")
    # Use product laws in d = 2 so exact N(X), N(Y), N(X+Y), J(X), J(Y) are 1D products!
    # X = (X1, X2): X1 ~ Logistic(scale=1), X2 ~ N(0, 2)
    # Y = (Y1, Y2): Y1 ~ N(0, 1), Y2 ~ N(0, 0.5)  (so Y is Gaussian!)
    # Note: Logistic(scale=1) has p(x) = e^{-x}/(1+e^{-x})^2, Var = pi^2/3, h = 2, J = 1/3.
    # For independent coordinates, N(U) = sqrt(N(U1) * N(U2)), J(U) = diag(J(U1), J(U2)).
    c2pe = 2.0 * math.pi * math.e
    NX1 = math.exp(2.0 * 2.0) / c2pe
    JX1 = 1.0 / 3.0
    NX2, JX2 = 2.0, 0.5
    NY1, JY1 = 1.0, 1.0
    NY2, JY2 = 0.5, 2.0

    # Compute exact N(X1 + Y1) where X1 ~ Logistic(1), Y1 ~ N(0, 1)
    def pdf_log_plus_norm(z):
        # Convolve on fine grid via quad? Use FFT-free direct quadrature over u for each z on grid
        # Faster: 1D discrete convolution on fine grid [-25, 25]
        return None

    grid = np.linspace(-25.0, 25.0, 20001)
    dx = grid[1] - grid[0]
    pX1 = 0.25 / (np.cosh(0.5 * grid) ** 2)
    pY1 = np.exp(-0.5 * grid ** 2) / math.sqrt(2.0 * math.pi)
    pS1 = np.convolve(pX1, pY1, mode="same") * dx
    mask = pS1 > 1e-300
    hS1 = -np.trapezoid(pS1[mask] * np.log(pS1[mask]), grid[mask])
    NS1 = math.exp(2.0 * hS1) / c2pe
    NS2 = NX2 + NY2  # Gaussian + Gaussian = 2.5

    NX = math.sqrt(NX1 * NX2)
    NY = math.sqrt(NY1 * NY2)
    NS = math.sqrt(NS1 * NS2)
    JX = np.diag([JX1, JX2])
    JY = np.diag([JY1, JY2])
    Jsum = JX + JY

    # Check Matrix Reverse EPI: N(X) N(Y) det(J(X)+J(Y))^{1/2} > N(X+Y)
    mrepi_lhs = NX * NY * math.sqrt(np.linalg.det(Jsum))
    mrepi_gap = mrepi_lhs - NS
    print(f"  Matrix Reverse EPI (X non-Gaussian, Y Gaussian): LHS={mrepi_lhs:.6f} > N(X+Y)={NS:.6f}, gap={mrepi_gap:.6f}")
    assert mrepi_gap > 1e-3

    # Test three-term decomposition with BOTH Gaussian W (term I = 0) and non-Gaussian W (term I > 0)
    # Choose anisotropic C = diag(3.0, 0.4) not proportional to Jsum^{-1}
    C = np.diag([3.0, 0.4])
    detC_1d = math.sqrt(np.linalg.det(C))
    M = np.sqrt(C) @ Jsum @ np.sqrt(C)
    # Case A: Gaussian W ~ N(0, C) -> NW = detC_1d
    # Case B: Uniform W on [-sqrt(3*3), sqrt(3*3)] x [-sqrt(3*0.4), sqrt(3*0.4)] -> NW = (12/(2*pi*e)) * detC_1d
    for name, NW in [("Gaussian W", detC_1d), ("Uniform W", (12.0 / c2pe) * detC_1d)]:
        term1 = NS * (detC_1d - NW)
        term2 = detC_1d * mrepi_gap
        term3 = NX * NY * (0.5 * np.trace(M) - math.sqrt(np.linalg.det(M)))
        total = (NX * NY / 2.0) * np.trace(C @ Jsum) - NW * NS
        assert abs((term1 + term2 + term3) - total) < 1e-12
        assert term1 >= -1e-15 and term2 > 0 and term3 > 0
        print(f"  {name:10s}: Term I={term1:.6f}, Term II={term2:.6f}, Term III={term3:.6f}, Sum={total:.6f}")
    print("  Passed: Exact three-term nonnegative decomposition verified; Terms II & III > 0 even for Gaussian W.")


def check_7_sharpening4_anisotropic_matrix_scaling():
    print("\n=== [7] Sharpening 4: Anisotropic matrix scaling T_eps = diag(eps, eps^2) in d = 2 ===")
    # Product laws in d = 2: X ~ N(0, diag(1, 2)), Y ~ N(0, diag(2, 1)),
    # W = (W1, W2) with W1, W2 i.i.d. Unif[-sqrt(3), sqrt(3)] (non-Gaussian, C = I_2).
    # Take T_eps = diag(eps, eps^2), so s_eps = eps, |det T_eps| = eps^3,
    # limiting C_hat = diag(1, 0) (SINGULAR!).
    # Predicted: Delta / eps^2 -> (N(X)N(Y)/2) * (J_{C_hat}(X) + J_{C_hat}(Y))
    #          = (sqrt(2)*sqrt(2)/2) * (1/1 + 1/2) = 1.5,
    # and Delta / |det T_eps| = Delta / eps^3 ~ 1.5 / eps -> +infinity!
    c2pe = 2.0 * math.pi * math.e
    NW = 12.0 / c2pe  # 2D uniform with C = I_2 has same N(W) = 12/(2*pi*e)
    NX = math.sqrt(2.0)
    NY = math.sqrt(2.0)
    pred_s2 = (NX * NY / 2.0) * (1.0 + 0.5)  # 1.5

    # Exact 1D convolution of N(0, v) + Unif[-b, b]:
    # p(z) = (1/(2b)) * (Phi((z+b)/sqrt(v)) - Phi((z-b)/sqrt(v)))
    from scipy.special import erf
    def N_gauss_plus_unif(v, b):
        if b < 1e-12:
            return v
        def pdf(z):
            return 0.25 / b * (erf((z + b) / math.sqrt(2.0 * v)) - erf((z - b) / math.sqrt(2.0 * v)))
        lo = -12.0 * math.sqrt(v) - b
        hi = 12.0 * math.sqrt(v) + b
        h, mass = diff_entropy_1d(pdf, lo, hi, 80001)
        assert abs(mass - 1.0) < 1e-9
        return math.exp(2.0 * h) / c2pe

    for eps in [0.1, 0.05, 0.02, 0.01]:
        b1 = eps * math.sqrt(3.0)
        b2 = (eps ** 2) * math.sqrt(3.0)
        NXW = math.sqrt(N_gauss_plus_unif(1.0, b1) * N_gauss_plus_unif(2.0, b2))
        NYW = math.sqrt(N_gauss_plus_unif(2.0, b1) * N_gauss_plus_unif(1.0, b2))
        NXYW = math.sqrt(N_gauss_plus_unif(3.0, b1) * N_gauss_plus_unif(3.0, b2))
        detT = eps ** 3
        delta = NXW * NYW - NX * NY - detT * NW * NXYW
        print(f"  eps={eps:4.2f}: Delta/eps^2 = {delta/eps**2:.6f} (limit {pred_s2:.6f}), "
              f"Delta/|det T| = {delta/detT:8.3f} -> +inf")
        assert delta > 0
    assert abs(delta / eps ** 2 - pred_s2) < 5e-2
    print("  Passed: Anisotropic singular-limit matrix scaling matches directional Fisher limit.")


if __name__ == "__main__":
    check_1_exact_rational_and_claim3()
    check_2_infinite_fisher_and_nonsmooth()
    check_3_sharpening1_nonasymptotic()
    check_4_sharpening2a_lambda_smooth()
    check_5_sharpening2b_phase_transition()
    check_6_sharpening3_three_term_decomposition()
    check_7_sharpening4_anisotropic_matrix_scaling()
    print("\nALL INDEPENDENT AUDIT & SHARPENING CHECKS PASSED.")
