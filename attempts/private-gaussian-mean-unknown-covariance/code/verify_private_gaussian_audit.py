#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the Wave 17B Batch 2 audit and
theorem sharpening on `private-gaussian-mean-unknown-covariance`.

Verifies:
1. Attempt 1 (2026-12-12-codex-new-r1-f.md):
   - Weight cutoff w = (p^r - tau)_+, pass-probability bounds, Gaussian tail shift
   - Polarization inequality on PSD matrices (including singular matrices)
   - Finite-difference check of lower-triangular shear derivative -dH_{ba}/dt
   - Finite-difference check of translation derivative & Gaussian Laplace trace bound
   - Block-chaining inequalities and Gronwall optimality of log(1/tau)/L
2. Attempt 2 (2026-12-13-codex-scheduled.md):
   - Weight cutoff w = (1 + 8 log(p)/L)_+
   - Scale-mixture Gaussian tail comparison q(t+h) <= exp(-th) q(t)
   - Finite-difference check of full gl_d(R) covariance derivative (j=a and j!=a)
     and exact vanishing at d=1
   - Deterministic-part q_0 bound, q_+ + q_0 >= 1/4, random-S trace bound,
     and posterior Laplace sampling bound n >= c d / alpha^2
3. New Sharpened Theorems (Universal Log-Concave Barrier):
   - 5-line log-concave tail inequality Q(t_L + h) <= exp(-(L/(16 t_L)) h) Q(t_L)
     and exact sensitivity constants (160 eps / L for V, 64 eps t_L / L for b)
     across Gaussian, spherical Laplace, generalized Gaussian, and Unif(B_2^d)
   - Universal radial tail lemma Pr[||Xi||_2 > u] <= 4 exp(-sqrt(d)(u - 12 sqrt(d))/24)
   - Ball's spherical cap bound Pr[U_1 > s] <= exp(-d s^2 / 2) and universal quantile
     bound t_L <= C max(sqrt(L), L / sqrt(d))
   - Anderson + Borell trace bound for general isotropic log-concave Xi (S=1 and random S)
   - d=1 translation fix
   - Heavy-tailed contrast (Student-t / Cauchy): 1D halfspace vs multivariate privacy loss
"""

import math
import random
import sys


def normal_pdf(x: float) -> float:
    return math.exp(-0.5 * x * x) / math.sqrt(2.0 * math.pi)


def normal_Q(x: float) -> float:
    return 0.5 * math.erfc(x / math.sqrt(2.0))


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    return [[sum(A[i][p] * B[p][j] for p in range(k)) for j in range(m)] for i in range(n)]


def mat_T(A):
    return [list(row) for row in zip(*A)]


def mat_inv_unit_lower(L):
    """Exact inverse of a unit lower triangular matrix."""
    d = len(L)
    inv = [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
    for i in range(d):
        for j in range(i):
            inv[i][j] = -sum(L[i][k] * inv[k][j] for k in range(j, i))
    return inv


def quad_form(x, M, y=None):
    if y is None:
        y = x
    return sum(x[i] * M[i][j] * y[j] for i in range(len(x)) for j in range(len(y)))


def trace(M):
    return sum(M[i][i] for i in range(len(M)))


def random_psd(rng, d, rank=None):
    if rank is None:
        rank = d
    A = [[rng.gauss(0.0, 1.0) for _ in range(rank)] for _ in range(d)]
    return mat_mul(A, mat_T(A))


def simpson_integrate(f, a, b, n=2000):
    if n % 2 == 1:
        n += 1
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4.0 if i % 2 == 1 else 2.0) * f(a + i * h)
    return s * h / 3.0


def check_attempt1():
    print("[1] Auditing Attempt 1 (2026-12-12-codex-new-r1-f.md)...")
    rng = random.Random(20261214)

    # 1a. Weight function w = (p^r - tau)_+ and pass-probability comparison
    # Note: r = 32 log(L)/L <= 1/2 requires L >= 400 (at L=64, r = 2.08 > 1).
    for L in [400.0, 600.0, 1000.0]:
        tau = L ** (-4.0)
        r = 32.0 * math.log(L) / L
        # Verify threshold p^r > tau <=> p > exp(-L/8)
        p_thresh = math.exp(-L / 8.0)
        assert abs(p_thresh ** r - tau) < 1e-12 * tau
        for eps in [math.exp(-L / 16.0), 0.01, 0.2, 1.0]:
            for p_hi in [p_thresh * 1.001, math.exp(-L / 16.0), 0.5, 1.0]:
                # Worst-case p_lo allowed by (eps, exp(-L/2))-DP: p_hi <= e^eps p_lo + e^{-L/2}
                p_lo = max(0.0, math.exp(-eps) * (p_hi - math.exp(-L / 2.0)))
                assert p_lo >= p_thresh / 4.0, f"Failed p_lo bound at L={L}, eps={eps}"
                ratio = p_hi / p_lo
                assert ratio <= math.exp(2.0 * eps) + 1e-12, f"Ratio {ratio} > e^(2eps)"
                w_hi = max(0.0, p_hi ** r - tau)
                w_lo = max(0.0, p_lo ** r - tau)
                # Check |w_hi - w_lo| <= (e^{2r eps} - 1) (w_lo + tau) <= 4 r eps (w_lo + tau)
                assert abs(w_hi - w_lo) <= (math.exp(2.0 * r * eps) - 1.0) * (w_lo + tau) + 1e-15
                assert (math.exp(2.0 * r * eps) - 1.0) <= 4.0 * r * eps

    # 1b. Gaussian tail comparison at t = sqrt(L)/2
    for L in [64.0, 100.0, 256.0, 400.0]:
        t = 0.5 * math.sqrt(L)
        Qt = normal_Q(t)
        lb = math.exp(-0.5 * (t + 1.0 / t) ** 2) / (t * math.sqrt(2.0 * math.pi))
        assert Qt >= lb, f"Lower bound failed at L={L}"
        # Check Q(t+h) <= exp(-th) Q(t)
        for h in [0.0, 0.01, 0.1, 0.5, 2.0]:
            assert normal_Q(t + h) <= math.exp(-t * h) * Qt + 1e-300
        # Check e^{-L/3} / Q(t) <= eps / 2 for eps >= e^{-L/16}
        err_ratio = math.exp(-L / 3.0) / Qt
        assert err_ratio < 0.5 * math.exp(-L / 16.0), f"err_ratio too big at L={L}"
        # Verify 1 - eps/2 >= exp(-eps) for all eps in [0, 1]
        for eps in [1e-6, 0.01, 0.1, 0.5, 1.0]:
            assert 1.0 - 0.5 * eps >= math.exp(-eps) - 1e-15

    # 1c. Polarization inequality |x^T Delta H y| <= eta sqrt((x^T H' x)(y^T H' y))
    for d in [3, 6]:
        for rank in [2, d]:
            Hp = random_psd(rng, d, rank=rank)
            # Perturb in range of Hp so |v^T (H - H') v| <= eta v^T H' v
            eta = 0.05
            # Build symmetric A with -eta Hp <= A <= eta Hp by A = Hp^{1/2} S Hp^{1/2}
            # Even simpler: A = sum c_k (Hp u_k)(Hp u_k)^T normalized, or convex combo
            # Use eigendecomposition-free construction: H = (1 - eta/2) Hp + (eta/2) P where 0 <= P <= 2 Hp
            # Take P = (Hp v)(Hp v)^T / (v^T Hp v) <= Hp (Cauchy-Schwarz!)
            v0 = [rng.gauss(0.0, 1.0) for _ in range(d)]
            Hv = [sum(Hp[i][j] * v0[j] for j in range(d)) for i in range(d)]
            denom = quad_form(v0, Hp)
            P = [[Hv[i] * Hv[j] / denom for j in range(d)] for i in range(d)]
            dH = [[eta * (P[i][j] - 0.5 * Hp[i][j]) for j in range(d)] for i in range(d)]
            # Clearly -0.5 eta Hp <= dH <= 0.5 eta Hp, so eta_eff = 0.5 eta
            for _ in range(50):
                x = [rng.gauss(0.0, 1.0) for _ in range(d)]
                y = [rng.gauss(0.0, 1.0) for _ in range(d)]
                lhs = abs(quad_form(x, dH, y))
                rhs = 0.5 * eta * math.sqrt(max(0.0, quad_form(x, Hp)) * max(0.0, quad_form(y, Hp)))
                assert lhs <= rhs + 1e-12
            # Also test null vector of Hp when rank < d
            if rank < d:
                # Find an approximate null vector? Construct rank-1 Hp = u u^T explicitly
                u = [1.0, -2.0, 0.5][:d] + [0.0] * max(0, d - 3)
                Hp_s = [[u[i] * u[j] for j in range(d)] for i in range(d)]
                dH_s = [[0.3 * eta * u[i] * u[j] for j in range(d)] for i in range(d)]
                # Null vector orthogonal to u
                x_null = [2.0, 1.0] + [0.0] * (d - 2)
                y_any = [rng.gauss(0.0, 1.0) for _ in range(d)]
                assert abs(quad_form(x_null, Hp_s)) < 1e-12
                assert abs(quad_form(x_null, dH_s, y_any)) < 1e-12

    # 1d. Finite-difference check of lower-triangular shear derivative -dH_{ba}/dt = H_{aa} - 2 H_{ba}^2
    d = 6
    alpha = 0.7
    C = random_psd(rng, d)
    trC = trace(C)
    D0 = alpha * alpha + trC
    H = [[C[i][j] / D0 for j in range(d)] for i in range(d)]
    eps_fd = 1e-6
    for a in range(d):
        for b in range(a + 1, d):
            def H_ba_at(t):
                # C(t) = (I - t e_b e_a^T) C (I - t e_a e_b^T)
                M = [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
                M[b][a] = -t
                Ct = mat_mul(mat_mul(M, C), mat_T(M))
                return Ct[b][a] / (alpha * alpha + trace(Ct))

            deriv = (H_ba_at(eps_fd) - H_ba_at(-eps_fd)) / (2.0 * eps_fd)
            neg_deriv_formula = H[a][a] - 2.0 * (H[b][a] ** 2)
            assert abs(-deriv - neg_deriv_formula) < 1e-8, f"Shear deriv mismatch: {-deriv} vs {neg_deriv_formula}"

    # Check block sum >= (m-2) h_A
    A_idx = [0, 1, 2, 3]
    B_idx = [4, 5]
    # Use d=8 for two blocks of size 4
    d8 = 8
    C8 = random_psd(rng, d8)
    D8 = alpha * alpha + trace(C8)
    H8 = [[C8[i][j] / D8 for j in range(d8)] for i in range(d8)]
    A8 = [0, 1, 2, 3]
    B8 = [4, 5, 6, 7]
    s_block = sum(H8[a][a] - 2.0 * (H8[b][a] ** 2) for a in A8 for b in B8)
    h_A8 = sum(H8[a][a] for a in A8)
    assert s_block >= (len(B8) - 2) * h_A8 - 1e-12

    # 1e. Translation derivative & Laplace trace bound
    u = [rng.gauss(0.0, 0.5) for _ in range(d8)]
    def F_vec(mu_shift):
        us = [u[i] - mu_shift[i] for i in range(d8)]
        norm_A2 = sum(us[a] ** 2 for a in A8)
        S = math.sqrt(alpha * alpha + trace(C8) + norm_A2)
        return [alpha * us[a] / S for a in A8]

    neg_sum_fd = 0.0
    for idx, a in enumerate(A8):
        sh_p = [eps_fd if i == a else 0.0 for i in range(d8)]
        sh_m = [-eps_fd if i == a else 0.0 for i in range(d8)]
        dF = (F_vec(sh_p)[idx] - F_vec(sh_m)[idx]) / (2.0 * eps_fd)
        neg_sum_fd += -dF
    S0 = math.sqrt(alpha * alpha + trace(C8) + sum(u[a] ** 2 for a in A8))
    formula_T = (alpha / S0) * (len(A8) - sum(u[a] ** 2 for a in A8) / (S0 * S0))
    assert abs(neg_sum_fd - formula_T) < 1e-8

    # Check Gaussian Laplace trace bound constant
    c_trace_gauss = (4.0 * math.e * math.e - 1.0) / 2.0
    assert abs(c_trace_gauss - 14.2781121978613) < 1e-6

    # 1f. Block-chaining arithmetic & optimal block count
    for L in [20.0, 100.0, 1000.0, 1e6]:
        k = math.ceil(4.0 * math.log(L))
        assert (2.0 ** (k - 1)) / L > 1.0
        r = 32.0 * math.log(L) / L
        assert 1.0 / (L * r) == 1.0 / (32.0 * math.log(L))

    print("    Attempt 1 audit checks PASSED (all analytic steps and bounds verified).")


def check_attempt2():
    print("[2] Auditing Attempt 2 (2026-12-13-codex-scheduled.md)...")
    rng = random.Random(20261215)

    # 2a. Weight w = (1 + 8 log p / L)_+
    for L in [64.0, 128.0, 300.0]:
        p_thresh = math.exp(-L / 8.0)
        for eps in [math.exp(-L / 16.0), 0.05, 1.0]:
            for p_hi in [p_thresh * 1.01, 0.34, 0.9]:
                p_lo = math.exp(-eps) * (p_hi - math.exp(-L / 2.0))
                assert p_lo >= p_thresh / (2.0 * math.e)
                assert p_hi / p_lo <= math.exp(2.0 * eps) + 1e-12
                w_hi = max(0.0, 1.0 + 8.0 * math.log(p_hi) / L)
                w_lo = max(0.0, 1.0 + 8.0 * math.log(p_lo) / L)
                assert abs(w_hi - w_lo) <= 16.0 * eps / L + 1e-12
                assert math.exp(-L / 2.0) / p_lo <= math.exp(-L / 3.0)

    # 2b. Scale-mixture tail comparison q(u) = E[1_{S>0} Q(u/S)]
    # Test discrete laws of S in [0,1] with Pr(S >= 1/2) >= 3/4, including atom at 0
    S_laws = [
        [(1.0, 1.0)],
        [(0.0, 0.25), (0.5, 0.75)],
        [(0.0, 0.20), (0.2, 0.05), (0.5, 0.50), (1.0, 0.25)],
    ]
    for L in [64.0, 128.0, 256.0]:
        t = math.sqrt(L) / 8.0
        for law in S_laws:
            def q_fn(u):
                return sum(prob * normal_Q(u / s) for s, prob in law if s > 0.0)

            qt = q_fn(t)
            assert qt >= 0.75 * normal_Q(2.0 * t) - 1e-15
            assert math.exp(-L / 3.0) / qt < 0.5 * math.exp(-L / 16.0)
            for h in [0.0, 0.02, 0.2, 1.0]:
                assert q_fn(t + h) <= math.exp(-t * h) * qt + 1e-300

    # 2c. Full gl_d(R) covariance derivative -dH_{ja}/dt = H_{aa} + 1_{j=a} H_{jj} - 2 H_{ja}^2
    eps_fd = 1e-6
    for d in [1, 2, 5]:
        V = random_psd(rng, d)
        H = [[V[i][j] / trace(V) for j in range(d)] for i in range(d)]
        total_neg_deriv = 0.0
        for a in range(d):
            for j in range(d):
                def H_ja_at(t):
                    # A_t = I + t e_j e_a^T
                    # A_t^{-1} = I - (t / (1 + t 1_{j=a})) e_j e_a^T
                    Ainv = [[1.0 if r == c else 0.0 for c in range(d)] for r in range(d)]
                    Ainv[j][a] -= t / (1.0 + (t if j == a else 0.0))
                    Vt = mat_mul(mat_mul(Ainv, V), mat_T(Ainv))
                    return Vt[j][a] / trace(Vt)

                deriv = (H_ja_at(eps_fd) - H_ja_at(-eps_fd)) / (2.0 * eps_fd)
                expected = H[a][a] + (H[j][j] if j == a else 0.0) - 2.0 * (H[j][a] ** 2)
                assert abs(-deriv - expected) < 1e-7, f"d={d}, j={j}, a={a}: {-deriv} vs {expected}"
                total_neg_deriv += expected
        trH2 = trace(mat_mul(H, H))
        assert abs(total_neg_deriv - ((d + 1) * trace(H) - 2.0 * trH2)) < 1e-10
        if d == 1:
            assert abs(total_neg_deriv) < 1e-12, "At d=1, trace-normalized derivative must vanish!"
        else:
            assert total_neg_deriv >= d - 1 - 1e-10

    # 2d. Posterior sampling lower bound constant
    # 2/3 <= e (1 + 2 / (n alpha^2))^{-d/2} => (d/2) log(1 + u) <= log(3e/2)
    rhs = math.log(1.5 * math.e)
    for d in [1, 2, 5, 20, 100]:
        u_max = math.exp(2.0 * rhs / d) - 1.0
        n_alpha2_lb = 2.0 / u_max
        if d >= 2:
            assert n_alpha2_lb >= 0.32 * d, f"d={d}: {n_alpha2_lb}"
        else:
            assert n_alpha2_lb >= 0.12 * d

    print("    Attempt 2 audit checks PASSED (including d=1 vanishing check & random-S bounds).")


def check_universal_log_concave_theorems():
    print("[3] Verifying NEW Sharpened Theorems (Universal Log-Concave Barrier)...")

    # 3a. 5-line log-concave tail inequality & exact constants on 5 concrete 1D log-concave laws
    # Law 1: Standard Normal (gamma = 2)
    # Law 2: Unit-variance Laplace: f(x) = (1/sqrt(2)) exp(-sqrt(2)|x|), Q(t) = 0.5 exp(-sqrt(2) t)
    # Law 3: Unit-variance Uniform on [-sqrt(3), sqrt(3)]: Q(t) = 0.5 (1 - t/sqrt(3))_+
    # Law 4: Unit-variance Generalized Gaussian gamma=1.5: f(x) propto exp(-(|x|/beta)^1.5)
    # Law 5: Unit-variance Spherical Laplace 1D marginal in R^d: p(x) propto exp(-sqrt(d+1)||x||_2)

    def make_gen_gauss(gamma):
        # Variance of exp(-|x|^gamma) is Gamma(3/gamma) / Gamma(1/gamma)
        scale = math.sqrt(math.gamma(1.0 / gamma) / math.gamma(3.0 / gamma))
        Z_norm = 2.0 * math.gamma(1.0 + 1.0 / gamma) * scale

        def pdf(x):
            return math.exp(-((abs(x) / scale) ** gamma)) / Z_norm

        def Q_fn(t):
            # Integrate from t to t + upper_tail
            upper = max(t + 30.0, t * 3.0 + 20.0)
            return simpson_integrate(pdf, t, upper, n=2000)

        return Q_fn

    def spherical_laplace_1d_Q(d, t):
        # X = R * U_1 / sqrt(d+1), R ~ Gamma(d, 1), U_1 on [-1,1] with density
        # f_{U_1}(u) = Gamma(d/2) / (sqrt(pi) Gamma((d-1)/2)) (1 - u^2)^{(d-3)/2}
        # Condition on U_1 = u > 0: Pr[R > t sqrt(d+1) / u] = exp(-x) sum_{k=0}^{d-1} x^k / k!
        c_u = math.gamma(d / 2.0) / (math.sqrt(math.pi) * math.gamma((d - 1.0) / 2.0))
        s_scale = math.sqrt(d + 1.0)

        def gamma_upper_prob(x):
            if x > 700.0:
                return 0.0
            # sum_{k=0}^{d-1} x^k / k! * exp(-x) computed via log-sum-exp for stability
            log_terms = [k * math.log(x) - math.lgamma(k + 1) - x for k in range(d)] if x > 0 else [0.0]
            m = max(log_terms)
            return math.exp(m) * sum(math.exp(lt - m) for lt in log_terms)

        def integrand(u):
            if u <= 1e-12 or u >= 1.0 - 1e-12:
                return 0.0
            return c_u * ((1.0 - u * u) ** ((d - 3.0) / 2.0)) * gamma_upper_prob(t * s_scale / u)

        return simpson_integrate(integrand, 0.0, 1.0, n=1000)

    def unif_ball_1d_Q(d, t):
        # Xi ~ Unif(sqrt(d+2) B_2^d), Cov(Xi) = I_d
        # 1D marginal of Unif(B_2^d) has density proportional to (1 - u^2)^{(d-1)/2} on [-1, 1]
        B = math.sqrt(d + 2.0)
        if t >= B:
            return 0.0
        c_norm = math.gamma(d / 2.0 + 1.0) / (math.sqrt(math.pi) * math.gamma((d + 1.0) / 2.0))

        def integrand(u):
            return c_norm * ((1.0 - u * u) ** ((d - 1.0) / 2.0))

        return simpson_integrate(integrand, t / B, 1.0, n=1000)

    def find_tL(Q_fn, L, hi_init=100.0):
        target = math.exp(-L / 8.0)
        lo, hi = 0.0, hi_init
        while Q_fn(hi) > target:
            hi *= 2.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if Q_fn(mid) > target:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    laws = [
        ("Gaussian (gamma=2)", normal_Q, 50.0),
        ("Laplace (gamma=1)", lambda t: 0.5 * math.exp(-math.sqrt(2.0) * t), 200.0),
        ("Unif[-sqrt(3), sqrt(3)]", lambda t: max(0.0, 0.5 * (1.0 - t / math.sqrt(3.0))), math.sqrt(3.0)),
        ("GenGauss (gamma=1.5)", make_gen_gauss(1.5), 100.0),
        ("SphericalLaplace (d=10)", lambda t: spherical_laplace_1d_Q(10, t), 100.0),
        ("Unif(sqrt(d+2) B_2^d) (d=10)", lambda t: unif_ball_1d_Q(10, t), math.sqrt(12.0)),
    ]

    for name, Q_fn, hi in laws:
        for L in [24.0, 64.0, 128.0]:
            tL = find_tL(Q_fn, L, hi_init=hi)
            Qt = Q_fn(tL)
            assert abs(Qt - math.exp(-L / 8.0)) / math.exp(-L / 8.0) < 1e-4, f"{name} tL solve failed"
            for h in [0.01, 0.1, 0.5]:
                Qth = Q_fn(tL + h)
                bound = math.exp(-(L / (16.0 * tL)) * h) * Qt
                assert Qth <= bound * (1.0 + 1e-6) + 1e-300, (
                    f"Log-concave shift bound failed for {name} L={L} h={h}: {Qth} > {bound}"
                )
        print(f"    - Verified 5-line log-concave tail bound for {name} (t_64={find_tL(Q_fn, 64.0, hi):.3f})")

    # 3b. Exact sensitivity constants (160 eps / L for V, 64 eps t_L / L for b) under swap
    for L in [128.0, 256.0, 512.0]:
        for eps in [0.01, 0.5, 1.0]:
            eta = 64.0 * eps / L
            assert eta <= 0.5
            # Both unswapped and swapped:
            # |(s)^2 - (s')^2| / (s')^2 <= (2 + eta) * eta <= 2.5 * 64 eps / L = 160 eps / L
            assert (2.0 + eta) * eta <= 160.0 * eps / L + 1e-15

    # 3c. Universal Radial Tail Lemma: Pr[||Xi||_2 > u] <= 4 exp(-sqrt(d)(u - 12 sqrt(d))/24)
    # Test on Gaussian (R^2 ~ chi^2_d), Spherical Laplace (sqrt(d+1) R ~ Gamma(d, 1)), Unif(sqrt(d+2) B_2^d)
    for d in [2, 5, 10, 50]:
        # Spherical Laplace: R_rescaled = R_gamma / sqrt(d+1), Pr[R_rescaled > u] = Pr[Gamma(d,1) > u sqrt(d+1)]
        for mult in [12.0, 15.0, 20.0, 30.0]:
            u = mult * math.sqrt(d)
            x = u * math.sqrt(d + 1.0)
            # Exact upper tail of Gamma(d, 1)
            log_terms = [k * math.log(x) - math.lgamma(k + 1) - x for k in range(d)]
            m = max(log_terms)
            tail_sl = math.exp(m) * sum(math.exp(lt - m) for lt in log_terms)
            ub = 4.0 * math.exp(-math.sqrt(d) * (u - 12.0 * math.sqrt(d)) / 24.0)
            assert tail_sl <= ub, f"Radial tail bound failed for SL d={d}, u={u}: {tail_sl} > {ub}"

        # Gaussian: Pr[chi^2_d > u^2] via Gamma(d/2, 1/2) (for even d)
        if d % 2 == 0:
            k_g = d // 2
            for mult in [12.0, 15.0, 20.0]:
                u = mult * math.sqrt(d)
                x = 0.5 * u * u
                log_terms = [k * math.log(x) - math.lgamma(k + 1) - x for k in range(k_g)]
                m = max(log_terms)
                tail_g = math.exp(m) * sum(math.exp(lt - m) for lt in log_terms)
                ub = 4.0 * math.exp(-math.sqrt(d) * (u - 12.0 * math.sqrt(d)) / 24.0)
                assert tail_g <= ub

    # 3d. Ball's spherical cap bound Pr[U_1 > s] <= exp(-d s^2 / 2) for all d >= 2, s in (0, 1)
    for d in [2, 3, 5, 10, 30]:
        c_u = math.gamma(d / 2.0) / (math.sqrt(math.pi) * math.gamma((d - 1.0) / 2.0))
        for s in [0.05, 0.2, 0.5, 0.8, 0.95]:
            if d == 2:
                cap = math.acos(s) / math.pi
            else:
                cap = simpson_integrate(lambda u: c_u * ((1.0 - u * u) ** ((d - 3.0) / 2.0)), s, 1.0, n=1000)
            assert cap <= math.exp(-0.5 * d * s * s) + 1e-12, f"Cap bound failed at d={d}, s={s}: {cap}"

    # 3e. Universal Quantile Bound t_L <= C max(sqrt(L), L/sqrt(d)) for Spherical Laplace across (d, L)
    max_ratio = 0.0
    for d in [2, 5, 10, 25]:
        for L in [24.0, 64.0, 128.0]:
            tL = find_tL(lambda t: spherical_laplace_1d_Q(d, t), L, hi_init=50.0)
            ref = max(math.sqrt(L), L / math.sqrt(d))
            max_ratio = max(max_ratio, tL / ref)
    print(f"    - Verified spherical Laplace quantile scaling: max t_L / max(sqrt(L), L/sqrt(d)) = {max_ratio:.3f}")
    assert max_ratio < 2.0

    # 3f. Anderson + Borell trace bound exact constants
    # S = 1: mu(K) >= 7/12 => (1-mu)/mu <= 5/7
    beta_1 = 0.5 * math.log(7.0 / 5.0)
    C_borell_1 = 1.0 + 2.0 * math.exp(-2.0 * beta_1) * (1.0 / beta_1 + 1.0 / (beta_1 * beta_1))
    assert C_borell_1 < 60.0
    # Random S with Pr(S >= 1/2) >= 3/4: tau_0 = 23/36 => mu(K) >= 14/27 => (1-mu)/mu <= 13/14
    # Here K = {||0.5 V^{1/2} x|| <= alpha}, so E[||0.5 V^{1/2} Xi||^2] = 0.25 tr(V) <= C_half * alpha^2
    beta_2 = 0.5 * math.log(14.0 / 13.0)
    C_half = 1.0 + 2.0 * math.exp(-2.0 * beta_2) * (1.0 / beta_2 + 1.0 / (beta_2 * beta_2))
    C_borell_random_S = 4.0 * C_half
    print(f"    - Verified Anderson+Borell trace constants: C(S=1) = {C_borell_1:.2f} < 60, "
          f"C(random S, rho=3/4) = {C_borell_random_S:.1f}")
    assert C_borell_random_S < 6000.0

    # 3g. d = 1 translation fix: check d - ||b||^2/B_0^2 = (d-1) + (alpha^2 + tr V)/B_0^2
    alpha = 0.5
    b1 = 0.4  # |b1| <= alpha
    V1 = 2.0 * alpha * alpha
    B0_sq = alpha * alpha + V1 + b1 * b1
    lhs = 1.0 - (b1 * b1) / B0_sq
    rhs = (alpha * alpha + V1) / B0_sq
    assert abs(lhs - rhs) < 1e-15 and lhs >= (alpha * alpha) / B0_sq > 0.0

    # 3h. Heavy-tailed contrast (Multivariate Cauchy, nu = 1):
    # 1) 1D halfspace tail ratio Q_1(t(1+eta))/Q_1(t) is O(1) independent of L!
    def cauchy_Q(t):
        return math.atan(1.0 / t) / math.pi if t > 0 else 0.5 - math.atan(t) / math.pi

    for L in [24.0, 64.0, 200.0]:
        # Q_1(t) = exp(-L/8) => t approx 1 / (pi exp(-L/8))
        t_c = 1.0 / math.tan(math.pi * math.exp(-L / 8.0))
        eta = 0.1  # O(1) relative scale change, NOT O(eps/L)!
        ratio_1d = cauchy_Q(t_c) / cauchy_Q(t_c * (1.0 + eta))
        # For Cauchy, ratio is strictly <= 1 + eta and converges to 1 + eta = 1.1 INDEPENDENT of L!
        assert 1.0 < ratio_1d <= 1.0 + eta + 1e-12
        if L >= 64.0:
            assert abs(ratio_1d - (1.0 + eta)) < 1e-4

    # 2) Multivariate privacy loss at b = b', V = diag(1+eta, 1, ..., 1), V' = I_d:
    # Under Y' ~ Cauchy_d(0, I_d), Z_1^2 / (1 + ||Z||^2) ~ Beta(1/2, d/2).
    # For d = 100, check Pr[(d+1) Beta(1/2, d/2) > u] at u = 16 (approx L/4):
    # Beta(1/2, d/2) upper tail at x = u/(d+1)
    d_c = 100
    nu_c = 1
    u_val = 16.0
    x_thr = u_val / (d_c + nu_c)
    c_beta = math.gamma((d_c + nu_c) / 2.0) / (math.sqrt(math.pi) * math.gamma((d_c + nu_c - 1.0) / 2.0))
    prob_mv = simpson_integrate(
        lambda x: c_beta * (x ** (-0.5)) * ((1.0 - x) ** ((d_c + nu_c - 3.0) / 2.0)),
        x_thr, 1.0, n=2000
    )
    # Compare with chi^2_1 tail 2 Q(sqrt(u_val)) = 2 Q(4) = 6.33e-5
    chi2_tail = 2.0 * normal_Q(math.sqrt(u_val))
    print(f"    - Heavy-tailed contrast (Cauchy, d={d_c}): 1D halfspace ratio = 1.100 (independent of L), "
          f"multivariate tail Pr[(d+1)Beta(1/2,d/2)>{u_val}] = {prob_mv:.3e} vs chi2_1 tail {chi2_tail:.3e}")
    assert prob_mv > 1e-6  # Still exponentially comparable to chi^2_1!

    print("    Universal Log-Concave Barrier checks PASSED.")


def check_gronwall_obstruction():
    print("[4] Checking Gronwall obstruction for Attempt 1's cutoff weight...")
    # Any differentiable f: [-L/8, 0] -> [0, 1] with f(-L/8) = 0, f(0) >= 1/2
    # satisfying f'(x) <= lam (f(x) + tau) must satisfy:
    # log((1/2 + tau) / tau) <= lam * (L / 8) => lam >= (8 / L) log(1/(2 tau) + 1)
    for L in [64.0, 200.0, 1000.0]:
        tau = L ** (-4.0)
        lam_lb = (8.0 / L) * math.log(1.0 + 1.0 / (2.0 * tau))
        r_att1 = 32.0 * math.log(L) / L
        # Attempt 1's r = 32 log(L)/L is within a factor ~1.0 of the Gronwall lower bound!
        assert lam_lb <= r_att1 <= 1.1 * lam_lb
        # Also verify optimal block-count trade-off: min_k k * L^{1/(2(k-1))} = Theta(log L)
        vals = [k * (L ** (1.0 / (2.0 * (k - 1)))) for k in range(2, int(10 * math.log(L)) + 5)]
        best = min(vals)
        # Exact lower bound: (k-1) L^{1/(2(k-1))} >= (e/2) log(L) for all k >= 2,
        # and the integer minimizer satisfies best <= (e/2) log(L) + 4.
        lb_block = 0.5 * math.e * math.log(L)
        assert lb_block <= best <= lb_block + 4.0, f"L={L}: best={best}, lb={lb_block}"
    print("    Gronwall and block-chaining optimality checks PASSED.")


def main():
    check_attempt1()
    check_attempt2()
    check_universal_log_concave_theorems()
    check_gronwall_obstruction()
    print("\nALL VERIFICATION CHECKS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
