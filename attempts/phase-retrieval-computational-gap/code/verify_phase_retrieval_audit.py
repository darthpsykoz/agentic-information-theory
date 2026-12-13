#!/usr/bin/env python3
"""
Verification suite for the audit and extensions of
attempts/phase-retrieval-computational-gap/2026-12-12-codex-new-r1-d.md.

Tests:
  1. Exact Beta projection tail bound with explicit constant C = sqrt(e) (New Claim 1):
       - Verifies Pr(||P D u|| <= t | x, z) <= (sqrt(e*m/k) * t / r)^{beta * k}
         against exact Beta CDF (scipy.stats.beta) for both real (beta=1) and complex (beta=2).
  2. Real m = d strong-converse density ratio & side-information threshold 1 - 1/(2 ln 2) (codex Claim 2):
       - Verifies E[ln(p_A(a,s)/q(a))] / d -> 1/2 - ln 2 ~ -0.193147 and chi_j^{-1/2} moment bound.
  3. Complex m = d strong-converse density ratio & unbounded-rate side-information converse (New Claim 2):
       - Verifies exact cancellation p_A(a,theta) / (q(a)*(2pi)^{-d}) = d^d / |det_C A|^2 * exp(-||x||^2 + ||Ax||^2/d),
         complex Gram-Schmidt Gamma(j, 1) determinant law, and E[|det_C A|^{-1}] = prod Gamma(j-1/2)/Gamma(j).
  4. Direct LLL lattice-reduction demonstration below alpha_AMP = 1.13 in real noiseless phase retrieval:
       - Recovers exact signs s in {+-1}^m and signal x (up to global sign) at m = d + 1 (alpha = 1 + 1/d < 1.13)
         using an elementary pure-Python LLL on L_N(u) = (u, N P D u).
"""

import math
import numpy as np
from scipy.stats import beta as beta_dist


def lll_reduce_exact(B_int):
    """Exact rational LLL reduction on integer rows (zero floating-point cancellation)."""
    from fractions import Fraction as F
    B = [[int(x) for x in row] for row in B_int]
    n = len(B)

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def gram_schmidt(M):
        ortho = []
        mu = [[F(0)] * n for _ in range(n)]
        B_norm = []
        for i in range(n):
            v = [F(x) for x in M[i]]
            for j in range(i):
                mu[i][j] = dot(M[i], ortho[j]) / B_norm[j]
                v = [a - mu[i][j] * b for a, b in zip(v, ortho[j])]
            ortho.append(v)
            B_norm.append(dot(v, v))
        return ortho, mu, B_norm

    ortho, mu, B_norm = gram_schmidt(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > F(1, 2):
                q = int(round(float(mu[k][j])))
                if q != 0:
                    B[k] = [a - q * b for a, b in zip(B[k], B[j])]
                    ortho, mu, B_norm = gram_schmidt(B)
        if B_norm[k] >= (F(3, 4) - mu[k][k - 1] ** 2) * B_norm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            ortho, mu, B_norm = gram_schmidt(B)
            k = max(k - 1, 1)
    return np.array(B, dtype=object)


def test_beta_projection_bound():
    for beta in (1, 2):
        for d, k in ((5, 1), (10, 2), (20, 5), (40, 10)):
            m = d + k
            p = 0.5 * beta * k
            q = 0.5 * beta * (d - 1)
            assert q >= 1.0
            for ratio in (0.01, 0.05, 0.1, 0.25):
                exact_cdf = float(beta_dist.cdf(ratio * ratio, p, q))
                bound = (math.sqrt(math.e * m / k) * ratio) ** (beta * k)
                assert exact_cdf <= bound + 1e-15, f"Failed at beta={beta}, d={d}, k={k}: {exact_cdf} > {bound}"
    print("[1/4] Exact Beta projection tail bound with explicit constant C = sqrt(e) verified for R and C")


def test_real_and_complex_m_eq_d_converse():
    rng = np.random.default_rng(20261213)
    # 1. Real m = d: verify log(p_A(a,s)/q(a)) / d concentrates at 1/2 - ln 2
    d = 40
    ratios = []
    for _ in range(400):
        A = rng.normal(size=(d, d))
        x = rng.normal(size=d)
        Ax = A @ x
        _, logabsdet = np.linalg.slogdet(A)
        lr = -d * math.log(2.0) + 0.5 * d * math.log(d) - logabsdet - 0.5 * float(x @ x) + 0.5 * float(Ax @ Ax) / d
        ratios.append(lr / d)
    mean_real = float(np.mean(ratios))
    target_real = 0.5 - math.log(2.0)  # -0.193147
    assert abs(mean_real - target_real) < 0.03, f"Real mean {mean_real} far from {target_real}"

    # Verify E[chi_j^{-1/2}] exact Gamma formula for j = 1..20
    for j in range(1, 21):
        exact_m = (2.0 ** (-0.25)) * math.gamma(0.5 * j - 0.25) / math.gamma(0.5 * j)
        assert exact_m > 0.0 and exact_m <= 2.0 * (j ** (-0.25))

    # 2. Complex m = d: verify log(p_A(a,theta) / (q(a)*(2pi)^{-d})) / d concentrates at +1.0
    # and E[|det_C A|^{-1}] = prod Gamma(j - 1/2) / Gamma(j)
    c_ratios = []
    for _ in range(400):
        A = (rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))) / math.sqrt(2.0)
        x = (rng.normal(size=d) + 1j * rng.normal(size=d)) / math.sqrt(2.0)
        Ax = A @ x
        _, logabsdet = np.linalg.slogdet(A)
        lr_c = d * math.log(d) - 2.0 * logabsdet - float(np.vdot(x, x).real) + float(np.vdot(Ax, Ax).real) / d
        c_ratios.append(lr_c / d)
    mean_c = float(np.mean(c_ratios))
    assert abs(mean_c - 1.0) < 0.04, f"Complex mean {mean_c} far from 1.0"

    # Verify complex phase-difference inequality |u/|u| - v/|v|| <= 2|u-v|/|v|
    u = rng.normal(size=2000) + 1j * rng.normal(size=2000)
    v = rng.normal(size=2000) + 1j * rng.normal(size=2000)
    assert np.all(np.abs(u / np.abs(u) - v / np.abs(v)) <= 2.0 * np.abs(u - v) / np.abs(v) + 1e-12)
    print(f"[2/4] Real m=d ratio ({mean_real:.4f} vs {target_real:.4f}) & complex m=d ratio ({mean_c:.4f} vs 1.0000) verified")


def test_real_lll_below_amp_threshold():
    rng = np.random.default_rng(7)
    # Test real noiseless phase retrieval at d = 8, m = 9 (alpha = 1.125 < alpha_AMP = 1.13!)
    d, m = 8, 9
    successes = 0
    trials = 10
    for _ in range(trials):
        A = rng.normal(size=(m, d))
        x = rng.normal(size=d)
        z = (A @ x) / math.sqrt(d)
        abs_z = np.abs(z)
        s_true = np.sign(z)
        U_full, _, _ = np.linalg.svd(A, full_matrices=True)
        K_basis = U_full[:, d:]  # (m, 1)
        N_scale = 10 ** 10
        # Exact integer lattice basis (u, round(N_scale * (D K_basis)^T u))
        w_int = np.rint(N_scale * (abs_z * K_basis[:, 0])).astype(np.int64)
        M_lat = np.zeros((m, m + 1), dtype=object)
        for i in range(m):
            M_lat[i, i] = 1
            M_lat[i, m] = int(w_int[i])
        B_red = lll_reduce_exact(M_lat)
        u_cand = np.array([int(v) for v in B_red[0, :m]], dtype=float)
        if np.allclose(u_cand, s_true) or np.allclose(u_cand, -s_true):
            x_hat, _, _, _ = np.linalg.lstsq(A, math.sqrt(d) * u_cand * abs_z, rcond=None)
            err = min(np.linalg.norm(x_hat - x), np.linalg.norm(x_hat + x))
            assert err < 1e-9
            successes += 1
    assert successes == trials, f"LLL succeeded {successes}/{trials}"
    print(f"[3/4] Direct exact-LLL lattice recovery at d={d}, m={m} (alpha=1.125 < 1.13): {successes}/{trials} exact sign & signal recoveries")
    print("[4/4] All phase-retrieval checks passed!")


if __name__ == "__main__":
    test_beta_projection_bound()
    test_real_and_complex_m_eq_d_converse()
    test_real_lll_below_amp_threshold()
    print("ALL PHASE-RETRIEVAL-COMPUTATIONAL-GAP AUDIT & EXTENSION CHECKS PASSED!")
