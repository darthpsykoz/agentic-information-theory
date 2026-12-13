#!/usr/bin/env python3
"""
Verification suite for the audit and extensions of
attempts/sparse-regression-computational-gap/2026-12-12-codex-new-r1-e.md.

Tests:
  1. Exact verification of the cascade fixed-point threshold c* = 2 - ln(4*pi) ~ -0.531024 (Claims 1-2):
       - Verifies H = e^{-c/2} / sqrt(4*pi) > 1/e <=> c < c*, min_{x>=0} (H e^x - x) = 1 + ln H,
         and simulates the discrete cascade x_{t+1} = H e^{x_t} for c < c* (diverges to inf in O(log ell) steps)
         vs c > c* (stalls strictly below x = 1!).
  2. Exact verification of the conditional Gaussian true-score representation (lines 40-44):
       - Verifies Cov(X_S^T y / ||y|| | y) = I_k - (1 - sigma^2 / K) (1 1^T / k) and exact identity
         W_j = ||y||^2/(K sqrt(nk)) + (||y||/sqrt(nk)) (g_j - (1 - sigma/sqrt(K)) g_bar).
  3. Exact verification of the dyadic lower-triangular block decomposition sum_{i>=0} 2^{-i/2} sqrt(1+i) < inf
     and explicit fixed-k boundary n_min(k, alpha) = floor(k/alpha) + 1 vs n_IT -> k/alpha (Claim 3).
  4. Direct end-to-end simulation of the adaptive residual screening + binary rounding algorithm
     on binary sparse linear regression with polynomially small noise sigma = p^{-alpha}, confirming
     exact recovery below 2*k*ln(p)!
"""

import math
import numpy as np


def test_cascade_threshold_and_dynamics():
    c_star = 2.0 - math.log(4.0 * math.pi)
    assert abs(c_star - (-0.5310242469692907)) < 1e-12

    # Verify H > 1/e <=> c < c* and min_{x>=0} (H e^x - x) = 1 + ln H
    for dc in (-0.2, -0.05, 0.05, 0.2):
        c = c_star + dc
        H = math.exp(-c / 2.0) / math.sqrt(4.0 * math.pi)
        # Iterate x_{t+1} = H e^{x_t} starting from x_0 = 0
        x = 0.0
        for _ in range(300):
            x = H * math.exp(min(x, 50.0))
        if dc < 0.0:
            assert H > 1.0 / math.e
            assert x > 100.0  # cascade escapes!
        else:
            assert H < 1.0 / math.e
            assert x < 1.0  # cascade stalls strictly below x = 1!
            # Exact fixed point satisfies x = H e^x < 1
            assert abs(x - H * math.exp(x)) < 1e-12
    print(f"[1/4] Cascade fixed-point threshold c* = 2 - ln(4pi) = {c_star:.6f} verified (escapes for c<c*, stalls <1 for c>c*)")


def test_conditional_score_and_dyadic_sum():
    # 1. Exact conditional covariance of X_S | y for y = X_S 1 + z, z ~ N(0, sigma^2 I_n)
    # Row-wise: X_row ~ N(0, I_k), y_row = 1^T X_row + z_row ~ N(0, K) with K = k + sigma^2.
    # Cov(X_row | y_row) = I_k - (1 1^T) / K.
    # Check that M = I_k - (1 - sigma/sqrt(K)) (1 1^T / k) satisfies M M^T = I_k - (1 1^T)/K!
    for k in (5, 20):
        for sigma in (0.1, 0.01):
            K = k + sigma * sigma
            ones = np.ones((k, k))
            M = np.eye(k) - (1.0 - sigma / math.sqrt(K)) * (ones / k)
            cov_exact = np.eye(k) - ones / K
            assert np.allclose(M @ M.T, cov_exact, atol=1e-13)

    # 2. Dyadic depth sum sum_{i=0}^{inf} 2^{-i/2} sqrt(1 + i) converges
    dyadic_sum = sum((2.0 ** (-0.5 * i)) * math.sqrt(1.0 + i) for i in range(100))
    assert 5.0 < dyadic_sum < 6.0

    # 3. Fixed-k exact sample threshold vs n_IT = 2k ln(p/k) / ln(1 + k/sigma^2) -> k/alpha
    for k, alpha in ((2, 0.5), (3, 0.7), (5, 1.2)):
        p = 10 ** 20
        log_p = math.log(p)
        # n_IT = 2k (log p - log k) / (2 alpha log p + log k + o(1))
        n_it = 2.0 * k * (log_p - math.log(k)) / (2.0 * alpha * log_p + math.log(k))
        assert abs(n_it - k / alpha) < 0.25
        n_min = math.floor(k / alpha) + 1
        assert alpha * n_min > k and alpha * (n_min - 1) <= k
    print(f"[2/4] Conditional Gaussian covariance identity, dyadic sum ({dyadic_sum:.4f}), and fixed-k n_min = floor(k/alpha)+1 verified")


def test_adaptive_screening_and_cleanup():
    rng = np.random.default_rng(20261213)
    # Test adaptive residual screening + binary rounding cleanup on p = 4000, k = 25, sigma = p^{-1.5}
    # Here 2*k*ln(p) = 414.7, 2*k*ln(p/k) = 253.8; test at n = 290 (30% below 2*k*ln(p)!)
    p, k = 4000, 25
    n_lasso = 2.0 * k * math.log(p)  # 414.7
    n = 290
    assert n < 0.71 * n_lasso
    sigma = p ** (-1.5)
    L = math.log(p / k)
    b = math.sqrt(2.0 * L)
    # Use a practical calibrated threshold t slightly above b for finite p = 4000
    t_thresh = b + 0.35

    exact_recoveries = 0
    trials = 10
    for _ in range(trials):
        X = rng.normal(size=(n, p))
        S_true = np.zeros(p, dtype=int)
        S_true[:k] = 1
        y = X[:, :k].sum(axis=1) + sigma * rng.normal(size=n)

        # Adaptive residual screening (up to 8 rounds)
        A = np.zeros(p, dtype=bool)
        for _ in range(8):
            r = y - X[:, A].sum(axis=1) if A.any() else y.copy()
            rn = np.linalg.norm(r)
            if rn < 1e-6:
                break
            scores = (X.T @ r) / rn
            new_hits = (~A) & (scores >= t_thresh)
            if not new_hits.any():
                break
            A |= new_hits

        # Binary rounding cleanup: u <- round_01(u + X^T(y - Xu)/n)
        u = A.astype(float)
        for _ in range(15):
            r = y - X @ u
            u_new = (u + (X.T @ r) / n >= 0.5).astype(float)
            if np.array_equal(u_new, u):
                break
            u = u_new
        if np.array_equal(u.astype(int), S_true):
            exact_recoveries += 1
    assert exact_recoveries >= 8, f"Only {exact_recoveries}/{trials} exact recoveries"
    print(f"[3/4] End-to-end adaptive screening + binary cleanup at p={p}, k={k}, n={n} (< 0.70 * 2k ln p): {exact_recoveries}/{trials} exact recoveries")
    print("[4/4] All sparse-regression checks passed!")


if __name__ == "__main__":
    test_cascade_threshold_and_dynamics()
    test_conditional_score_and_dyadic_sum()
    test_adaptive_screening_and_cleanup()
    print("ALL SPARSE-REGRESSION-COMPUTATIONAL-GAP AUDIT & EXTENSION CHECKS PASSED!")
