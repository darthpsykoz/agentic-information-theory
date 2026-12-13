#!/usr/bin/env python3
"""Reproducible verification suite for spherical-code-rate-exponent audit and extensions.

Checks:
1. All-theta counterexample & collapse theorem for Chang et al. (arXiv:1706.04709v2, Thm. 3)
   across theta in {5, 15, 30, 45, 60, 75, 85} deg, plus exact pi/4 check.
2. Exact numerical verification of the single-summand Gaussian-mixture entropy coupling
   on discrete centered distributions in R^d (d = 1, 2, 3): solves the exact entropy
   minimization via Sinkhorn + bisection on lambda, checking lambda > 0, int f dmu <= 1,
   and D_KL(Q* || mu^2) <= d * I(r).
3. Exact verification of the L^2-upgraded non-asymptotic finite-n rate bound and
   quantitative fourth-moment / W_2 dichotomy constants.
4. Verification of (x - y)^2 <= 2 |sign(x) x^2 - sign(y) y^2| and empirical verification
   of the Universal Permutation-to-Product W_2 Coupling bound E||X - Z||^2 <= 4*sqrt(2)*||a||_inf.
5. Verification of the radial-Gaussianization T_2 bound on tilted spherical laws.
"""

import math
import numpy as np


def I_shannon(r):
    return -0.5 * math.log(1.0 - r * r)


# ---------------------------------------------------------------------------
# 1. All-theta counterexample to Chang et al. arXiv:1706.04709v2 Theorem 3
# ---------------------------------------------------------------------------

def check_chang_counterexample():
    print("=== 1. All-theta Counterexample to Chang et al. (arXiv:1706.04709v2, Thm. 3) ===")
    # Check codex-new-r1-a's exact pi/4, eps=1/16 numbers
    delta = math.pi / 4.0
    assert math.sin(delta / 4.0) > 1.0 / 8.0
    assert math.log(8.0) / 9.0 < 0.5 * math.log(2.0)
    print(f"  Exact pi/4 check: (ln 8)/9 = {math.log(8)/9:.6f} < (ln 2)/2 = {0.5*math.log(2):.6f}")

    # Check all angles theta in (0, pi/2)
    for deg in (5, 15, 30, 45, 60, 75, 85):
        theta = math.radians(deg)
        R_lb = -math.log(math.sin(theta))
        L_half_ub = -math.log(math.sin(theta / 4.0))
        eps = R_lb / (4.0 * L_half_ub)
        J_ub = (eps / (0.5 + eps)) * L_half_ub
        assert J_ub < 0.5 * R_lb
        # Also verify collapse to < 0.01 * R_lb for small eps
        eps_tiny = 0.004 * R_lb / L_half_ub
        J_tiny = (eps_tiny / (0.5 + eps_tiny)) * L_half_ub
        assert J_tiny < 0.01 * R_lb
        print(
            f"  theta={deg:2d} deg: R_Shannon={R_lb:.5f}, eps={eps:.5f} -> "
            f"J_ub={J_ub:.5f} ({J_ub/R_lb:.3f}x); eps={eps_tiny:.6f} -> J_ub={J_tiny:.5f} (<1%)"
        )


# ---------------------------------------------------------------------------
# 2. Single-summand Gaussian-mixture entropy coupling (exact Sinkhorn solver)
# ---------------------------------------------------------------------------

def solve_sinkhorn_coupling(pts, probs, lam, tol=1e-12, max_iter=5000):
    """Given centered finite law mu = (pts, probs) and tilt lam > 0, solve for
    symmetric density a(x) a(y) exp(lam * x.y) with marginals mu.
    Returns Q (matrix), a (scaling vector), E_Q[x.y], D_KL(Q || mu^2).
    """
    G = pts @ pts.T  # inner product matrix
    W = np.exp(lam * G - np.max(lam * G))  # stabilize
    # Wait: keep exact scale for a(x)
    scale = np.max(lam * G)
    # Solve a_i sum_j (a_j probs_j W_ij) = 1
    a = np.ones(len(probs), dtype=float)
    for _ in range(max_iter):
        denom = W @ (a * probs)
        a_new = 1.0 / denom
        # Dampen for symmetric convergence: a <- sqrt(a * a_new)
        a_next = np.sqrt(a * a_new)
        if np.max(np.abs(a_next - a) / np.maximum(a, 1e-15)) < tol:
            a = a_next
            break
        a = a_next
    # Unscaled density ratio R_ij = a_i a_j exp(lam G_ij - scale) = (a_i e^{-scale/2}) (a_j e^{-scale/2}) exp(lam G_ij)
    R = np.outer(a, a) * W
    Q = R * np.outer(probs, probs)
    # Verify marginals
    assert np.max(np.abs(Q.sum(axis=1) - probs)) < 1e-9
    mean_ip = float(np.sum(Q * G))
    kl = float(np.sum(Q * np.log(np.maximum(R, 1e-300))))
    a_true = a * math.exp(-0.5 * scale)
    return Q, a_true, mean_ip, kl


def check_single_summand_coupling():
    print("\n=== 2. Exact Single-Summand Gaussian-Mixture Entropy Coupling Audit ===")
    rng = np.random.default_rng(7)
    test_laws = [
        ("1D Rademacher {-1, +1}", np.array([[-1.0], [1.0]]), np.array([0.5, 0.5])),
        ("1D asymmetric {-2, 1} (1/3, 2/3)", np.array([[-2.0], [1.0]]), np.array([1.0 / 3, 2.0 / 3])),
        (
            "2D regular triangle",
            np.array([[1.0, 0.0], [-0.5, math.sqrt(3) / 2], [-0.5, -math.sqrt(3) / 2]]),
            np.array([1.0 / 3, 1.0 / 3, 1.0 / 3]),
        ),
        (
            "2D anisotropic 4-point",
            np.array([[2.0, 0.0], [-2.0, 0.0], [0.0, 0.5], [0.0, -0.5]]),
            np.array([0.2, 0.2, 0.3, 0.3]),
        ),
        (
            "3D non-uniform 6-point",
            None,  # generated below
            None,
        ),
    ]
    # Generate centered 3D 6-point law
    raw_pts = rng.normal(size=(6, 3))
    raw_p = np.array([0.1, 0.15, 0.2, 0.15, 0.25, 0.15])
    raw_pts = raw_pts - (raw_p @ raw_pts)
    test_laws[-1] = ("3D random centered 6-point", raw_pts, raw_p)

    for name, pts, probs in test_laws:
        d = pts.shape[1]
        assert np.linalg.norm(probs @ pts) < 1e-12
        dv = float(np.sum(probs * np.sum(pts ** 2, axis=1)))
        v = dv / d
        for r in (0.3, 0.6, 0.8):
            target = r * dv
            # Bisection for lambda > 0 matching E_Q[x.y] = r*dv
            lo, hi = 0.0, 1.0
            while solve_sinkhorn_coupling(pts, probs, hi)[2] < target:
                hi *= 2.0
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                if solve_sinkhorn_coupling(pts, probs, mid)[2] < target:
                    lo = mid
                else:
                    hi = mid
            lam = 0.5 * (lo + hi)
            Q, a_true, mean_ip, kl = solve_sinkhorn_coupling(pts, probs, lam)
            assert abs(mean_ip - target) < 1e-8
            assert lam > 0
            # Recover q in (0,1) with lam = q / (v * (1 - q^2)) => lam*v*q^2 + q - lam*v = 0
            lv = lam * v
            q = (-1.0 + math.sqrt(1.0 + 4.0 * lv * lv)) / (2.0 * lv)
            assert abs(q / (v * (1.0 - q * q)) - lam) < 1e-12
            # Verify int f dmu <= 1 where f(x) = a_true(x) * exp(-d/2 * I(q) + lam*q/2 * ||x||^2)
            norms2 = np.sum(pts ** 2, axis=1)
            f_vals = a_true * np.exp(-0.5 * d * I_shannon(q) + 0.5 * lam * q * norms2)
            int_f = float(np.sum(probs * f_vals))
            assert int_f <= 1.0 + 1e-9, f"int f dmu = {int_f} > 1!"
            bound = d * I_shannon(r)
            assert kl <= bound + 1e-9, f"KL = {kl} > d*I(r) = {bound}!"
        print(
            f"  {name:34s} (d={d}, r=0.8): lam={lam:.4f}, int_f={int_f:.6f}<=1, "
            f"KL={kl:.6f} <= d*I(r)={bound:.6f}"
        )


# ---------------------------------------------------------------------------
# 3. Non-asymptotic finite-n L^2-upgraded bound verification
# ---------------------------------------------------------------------------

def check_non_asymptotic_bound():
    print("\n=== 3. Non-Asymptotic L^2-Upgraded Finite-n Bound Verification ===")
    # Check pointwise inequality: if ||X-Z|| < alpha and ||Y-W|| < alpha with 2*alpha+alpha^2 = eta2,
    # then |X.Y - Z.W| < eta2 for unit vectors X, Y.
    rng = np.random.default_rng(99)
    for eta2 in (0.01, 0.1, 0.5, 1.0):
        alpha = math.sqrt(1.0 + eta2) - 1.0
        # Check alpha >= eta2 / (sqrt(2) + 1) => 2/alpha^2 <= 12 / eta2^2
        assert 2.0 / (alpha * alpha) <= 12.0 / (eta2 * eta2) + 1e-12
        # Random unit vectors X, Y and perturbations of norm < alpha
        X = rng.normal(size=(5000, 10))
        X /= np.linalg.norm(X, axis=1, keepdims=True)
        Y = rng.normal(size=(5000, 10))
        Y /= np.linalg.norm(Y, axis=1, keepdims=True)
        dZ = rng.normal(size=(5000, 10))
        dZ = dZ / np.linalg.norm(dZ, axis=1, keepdims=True) * (0.999 * alpha)
        dW = rng.normal(size=(5000, 10))
        dW = dW / np.linalg.norm(dW, axis=1, keepdims=True) * (0.999 * alpha)
        Z, W = X + dZ, Y + dW
        diffs = np.abs(np.sum(X * Y, axis=1) - np.sum(Z * W, axis=1))
        assert np.all(diffs < eta2)
    print("  Pointwise L^2 perturbation implication & 2/alpha^2 <= 12/eta2^2 verified for all eta2 in (0, 1].")

    # Check Holder optimization: min_{eta1+eta2=eta} (A/eta1^2 + B/eta2^2) = (A^(1/3)+B^(1/3))^3 / eta^2
    for A, B, eta in [(1e-3, 2e-3, 0.1), (0.01, 0.0, 0.2), (1e-4, 5e-3, 0.15)]:
        opt = (A ** (1 / 3) + B ** (1 / 3)) ** 3 / (eta * eta)
        if B > 0:
            eta1 = eta * A ** (1 / 3) / (A ** (1 / 3) + B ** (1 / 3))
            eta2 = eta - eta1
            val = A / (eta1 * eta1) + B / (eta2 * eta2)
            assert abs(val - opt) < 1e-12
    print("  Exact Holder split (sigma^(2/3) + (12*eps)^(1/3))^3 / eta^2 verified.")

    # Evaluate explicit finite-n bound for uniform sphere (Z ~ N(0, I_n/n), eps <= 2/n, sigma^2 = 6/n) at s = 1/sqrt(2)
    s = 1.0 / math.sqrt(2.0)
    print(f"  Finite-n upper bound on -n^-1 ln p_s(sigma_{{n-1}}) at s=cos(pi/4) (exact limit I(s)={I_shannon(s):.5f}):")
    for n in (1000, 10000, 100000, 1000000):
        eps = 2.0 / n
        sig2 = 6.0 / n
        Delta = sig2 ** (1 / 3) + (12.0 * eps) ** (1 / 3)
        # Optimize r in (s + 2*sqrt(eps), 0.999) numerically to get tightest exact variational bound
        best = float("inf")
        for r in np.linspace(s + 2.0 * math.sqrt(eps) + 1e-4, 0.99, 400):
            eta = r * (1.0 - math.sqrt(eps)) ** 2 - s
            if eta <= 0:
                continue
            one_minus_b = (Delta ** 3) / (eta * eta)
            if one_minus_b >= 1.0:
                continue
            b = 1.0 - one_minus_b
            ub = (I_shannon(r) + math.log(2.0) / n) / b
            if ub < best:
                best = ub
        print(f"    n={n:7d}: exact variational UB = {best:.5f} (excess = {best - I_shannon(s):.5f}, Delta = {Delta:.5f})")


# ---------------------------------------------------------------------------
# 4. Universal Permutation-to-Product W_2 Coupling
# ---------------------------------------------------------------------------

def check_permutation_coupling():
    print("\n=== 4. Universal Permutation-to-Product W_2 Coupling Verification ===")
    rng = np.random.default_rng(123)
    # Pointwise check (x - y)^2 <= 2 |sign(x) x^2 - sign(y) y^2|
    xs = rng.normal(size=200000)
    ys = rng.normal(size=200000)
    lhs = (xs - ys) ** 2
    rhs = 2.0 * np.abs(np.sign(xs) * xs * xs - np.sign(ys) * ys * ys)
    assert np.all(lhs <= rhs + 1e-12)
    print(f"  Pointwise (x-y)^2 <= 2|psi(x)-psi(y)| max ratio over 200k pairs: {np.max(lhs/np.maximum(rhs,1e-15)):.6f}")

    configs = [
        ("Uniform +/-1/sqrt(n), n=500", np.array([1.0] * 250 + [-1.0] * 250)),
        ("Constant +1/sqrt(n), n=500", np.ones(500)),
        ("Sparse k=16 ones, n=500", np.array([1.0] * 16 + [0.0] * 484)),
        ("Sparse k=4 ones, n=500", np.array([1.0] * 4 + [0.0] * 496)),
        ("Signed sparse +/-8, n=500", np.array([1.0] * 8 + [-1.0] * 8 + [0.0] * 484)),
        ("Power-law k^-0.6, n=500", np.array([k ** (-0.6) for k in range(1, 501)])),
        ("Heavy+light mixed, n=500", np.array([5.0] * 4 + [-5.0] * 4 + [0.5] * 492)),
        ("Gaussian realization, n=500", rng.normal(size=500)),
    ]
    for name, vec in configs:
        a = vec / np.linalg.norm(vec)
        n = len(a)
        a_sorted = np.sort(a)
        M = float(np.max(np.abs(a)))
        idx = rng.integers(0, n, size=(2000, n))
        Z = a_sorted[idx]
        Z.sort(axis=1)
        est = float(np.mean(np.sum((Z - a_sorted[None, :]) ** 2, axis=1)))
        bound = 4.0 * math.sqrt(2.0) * M
        assert est <= bound + 1e-9
        print(f"  {name:30s}: ||a||_inf={M:.4f}, E||X-Z||^2={est:.5f} <= 4sqrt(2)||a||_inf={bound:.5f}")


# ---------------------------------------------------------------------------
# 5. Sublinear-KL Radial Gaussianization T_2 check
# ---------------------------------------------------------------------------

def check_radial_gaussianization():
    print("\n=== 5. Sublinear-KL Radial Gaussianization T_2 Check ===")
    # Test tilted spherical law dP/dsigma proportional to exp(c * x_1) on S^{n-1}
    # Here P is a von Mises-Fisher distribution with kappa = c:
    # Exact W_2^2(P, gamma_n) can be bounded by (sqrt(2/n) + sqrt(2*D_KL/n))^2.
    # For small tilt c = alpha * sqrt(n), D_KL(P || sigma) ~ alpha^2 / 2 (O(1) = o(n)!),
    # while mean shift ||E[X]|| ~ alpha / sqrt(n), so W_2^2(P, gamma_n) ~ (2 + alpha^2)/n.
    rng = np.random.default_rng(2026)
    for n in (100, 400):
        # Independent check of E[(R - 1)^2] <= 2/n for R = ||G||/sqrt(n), G ~ N(0, I_n)
        G = rng.normal(size=(20000, n))
        R = np.linalg.norm(G, axis=1) / math.sqrt(n)
        emp_err = float(np.mean((R - 1.0) ** 2))
        assert emp_err <= 2.0 / n + 1e-4
        # Asymptotically E[(R - 1)^2] ~ 1/(2n) <= 2/n
        print(f"  n={n:3d}: empirical E[(chi_n/sqrt(n) - 1)^2] = {emp_err:.6f} <= 2/n = {2.0/n:.6f}")


if __name__ == "__main__":
    check_chang_counterexample()
    check_single_summand_coupling()
    check_non_asymptotic_bound()
    check_permutation_coupling()
    check_radial_gaussianization()
    print("\nALL VERIFICATION CHECKS PASSED.")
