#!/usr/bin/env python3
"""
Verification suite for the audit and extensions of
attempts/learning-sparse-parities-with-noise/2026-12-12-codex-new-r1-h.md.

Tests:
  1. Decreasing-quotient KL bound & exact interactive/simultaneous constants (New Claims 1-2):
       - Verifies -ln(1+t) + t <= (-ln(1-rho) - rho)/rho^2 * t^2 for all t in [-rho, rho].
       - Verifies (1+t)ln(1+t) - t <= t^2 for all t in [-1, 1] (simultaneous forward KL).
       - Verifies binary KL lower bound d_KL(1/N || 2/3) -> ln 3 (~19.8x larger than Pinsker 1/18).
  2. Exact closed form of G(B, k) and integral identity G(2A, k) = int_0^{min(k,A)} 2 arcosh(sqrt(A/x)) dx (New Claim 3):
       - Verifies closed form B - sqrt(B(B-2k)) + k*ln((B - k + sqrt(B(B-2k)))/k) against
         numerical minimization of 2Bz/(1+z) - k ln z on (0, 1].
  3. Exact Krawtchouk 3-term recurrence & ratio lower bound v_j / v_{j-1} >= R_j = exp(arcosh(sqrt(A/j))):
       - Verifies recurrence L v_{j-1} = a_j v_j + a_{j-1} v_{j-2} directly against exact
         sphere-averaged monomials on the d-cube (d = 12, t = 2, 3) and ratio lower bound
         for all 1 <= j <= floor(A) across larger (d, t).
  4. Direct verification of F_b <= exp(G(B, k)) on small cubes (n = 6, k = 2, b = 1, 2, 3)
     and exact Gibbs-tilt inequality ln Z <= z sum E_V[X_i X'_i] (Claim 3).
"""

import itertools
import math
import numpy as np
from scipy.optimize import minimize_scalar


def test_kl_quotient_and_constants():
    # 1. Reverse KL decreasing quotient: (-ln(1+t) + t)/t^2 <= (-ln(1-rho) - rho)/rho^2 on [-rho, rho]
    for rho in (0.1, 0.5, 0.9, 0.99):
        c_rho = (-math.log(1.0 - rho) - rho) / (rho * rho)
        for t in np.linspace(-rho, rho, 500):
            if abs(t) < 1e-12:
                continue
            lhs = -math.log(1.0 + t) + t
            assert lhs <= c_rho * t * t + 1e-12
            # Verify integral representation matches
            gl_x, gl_w = np.polynomial.legendre.leggauss(120)
            s = 0.5 * (gl_x + 1.0)
            integ = 0.5 * float(np.sum(gl_w * (s * t * t / (1.0 + s * t))))
            assert abs(lhs - integ) < 1e-10

    # 2. Forward KL bound: (1+t)ln(1+t) - t <= t^2 on [-1, 1]
    for t in np.linspace(-0.999999, 1.0, 1000):
        lhs = (1.0 + t) * math.log(1.0 + t) - t
        assert lhs <= t * t + 1e-12

    # 3. Binary KL d_KL(1/N || 2/3) vs Pinsker 1/18
    for N in (2, 10, 100, 10000):
        q = 1.0 / N
        p = 2.0 / 3.0
        dkl = q * math.log(q / p) + (1.0 - q) * math.log((1.0 - q) / (1.0 - p))
        assert dkl >= 2.0 * ((p - q) ** 2) - 1e-12
    assert abs((1.0 / 10000) * math.log(1.5 / 10000) + (1.0 - 1.0 / 10000) * math.log(3.0 * (1.0 - 1.0 / 10000)) - math.log(3.0)) < 2e-3
    print("[1/4] Decreasing-quotient reverse-KL, forward-KL (1+t)ln(1+t)-t <= t^2, and d_KL(1/N||2/3) verified")


def G_closed(B, k):
    if k >= B / 2.0:
        return B
    rad = math.sqrt(B * (B - 2.0 * k))
    return B - rad + k * math.log((B - k + rad) / k)


def test_G_closed_form_and_integral():
    for B in (1.0, 4.0, 15.0, 50.0):
        for k in (0.5, 1.0, 2.0, 5.0, 20.0, 60.0):
            res = minimize_scalar(lambda z: 2.0 * B * z / (1.0 + z) - k * math.log(z), bounds=(1e-12, 1.0), method="bounded", options={"xatol": 1e-12})
            val_num = min(res.fun, B)
            val_closed = G_closed(B, k)
            assert abs(val_num - val_closed) < 1e-9, f"Mismatch at B={B}, k={k}: {val_num} vs {val_closed}"

    # Verify integral identity: G(2A, k) == int_0^{min(k, A)} 2 arcosh(sqrt(A/x)) dx
    from scipy.integrate import quad
    for A in (3.0, 12.0):
        for k in (1.0, 2.5, 6.0, 15.0):
            hi = min(k, A)
            val_int, _ = quad(lambda x: 2.0 * math.acosh(math.sqrt(A / x)), 0.0, hi, epsabs=1e-11, epsrel=1e-11)
            assert abs(val_int - G_closed(2.0 * A, k)) < 1e-8, f"Integral mismatch at A={A}, k={k}: {val_int} vs {G_closed(2.0*A, k)}"
    print("[2/4] Exact closed form G(B, k) and integral identity G(2A, k) = int 2 arcosh(sqrt(A/x)) dx verified")


def test_krawtchouk_recurrence_and_ratio():
    # 1. Exact check on d = 12, t = 2, 3 against direct sphere averages
    d = 12
    for t in (2, 3):
        L = d - 2 * t
        A = (L * L) / (4.0 * d)
        # Exact sphere-averaged q_j = (1/C(d,t)) sum_{r=0}^j (-1)^r C(j,r) C(d-j, t-r)
        q = []
        v = []
        tot = math.comb(d, t)
        for j in range(d + 1):
            s = sum(((-1) ** r) * math.comb(j, r) * math.comb(d - j, t - r) for r in range(min(j, t) + 1) if 0 <= t - r <= d - j)
            qj = s / tot
            q.append(qj)
            v.append(math.sqrt(math.comb(d, j)) * qj)
        # Check 3-term recurrence: L v_{j-1} = a_j v_j + a_{j-1} v_{j-2}
        for j in range(1, d + 1):
            aj = math.sqrt(j * (d - j + 1))
            aj_prev = math.sqrt((j - 1) * (d - j + 2)) if j >= 2 else 0.0
            v_prev2 = v[j - 2] if j >= 2 else 0.0
            assert abs(L * v[j - 1] - (aj * v[j] + aj_prev * v_prev2)) < 1e-11
        # Check ratio lower bound for 1 <= j <= floor(A)
        for j in range(1, int(math.floor(A)) + 1):
            Rj = math.exp(math.acosh(math.sqrt(A / j)))
            assert v[j] / v[j - 1] >= Rj - 1e-11

    # 2. Larger (d=200, t=60 -> L=80, A=8) ratio induction check
    d, t = 200, 60
    L = d - 2 * t
    A = (L * L) / (4.0 * d)  # 8.0
    v = [1.0, L / math.sqrt(d)]
    for j in range(2, int(math.floor(A)) + 1):
        aj = math.sqrt(j * (d - j + 1))
        aj_prev = math.sqrt((j - 1) * (d - j + 2))
        v.append((L * v[j - 1] - aj_prev * v[j - 2]) / aj)
    for j in range(1, int(math.floor(A)) + 1):
        Rj = math.exp(math.acosh(math.sqrt(A / j)))
        assert v[j] / v[j - 1] >= Rj - 1e-11
    print("[3/4] Krawtchouk 3-term recurrence & ratio lower bound v_j/v_{j-1} >= exp(arcosh(sqrt(A/j))) verified")


def test_Fb_and_gibbs_tilt():
    rng = np.random.default_rng(20261213)
    # Verify F_b <= exp(G(B, k)) on n = 6, k = 2 across random 2^b-partitions of {+-1}^6 x {+-1}
    n, k = 6, 2
    N_cube = 1 << n
    X = np.array([[1.0 if ((x >> i) & 1) == 0 else -1.0 for i in range(n)] for x in range(N_cube)])
    subsets = list(itertools.combinations(range(n), k))
    # Build (N_cube, C(n,k)) matrix of chi_S(X)
    chi = np.column_stack([np.prod(X[:, list(S)], axis=1) for S in subsets])
    # Full null space has 2*N_cube states (X, Y) with h_S(X, Y) = Y * chi_S(X)
    H_all = np.vstack([chi, -chi])  # (2*N_cube, C(n,k))
    for b in (1, 2, 3):
        B = b * math.log(2.0)
        ub = math.exp(G_closed(B, k))
        for _ in range(25):
            # Random partition into 2^b cells
            labels = rng.integers(0, 1 << b, size=2 * N_cube)
            val = 0.0
            for c in range(1 << b):
                idx = np.where(labels == c)[0]
                if len(idx) == 0:
                    continue
                p_c = len(idx) / (2.0 * N_cube)
                means = H_all[idx].mean(axis=0)
                val += p_c * float(np.sum(means ** 2))
            assert val <= ub + 1e-11

    # Verify Claim 3 Gibbs-tilt inequality ln Z <= z * sum E_V[X_i X'_i] on random cell A subset {+-1}^6
    for _ in range(15):
        A_idx = rng.choice(N_cube, size=16, replace=False)
        XA = X[A_idx]  # (16, 6)
        z = 0.3
        # Pairwise products X_i X'_i for all (x, x') in A x A
        prods = XA[:, None, :] * XA[None, :, :]  # (16, 16, 6)
        weights = np.prod(1.0 + z * prods, axis=2)  # (16, 16)
        Z = float(weights.mean())
        V = weights / weights.sum()
        sum_E_V = float(np.sum(V[:, :, None] * prods))
        assert math.log(Z) <= z * sum_E_V + 1e-12
    print("[4/4] F_b <= exp(G(B, k)) bound & Claim 3 Gibbs-tilt inequality ln Z <= z sum E_V[X_i X'_i] verified")


if __name__ == "__main__":
    test_kl_quotient_and_constants()
    test_G_closed_form_and_integral()
    test_krawtchouk_recurrence_and_ratio()
    test_Fb_and_gibbs_tilt()
    print("ALL LEARNING-SPARSE-PARITIES-WITH-NOISE AUDIT & EXTENSION CHECKS PASSED!")
