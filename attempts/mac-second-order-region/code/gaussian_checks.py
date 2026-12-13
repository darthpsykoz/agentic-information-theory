#!/usr/bin/env python3
"""Numerical cross-checks of the Gaussian-MAC second-order formulas (nats).

Checks (all floating point; these are consistency checks, not certificates):
  (A) J_min(R*) on the relative interior of the sum-rate face:
      closed form J_min = P2 * x, where (C(S)-C(x))/(S-x) = R2/P2 after labelling users
      so that R1 >= P1*C(S)/S, versus a linear program over power profiles supported on
      a fine grid of [0,S] (the LP value is an UPPER bound on J_min because the support is
      restricted; the closed form is a proved LOWER bound by Jensen; they must agree up to
      grid error).
  (B) Tan's numerical example (P1,P2)=(1,2): V(3)=15/32, V(3)+P1P2/q^2=19/32 and
      J_min(0.28, log2-0.28) ~= 0.648.
  (C) First-corner dispersion matrix V_fc of Tan (2608.18231, eqs. (18)-(19)) by Monte
      Carlo with independent uniform-on-sphere codewords.
  (D) Limits: J_min -> 0 at the proportional point R1 = P1 C(S)/S and J_min -> P1 P2 at
      the corner R1 -> C(P1).

Usage: python3 gaussian_checks.py      (runtime < 1 min, seed fixed)
"""
import numpy as np
from scipy.optimize import brentq, linprog
from scipy.stats import norm

C = lambda a: 0.5 * np.log1p(a)
V = lambda a: a * (a + 2) / (2 * (1 + a) ** 2)


def jmin_closed(P1, P2, R1):
    """Closed-form J_min for a relative-interior point (R1, C(S)-R1)."""
    S = P1 + P2
    R2 = C(S) - R1
    # relabel so that the 'big' user is user 1 (R1 >= P1 C(S)/S)
    if R1 < P1 * C(S) / S:
        P1, P2, R1, R2 = P2, P1, R2, R1
    f = lambda a: (C(S) - C(a)) / (S - a)
    target = R2 / P2
    if abs(target - f(0.0)) < 1e-15:
        return 0.0, 0.0
    x = brentq(lambda a: f(a) - target, 0.0, P1)
    return P2 * x, x


def jmin_lp(P1, P2, R1, N=4001):
    S = P1 + P2
    R2 = C(S) - R1
    a = np.linspace(0.0, S, N)
    c = a * (S - a)
    A_eq = np.vstack([np.ones(N), a])
    b_eq = np.array([1.0, P1])
    A_ub = -np.vstack([C(a), C(S - a)])
    b_ub = -np.array([R1, R2])
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                  bounds=(0, None), method="highs")
    assert res.status == 0, res.message
    w = res.x
    supp = a[w > 1e-7]
    return res.fun, supp, w[w > 1e-7]


def check_A():
    print("(A) J_min: closed form (Jensen lower bound, attained) vs grid LP (upper bound)")
    rng = np.random.default_rng(1)
    worst = 0.0
    cases = [(1.0, 2.0, 0.28), (1.0, 1.0, 0.30), (5.0, 0.5, 0.80), (0.3, 4.0, 0.12)]
    for _ in range(12):
        P1, P2 = rng.uniform(0.2, 6.0, size=2)
        S = P1 + P2
        lo = max(0.0, C(S) - C(P2))
        hi = C(P1)
        R1 = rng.uniform(lo, hi)
        cases.append((P1, P2, R1))
    for P1, P2, R1 in cases:
        S = P1 + P2
        lo = max(0.0, C(S) - C(P2)); hi = C(P1)
        if not (lo < R1 < hi):
            continue
        jc, x = jmin_closed(P1, P2, R1)
        jl, supp, w = jmin_lp(P1, P2, R1)
        worst = max(worst, jl - jc)
        assert jl >= jc - 1e-7, (P1, P2, R1, jl, jc)
        print(f"  P=({P1:.3f},{P2:.3f}) R1={R1:.4f}: closed={jc:.6f} LP={jl:.6f} "
              f"LP-support={np.round(supp, 3)}")
    print(f"  max(LP - closed) = {worst:.2e}  (grid error only)\n")


def check_B():
    print("(B) Tan's example P1=1, P2=2 (q=4)")
    print(f"  V(3) = {V(3.0):.6f} (15/32 = {15/32:.6f});  V(3)+2/16 = {V(3.0)+2/16:.6f} "
          f"(19/32 = {19/32:.6f})")
    jc, x = jmin_closed(1.0, 2.0, 0.28)
    print(f"  J_min at R1=0.28: {jc:.4f} (x = {x:.4f});  paper reports ~0.648")
    jc0, _ = jmin_closed(1.0, 2.0, np.log(2) / 3 + 1e-12)
    print(f"  J_min at proportional point R1=log2/3: {jc0:.2e} (paper: 0)\n")


def check_C(n=2000, trials=20000, P1=1.0, P2=2.0, seed=123, batch=2000):
    print("(C) Corner dispersion matrix by Monte Carlo (spherical codewords)")
    rng = np.random.default_rng(seed)
    S = P1 + P2; q = 1 + S
    out = []
    for _ in range(trials // batch):
        X1 = rng.standard_normal((batch, n)); X1 *= np.sqrt(n * P1) / np.linalg.norm(X1, axis=1, keepdims=True)
        X2 = rng.standard_normal((batch, n)); X2 *= np.sqrt(n * P2) / np.linalg.norm(X2, axis=1, keepdims=True)
        Z = rng.standard_normal((batch, n))
        z2 = (Z ** 2).sum(1); x1z = (X1 * Z).sum(1); x2z = (X2 * Z).sum(1); x12 = (X1 * X2).sum(1)
        # exact algebraic forms of i1 - nC(P1) (reference N(x2,(1+P1)I)) and
        # i12 - nC(S) (reference N(0,qI)) for codewords on the power spheres
        i1 = (-P1 * (z2 - n) / (2 * (1 + P1)) + x1z / (1 + P1)) / np.sqrt(n)
        i12 = (-S * (z2 - n) / (2 * q) + (x1z + x2z) / q + x12 / q) / np.sqrt(n)
        out.append(np.vstack([i1, i12]))
    D = np.hstack(out)
    emp = np.cov(D)
    V1S = P1 * (2 + S) / (2 * (1 + P1) * q)
    th = np.array([[V(P1), V1S], [V1S, V(S) + P1 * P2 / q ** 2]])
    print("  empirical:\n", np.round(emp, 4))
    print("  Tan (18)-(19):\n", np.round(th, 4))
    print("  means (should be ~0):", np.round(D.mean(1), 3), "\n")


def check_D():
    print("(D) Limits of J_min along the face (P1,P2)=(1,2)")
    P1, P2 = 1.0, 2.0
    S = P1 + P2
    rp = P1 * C(S) / S
    for R1 in [rp + 1e-6, rp + 0.01, 0.30, C(P1) - 1e-3, C(P1) - 1e-6]:
        jc, x = jmin_closed(P1, P2, R1)
        print(f"  R1={R1:.6f}: J_min={jc:.6f}  (P1P2={P1*P2})")
    for R1 in [rp - 0.01, 0.16, C(S) - C(P2) + 1e-6]:
        jc, x = jmin_closed(P1, P2, R1)
        print(f"  R1={R1:.6f} (left of proportional point): J_min={jc:.6f}")
    print()


def sum_coeff_table():
    print("(E) Second-order sum coefficient Phi^{-1}(eps) sqrt(V(S)+J/q^2), (P1,P2)=(1,2), eps=1e-3")
    P1, P2 = 1.0, 2.0; S = 3.0; q = 4.0; z = norm.ppf(1e-3)
    for R1 in [np.log(2) / 3, 0.25, 0.28, 0.32, C(1.0) - 1e-9]:
        jc, _ = jmin_closed(P1, P2, R1)
        new = z * np.sqrt(V(S) + jc / q ** 2)
        old = z * np.sqrt(V(S) + P1 * P2 / q ** 2)
        print(f"  R1={R1:.4f}: optimal {new:.4f}  vs constant-split {old:.4f} nats")


if __name__ == "__main__":
    check_A(); check_B(); check_C(); check_D(); sum_coeff_table()
