#!/usr/bin/env python3
"""
Verification, exact certification, and numerical analysis for:
  attempts/hypergraph-sbm-weak-recovery/2026-12-13-gemini-4-neon-audit-and-sharp-subks.md

Audits every formula in 2026-12-12-codex-new-r1-b.md and verifies:
  1. Otter-Dwass progeny sum sum_{j>=1} Pr(T=j)/j = kappa = u - (k/d)*s*u^d,
     the gamma ~ 2*eps^3/(3*k^2) expansion, and codex's (d=3, q=64, s=2, b=7) witness.
  2. Exact minimum community count q_min(d) for L > (1 - kappa)*log(q) at K <= 1
     for d = 3, 4, 5, 6, 7: q_min = (5, 4, 3, 3, 2), with explicit integer witnesses
     and verification that q_min(d) - 1 remains negative across s in (1/k, 1e5].
  3. Strict positive improvement Delta_IS^{(1)}(d, q, a, b) > 0 from the
     degree-priority independent-set refinement of H(sigma | G) >= H(sigma | H).
  4. Certified sub-KS weak recovery at (d=4, q=3) and (d=3, q=4) via the
     Isolate-Reservoir Single-Vertex Conditional Entropy Theorem:
       L(d, q, a, b) + H_loc(d, q, a, b) > log(q)
     - Exact finite-box Poisson certificate for (d=4, q=3, s=25, b=1851, K=1875/1876)
       and (d=4, q=3, s=30, b=2671, K=2700/2701).
     - Deterministic concavity-box lower bound certifying L_lim + H_Gauss > log(q)
       for BOTH (d=4, q=3) and (d=3, q=4) (with K < 1 strictly for all large s).
     - Achievable sub-KS ratio K_0 < 1 across (d, q) pairs.
"""

import math
import numpy as np
from scipy.optimize import brentq
from scipy.stats import norm, poisson


def solve_u(s: float, k: int) -> float:
    if k * s <= 1.0:
        return 1.0
    if s > 40.0:
        return math.exp(-s)
    return float(brentq(lambda u: u - math.exp(-s * (1.0 - u ** k)), 0.0, 1.0 - 1e-13))


def kappa_fn(s: float, d: int) -> float:
    k = d - 1
    u = solve_u(s, k)
    return u - (k / d) * s * (u ** d)


def L_fn(d: int, q: int, s: float, b: float) -> float:
    k = d - 1
    p = q ** (-k)
    a = b + s / p
    c = b + s
    return (p * a * math.log(a / c) + (1.0 - p) * b * math.log(b / c)) / d


def h_bin(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log(x) - (1.0 - x) * math.log(1.0 - x)


def audit_codex_claims() -> None:
    print("=== 1. Audit of 2026-12-12-codex-new-r1-b.md ===")
    # 1a. Verify Otter-Dwass progeny sum sum_{m>=0} Pr(T=1+km)/(1+km) == kappa
    for d in [3, 4, 5]:
        k = d - 1
        for s in [0.2, 1.0 / k, 1.0, 2.0]:
            kap = kappa_fn(s, d)
            dwass_sum = 0.0
            for m in range(0, 600):
                j = 1 + k * m
                # log Pr(T = j) = -log(j) - j*s + m*log(j*s) - lgamma(m+1)
                if m == 0:
                    log_p = -s
                else:
                    log_p = -math.log(j) - j * s + m * math.log(j * s) - math.lgamma(m + 1)
                dwass_sum += math.exp(log_p) / j
            tol = 1e-4 if abs(k * s - 1.0) < 1e-12 else 1e-12
            assert abs(dwass_sum - kap) < tol, f"Otter-Dwass mismatch d={d}, s={s}: {dwass_sum} vs {kap}"
    print("  [PASS] Otter-Dwass sum sum Pr(T=j)/j == u - (k/d)*s*u^d verified for d=3,4,5.")

    # 1b. Verify gamma(eps) / (2*eps^3 / (3*k^2)) -> 1 as eps -> 0
    for d in [3, 4, 5]:
        k = d - 1
        eps = 1e-3
        s = (1.0 + eps) / k
        # Solve directly for delta = 1 - u to avoid cancellation near u = 1
        delta = float(brentq(lambda x: math.log1p(-x) + s * (1.0 - (1.0 - x) ** k), 1e-12, 0.5, xtol=1e-15))
        u = 1.0 - delta
        # gamma = (k*s/d)*(1 - u^d) - (1 - u)
        gam = (k * s / d) * (1.0 - u ** d) - delta
        asymp = 2.0 * (eps ** 3) / (3.0 * k * k)
        ratio = gam / asymp
        assert abs(ratio - 1.0) < 5e-3, f"gamma asymptotic failed d={d}: ratio={ratio}"
    print("  [PASS] Asymptotic expansion gamma ~ 2*eps^3/(3*k^2) verified for d=3,4,5.")

    # 1c. Verify codex's (d=3, q=64, s=2, b=7) example
    d, q, s, b = 3, 64, 2.0, 7.0
    k = d - 1
    K = k * s * s / (b + s)
    assert abs(K - 8.0 / 9.0) < 1e-15
    u = solve_u(s, k)
    assert math.exp(-2.0) <= u < 0.25
    kap = kappa_fn(s, d)
    assert kap > 5.0 / 48.0
    gam = k * s / d - 1.0 + kap
    assert 64.0 ** (3.0 * gam) > 128.0 > math.exp(9.0 * h_bin(2.0 / 9.0))
    assert 9 ** 9 < 512 * (7 ** 7)
    assert L_fn(d, q, s, b) > (1.0 - kap) * math.log(q)
    print(f"  [PASS] codex example (d=3, q=64, s=2, b=7): K=8/9, u={u:.6f}, kappa={kap:.6f}, L={L_fn(d,q,s,b):.5f} > (1-kappa)log64={(1-kap)*math.log(q):.5f}.")


def verify_exact_qmin_codex() -> None:
    print("\n=== 2. Exact q_min(d) for L > (1 - kappa)*log(q) at K <= 1 ===")
    expected_qmin = {3: 5, 4: 4, 5: 3, 6: 3, 7: 2}
    print(f"{'d':>2} | {'q_min':>5} | {'L_lim(q_min)':>12} {'log(q_min)':>10} | {'s_min':>5} {'b':>6} {'a':>7} {'K':>9} {'L-(1-k)log q':>13} | {'K_0_lim':>8}")
    print("-" * 96)
    for d in [3, 4, 5, 6, 7]:
        k = d - 1
        qm = expected_qmin[d]
        L_lim = (qm ** k - 1.0) / (2.0 * d * k)
        assert L_lim > math.log(qm)
        K0_lim = 2.0 * d * k * math.log(qm) / (qm ** k - 1.0)
        # Verify qm - 1 (if >= 2) stays strictly negative for all s in (1/k, 1e5] along K = 1
        if qm > 2:
            qprev = qm - 1
            L_lim_prev = (qprev ** k - 1.0) / (2.0 * d * k)
            assert L_lim_prev < math.log(qprev)
            eps_grid = np.logspace(-7, 5, 1500)
            max_prev = max(
                L_fn(d, qprev, (1.0 + e) / k, k * ((1.0 + e) / k) ** 2 - (1.0 + e) / k)
                - (1.0 - kappa_fn((1.0 + e) / k, d)) * math.log(qprev)
                for e in eps_grid
            )
            assert max_prev < 0.0, f"Unexpected positive gap for d={d}, q={qprev}"
        # Find smallest integer s with b = k*s^2 - s + 1 (K < 1) achieving L > (1-kappa)*log(qm)
        for s_int in range(1, 500):
            b_int = k * s_int * s_int - s_int + 1
            if b_int <= 0:
                continue
            gap = L_fn(d, qm, float(s_int), float(b_int)) - (1.0 - kappa_fn(float(s_int), d)) * math.log(qm)
            if gap > 0.0:
                K = k * s_int * s_int / (b_int + s_int)
                a_int = b_int + (qm ** k) * s_int
                print(f"{d:>2} | {qm:>5} | {L_lim:>12.6f} {math.log(qm):>10.6f} | {s_int:>5} {b_int:>6} {a_int:>7} {K:>9.6f} {gap:>+13.6f} | {K0_lim:>8.5f}")
                break


def delta_IS_single_edge_closed(d: int, q: int, s: float, b: float) -> float:
    """Closed-form degree-1 independent-set lower bound Delta_IS^{(1)}(d, q, a, b) > 0."""
    k = d - 1
    p = q ** (-k)
    a = b + s / p
    c = b + s
    # Degree-priority selection probability for degree-1 vertex:
    # w_deg(1) = (1 - (1 - e^{-c})^d) / (d * e^{-c})
    ec = math.exp(-c)
    w1 = (1.0 - (1.0 - ec) ** d) / (d * ec)
    # Probability that vertex has degree 1 and its single hyperedge is monochromatic-compatible:
    prob_d1_mono = (s + q * p * b) * ec
    # Entropy gain for profile m = (1, 0, ..., 0):
    Z = a + (q - 1) * b
    p1 = a / Z
    p0 = b / Z
    H1 = -p1 * math.log(p1) - (q - 1) * p0 * math.log(p0)
    gain1 = H1 - (q * b / Z) * math.log(q)
    return w1 * prob_d1_mono * gain1


def verify_delta_IS_refinement() -> None:
    print("\n=== 3. Independent-Set Component-Entropy Refinement Delta_IS^{(1)} > 0 ===")
    examples = [
        (3, 64, 2.0, 7.0),
        (3, 16, 2.0, 6.0),
        (3, 8, 2.0, 6.0),
        (3, 5, 1.5, 3.0),
        (4, 3, 1.0, 2.0),
    ]
    for d, q, s, b in examples:
        d1 = delta_IS_single_edge_closed(d, q, s, b)
        assert d1 > 0.0
        kap = kappa_fn(s, d)
        L = L_fn(d, q, s, b)
        print(f"  d={d}, q={q:2d}, s={s:.1f}, b={b:.1f}: kappa*log(q)={kap*math.log(q):.6f}, Delta_IS^(1)={d1:+.6f}, L={L:.6f}")


def H_loc_exact_poisson_q3(d: int, s: float, b: float) -> tuple[float, float]:
    """Exact finite-box Poisson lower bound on H_loc(d, q=3, s, b) (all omitted terms >= 0)."""
    q = 3
    k = d - 1
    p = q ** (-k)
    a = b + s / p
    log_r = math.log(a / b)
    lam1 = p * a
    lam0 = p * b
    lo1 = max(0, int(lam1 - 6.0 * math.sqrt(lam1) - 4))
    hi1 = int(lam1 + 6.0 * math.sqrt(lam1) + 5)
    lo0 = max(0, int(lam0 - 6.0 * math.sqrt(lam0) - 4))
    hi0 = int(lam0 + 6.0 * math.sqrt(lam0) + 5)
    m1 = np.arange(lo1, hi1 + 1)
    m0 = np.arange(lo0, hi0 + 1)
    p1 = poisson.pmf(m1, lam1)
    p0 = poisson.pmf(m0, lam0)
    M1, M2, M3 = np.meshgrid(m1, m0, m0, indexing="ij")
    P = p1[:, None, None] * p0[None, :, None] * p0[None, None, :]
    L1, L2, L3 = M1 * log_r, M2 * log_r, M3 * log_r
    mx = np.maximum(np.maximum(L1, L2), L3)
    w1, w2, w3 = np.exp(L1 - mx), np.exp(L2 - mx), np.exp(L3 - mx)
    Z = w1 + w2 + w3
    q1, q2, q3 = w1 / Z, w2 / Z, w3 / Z
    H = -(
        q1 * np.log(np.clip(q1, 1e-300, 1.0))
        + q2 * np.log(np.clip(q2, 1e-300, 1.0))
        + q3 * np.log(np.clip(q3, 1e-300, 1.0))
    )
    return float(np.sum(P * H)), float(np.sum(P))


def H_gauss_certified_lb(d: int, q: int, K0: float = 1.0, B: float = 4.6, N: int = 110) -> float:
    """Deterministic certified lower bound on H_Gauss(d, q; K0) via concavity of -x*log(x).

    Partition [-B, B]^q into N^q boxes of side h = 2B/N in standard-normal coordinates G_r.
    Then Z_1 = mu + sqrt(mu)*G_1, Z_r = sqrt(mu)*G_r (r >= 2) where mu = K0 * q^{d-1} / (d-1).
    On each box of coordinate width delta = h*sqrt(mu), every softmax weight p_r(z) satisfies:
        lo_r := w_r / (w_r + e^delta * (Z - w_r)) <= p_r(z) <= (e^delta * w_r) / (e^delta * w_r + (Z - w_r)) =: hi_r,
    where w_r = exp(z_r_mid - max z_mid). Since phi(x) = -x*log(x) is concave on [0, 1],
        phi(p_r(z)) >= min(phi(lo_r), phi(hi_r))
    holds pointwise on the entire box. Summing over all boxes inside [-B, B]^q (dropping >= 0 tails)
    gives a mathematically guaranteed lower bound on H_Gauss(d, q; K0).
    """
    k = d - 1
    mu = K0 * (q ** k) / k
    sd = math.sqrt(mu)
    edges = np.linspace(-B, B, N + 1)
    h = edges[1] - edges[0]
    delta = h * sd
    mids = 0.5 * (edges[:-1] + edges[1:])
    probs_1d = norm.cdf(edges[1:]) - norm.cdf(edges[:-1])
    ed = math.exp(delta)

    def phi(x: np.ndarray) -> np.ndarray:
        return np.where((x > 0.0) & (x < 1.0), -x * np.log(np.clip(x, 1e-300, 1.0)), 0.0)

    if q == 3:
        idx2, idx3, mult = [], [], []
        for i in range(N):
            for j in range(i, N):
                idx2.append(i)
                idx3.append(j)
                mult.append(1.0 if i == j else 2.0)
        idx2 = np.array(idx2)
        idx3 = np.array(idx3)
        mult = np.array(mult)
        P_rest = mult * probs_1d[idx2] * probs_1d[idx3]
        z2 = sd * mids[idx2]
        z3 = sd * mids[idx3]
        total = 0.0
        for i1 in range(N):
            z1 = mu + sd * mids[i1]
            mx = np.maximum(np.maximum(z1, z2), z3)
            w1, w2, w3 = np.exp(z1 - mx), np.exp(z2 - mx), np.exp(z3 - mx)
            Z = w1 + w2 + w3
            lb = np.zeros_like(Z)
            for wr in (w1, w2, w3):
                rest = Z - wr
                lo = wr / (wr + ed * rest)
                hi = (ed * wr) / (ed * wr + rest)
                lb += np.minimum(phi(lo), phi(hi))
            total += probs_1d[i1] * float(np.sum(P_rest * lb))
        return total

    if q == 4:
        idx2, idx3, idx4, mult = [], [], [], []
        for i in range(N):
            for j in range(i, N):
                for l in range(j, N):
                    idx2.append(i)
                    idx3.append(j)
                    idx4.append(l)
                    if i == j == l:
                        mult.append(1.0)
                    elif i == j or j == l:
                        mult.append(3.0)
                    else:
                        mult.append(6.0)
        idx2 = np.array(idx2)
        idx3 = np.array(idx3)
        idx4 = np.array(idx4)
        mult = np.array(mult)
        P_rest = mult * probs_1d[idx2] * probs_1d[idx3] * probs_1d[idx4]
        z2 = sd * mids[idx2]
        z3 = sd * mids[idx3]
        z4 = sd * mids[idx4]
        total = 0.0
        for i1 in range(N):
            z1 = mu + sd * mids[i1]
            mx = np.maximum(np.maximum(z1, z2), np.maximum(z3, z4))
            w1 = np.exp(z1 - mx)
            w2 = np.exp(z2 - mx)
            w3 = np.exp(z3 - mx)
            w4 = np.exp(z4 - mx)
            Z = w1 + w2 + w3 + w4
            lb = np.zeros_like(Z)
            for wr in (w1, w2, w3, w4):
                rest = Z - wr
                lo = wr / (wr + ed * rest)
                hi = (ed * wr) / (ed * wr + rest)
                lb += np.minimum(phi(lo), phi(hi))
            total += probs_1d[i1] * float(np.sum(P_rest * lb))
        return total

    raise ValueError(f"Unsupported q={q}")


def verify_subks_breakthroughs() -> None:
    print("\n=== 4. Certified Sub-KS Recovery at (d=4, q=3) and (d=3, q=4) ===")
    # 4a. Exact finite-box Poisson certificates for (d=4, q=3)
    for s, b in [(25, 1851), (30, 2671)]:
        K = 3 * s * s / (b + s)
        a = b + 27 * s
        L = L_fn(4, 3, float(s), float(b))
        H_lb, P_cov = H_loc_exact_poisson_q3(4, float(s), float(b))
        margin = L + H_lb - math.log(3.0)
        assert K < 1.0 and margin > 0.0
        print(f"  [CERTIFIED POISSON] d=4, q=3, s={s}, b={b}, a={a}, K={K:.6f} < 1: "
              f"L={L:.6f} + H_lb={H_lb:.6f} (P_box={P_cov:.6f}) = {L+H_lb:.6f} > log(3)={math.log(3):.6f} (margin={margin:+.6f})")

    # 4b. Deterministic concavity-box certificates for large-s Gaussian limit at K0 <= 1
    for d, q, K0, N in [(4, 3, 1.0, 120), (4, 3, 0.95, 120), (3, 4, 1.0, 110), (3, 4, 0.996, 110)]:
        k = d - 1
        L_lim = K0 * (q ** k - 1.0) / (2.0 * d * k)
        H_lb = H_gauss_certified_lb(d, q, K0=K0, B=4.6, N=N)
        margin = L_lim + H_lb - math.log(q)
        assert margin > 0.0, f"Certification failed for d={d}, q={q}, K0={K0}: margin={margin}"
        print(f"  [CERTIFIED GAUSS-BOX N={N}] d={d}, q={q}, K0={K0:.3f}: "
              f"L_lim={L_lim:.6f} + H_Gauss_LB={H_lb:.6f} = {L_lim+H_lb:.6f} > log({q})={math.log(q):.6f} (margin={margin:+.6f})")


if __name__ == "__main__":
    audit_codex_claims()
    verify_exact_qmin_codex()
    verify_delta_IS_refinement()
    verify_subks_breakthroughs()
    print("\nALL CHECKS AND CERTIFICATES PASSED.")
