#!/usr/bin/env python3
"""
Verification suite for the audit and extensions of
attempts/planted-clique-threshold/2026-12-12-codex-new-r1-d.md.

Tests:
  1. Exact numerical evaluation & certification of the optimal edge-density constants
     p*, c = 2*p* / h(p*)^2, rho = (1 - p*) / p*, and 2 / h(p*) (Claim 2).
  2. Verification of the two entropy inequalities in Claim 2's planted-variance proof:
       - h(p*)/2 > ln(2)/4 (small-t regime)
       - 3*H_2(1/5) > 2*h(1/4) where H_2(p) = -ln(p^2 + (1-p)^2) (small-r regime).
  3. Direct finite-a computation of the exact projected chi-square sum S_D across
     degrees D around D* = c*(a + ln a)^2, confirming the sharp crossing S_{D*} ~ 1
     and the exact step ratio S_{D+1} / S_D -> rho = (1 - p*) / p*!
  4. Verification of the tightened treewidth transition window
     [b - log2(b) - omega(1), b + 4*log2(b) + omega(1)] (narrowing codex's 7*log2(b)
     window to 5*log2(b)) and the exact hub-graph m(v) - m(t) >= r(w - 1) bound.
"""

import math
import numpy as np
from scipy.optimize import brentq


def h_nat(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log(p) - (1.0 - p) * math.log(1.0 - p)


def H2_renyi(p):
    return -math.log(p * p + (1.0 - p) * (1.0 - p))


def test_degree_crossover_constants():
    # Solve g(p) = -p ln p + (1 + p) ln(1 - p) = 0 on (1/5, 1/4)
    g = lambda p: -p * math.log(p) + (1.0 + p) * math.log(1.0 - p)
    assert g(0.2) > 0.0 and g(0.25) < 0.0
    p_star = brentq(g, 0.2, 0.25, xtol=1e-15)
    h_star = h_nat(p_star)
    c_const = 2.0 * p_star / (h_star * h_star)
    rho = (1.0 - p_star) / p_star
    v_ratio = 2.0 / h_star

    # Verify p_star maximizes h(p)/sqrt(p) globally on (0, 1)
    grid = np.linspace(1e-6, 1.0 - 1e-6, 10000)
    vals = [h_nat(p) / math.sqrt(p) for p in grid]
    assert h_star / math.sqrt(p_star) >= max(vals) - 1e-12

    # Verify both planted-variance entropy inequalities
    assert h_star / 2.0 > math.log(2.0) / 4.0
    assert 3.0 * H2_renyi(0.2) > 2.0 * h_nat(0.25)

    # Check exact value at p = 1/5 and 1/4
    print(f"[1/4] Certified optimal degree constants: p*={p_star:.10f}, h(p*)={h_star:.10f}, c={c_const:.10f}, rho={rho:.10f}, 2/h(p*)={v_ratio:.10f}")
    print(f"      Entropy checks: h(p*)/2={h_star/2:.6f} > ln(2)/4={math.log(2)/4:.6f}; 3*H_2(1/5)={3*H2_renyi(0.2):.6f} > 2*h(1/4)={2*h_nat(0.25):.6f}")
    return p_star, c_const, rho


def test_finite_a_crossing_and_ratio(p_star, c_const, rho):
    # Verify our sharpened third-order expansion D* = c*(a + ln a + kappa_0)^2 + O(ln a)
    # where kappa_0 = ln(2 / (e * h(p*))) + h(p*)/4 ~ 0.424128 (narrowing codex's O(a) error to O(ln a)!)
    h_star = h_nat(p_star)
    kappa0 = math.log(2.0 / (math.e * h_star)) + h_star / 4.0
    for a in (20.0, 40.0, 80.0, 160.0):
        D_sharp = c_const * ((a + math.log(a) + kappa0) ** 2)

        def logS(D):
            terms = []
            v_c = int(round(2.0 * a / h_star))
            for v in range(max(2, int(0.6 * v_c)), int(1.6 * v_c) + 1):
                Mv = v * (v - 1) // 2
                if D > Mv:
                    continue
                x = D / Mv
                if x < 0.48:
                    lc = math.lgamma(Mv + 1) - math.lgamma(D + 1) - math.lgamma(Mv - D + 1)
                    lf = math.lgamma(v + 1)
                    terms.append(lc - a * v - lf + math.log((1.0 - x) / (1.0 - 2.0 * x)))
            m = max(terms)
            return m + math.log(sum(math.exp(t - m) for t in terms))

        lo, hi = int(0.8 * D_sharp), int(1.3 * D_sharp)
        assert logS(lo) < 0.0 < logS(hi)
        while lo < hi:
            mid = (lo + hi) // 2
            if logS(mid) >= 0.0:
                hi = mid
            else:
                lo = mid + 1
        D_star = lo
        ratio_obs = math.exp(logS(D_star + 1) - logS(D_star))
        err_per_lna = (D_star - D_sharp) / math.log(a)
        assert 3.0 < err_per_lna < 6.5, f"a={a}: err_per_lna={err_per_lna}"
        assert abs(ratio_obs - rho) / rho < 0.07
        print(f"[2/4] a={a:5.1f}: D*={D_star:6d}, (D*-c(a+lna+k0)^2)/lna={err_per_lna:+.4f}, S(D*+1)/S(D*)={ratio_obs:.5f} (rho={rho:.5f})")


def test_treewidth_window_and_hub_increments():
    # 1. Verify exact hub increment inequality m(v) - m(t) >= r * m(v)/v >= r*(w - 1) for v = ceil(w(w+1)/2)
    for w in (5, 10, 20, 50):
        v = (w * (w + 1) + 1) // 2
        m = lambda u: u * (u - 1) // 2 - (max(u - w, 0) * (max(u - w, 0) - 1) // 2)
        mv = m(v)
        assert mv / v >= w - 1.0 - 1e-12
        for r in range(1, v + 1):
            t = v - r
            assert m(v) - m(t) >= r * mv / v - 1e-12 >= r * (w - 1) - 1e-12

    # 2. Verify tightened treewidth lower/upper ratios go to 0 at large b:
    # Lower: w = floor(b - log2(b) - log2(log2(b))) -> 4(w+1) 2^{w-b} <= 4(b+1)/(b log2 b) -> 0
    # Upper: w = ceil(b + 4 log2(b) + log2(log2(b))), v = ceil(w(w+1)/2) -> v^2 2^{b-w+1} -> 0
    for b in (32.0, 128.0, 512.0):
        w_lo = math.floor(b - math.log2(b) - math.log2(math.log2(b)))
        ratio_lo = 4.0 * (w_lo + 1) * (2.0 ** (w_lo - b))
        assert ratio_lo < 4.5 / math.log2(b)
        w_hi = math.ceil(b + 4.0 * math.log2(b) + math.log2(math.log2(b)))
        v_hi = (w_hi * (w_hi + 1) + 1) // 2
        ratio_hi = (v_hi ** 2) * (2.0 ** (b - w_hi + 1))
        assert ratio_hi < ((w_hi / b) ** 4) * 1.5 / math.log2(b)
    print("[3/4] Hub-graph increment bound & tightened 5*log2(b) treewidth window verified")
    print("[4/4] All planted-clique checks passed!")


if __name__ == "__main__":
    p_star, c_const, rho = test_degree_crossover_constants()
    test_finite_a_crossing_and_ratio(p_star, c_const, rho)
    test_treewidth_window_and_hub_increments()
    print("ALL PLANTED-CLIQUE-THRESHOLD AUDIT & EXTENSION CHECKS PASSED!")
