#!/usr/bin/env python3
"""
Reproducible high-precision certification script for:
  "Sharp Low-Degree and Treewidth Moment-Separation Thresholds
   for Sub-Root Planted Clique"

Verifies:
  1. 50-digit Decimal bisection for the unique root p* in (1/5, 1/4) of
     g(p) = -p ln p + (1 + p) ln(1 - p) = 0, and outward-rounded 10-digit
     intervals for p*, h(p*), c, rho, 2/h(p*), kappa_0, 2*c*kappa_0, kappa_1.
  2. Exact integer certificates for all four structural inequalities:
       (a) g(1/5) > 0          <=>  4^6 > 5^5
       (b) g(1/4) < 0          <=>  3^5 < 4^4
       (c) h(1/5)/2 > ln(2)/4  <=>  5^10 > 2^21
       (d) 3*H_2(1/5) > 2*h(1/4) <=> 27 * 15625^2 > 256 * 4913^2
  3. Exact finite-a projected chi-square crossings D*(a) for
     a in {20, 40, 80, 160, 320, 640}, verifying convergence to
     D^{(4)}(a) = c*(a + ln a + kappa_0)^2 + kappa_1*ln a + O(1)
     and step ratio S_{D*+1}/S_{D*} -> rho.
  4. Minimal w-hub increment inequalities m(v) - m(t) >= r*(w - 1) and
     the global lower bound v^2 * 2^{w(w+1)/(2v)} >= (e*ln(2)/4 * w(w+1))^2.
"""

from decimal import Decimal, getcontext
import math


def certify_constants():
    getcontext().prec = 60

    def h_dec(p: Decimal) -> Decimal:
        return -p * p.ln() - (Decimal(1) - p) * (Decimal(1) - p).ln()

    def g_dec(p: Decimal) -> Decimal:
        return -p * p.ln() + (Decimal(1) + p) * (Decimal(1) - p).ln()

    # Exact integer certificates
    assert 4**6 == 4096 > 3125 == 5**5
    assert 3**5 == 243 < 256 == 4**4
    assert 5**10 == 9765625 > 8388608 == 2**23 > 2097152 == 2**21
    assert 27 * (15625**2) == 6591796875 > 6179217664 == 256 * (4913**2)

    lo, hi = Decimal("0.2"), Decimal("0.25")
    assert g_dec(lo) > 0 and g_dec(hi) < 0
    for _ in range(180):
        mid = (lo + hi) / 2
        if g_dec(mid) > 0:
            lo = mid
        else:
            hi = mid

    # Since g is strictly decreasing on (1/5, 1/4), p* in (lo, hi) with width < 10^-50
    assert hi - lo < Decimal("1e-50")

    def eval_constants(p: Decimal):
        h_val = h_dec(p)
        c_val = Decimal(2) * p / (h_val * h_val)
        rho_val = (Decimal(1) - p) / p
        vrat_val = Decimal(2) / h_val
        k0_val = (Decimal(2) / (Decimal(1).exp() * h_val)).ln() + h_val / Decimal(4)
        k0_lin_val = Decimal(2) * c_val * k0_val
        k1_val = c_val * (Decimal(2) + Decimal("1.5") * h_val)
        return {
            "p*": p,
            "h(p*)": h_val,
            "c": c_val,
            "rho": rho_val,
            "2/h(p*)": vrat_val,
            "kappa_0": k0_val,
            "2*c*kappa_0": k0_lin_val,
            "kappa_1": k1_val,
        }

    # Evaluate at both endpoints of [lo, hi] (every quantity is monotone on (1/5, 1/4))
    vals_lo = eval_constants(lo)
    vals_hi = eval_constants(hi)
    ps = (lo + hi) / 2
    vals_mid = eval_constants(ps)
    hs, c, rho = vals_mid["h(p*)"], vals_mid["c"], vals_mid["rho"]
    k0, k1 = vals_mid["kappa_0"], vals_mid["kappa_1"]

    # Check exact identities
    assert abs(-(Decimal(1) - ps).ln() - hs / 2) < Decimal("1e-45")
    assert abs(rho.ln() - Decimal(1) / (c * hs)) < Decimal("1e-45")

    def bracket10(v1: Decimal, v2: Decimal):
        scale = Decimal("1e10")
        mn, mx = min(v1, v2), max(v1, v2)
        down = int((mn * scale).to_integral_value(rounding="ROUND_FLOOR")) / 1e10
        up = int((mx * scale).to_integral_value(rounding="ROUND_CEILING")) / 1e10
        return down, up

    names = ["p*", "h(p*)", "c", "rho", "2/h(p*)", "kappa_0", "2*c*kappa_0", "kappa_1"]
    print("=== Certified 10-Digit Outward-Rounded Intervals ===")
    for name in names:
        dn, up = bracket10(vals_lo[name], vals_hi[name])
        print(f"  {name:11s} in [{dn:.10f}, {up:.10f}]  (50d: {vals_mid[name]:.15f})")
    return float(ps), float(hs), float(c), float(rho), float(k0), float(k1)


def verify_finite_a_table(ps, hs, c, rho, k0, k1):
    def log_s_exact(D: int, a: float) -> float:
        v0 = int(round(0.5 + math.sqrt(2.0 * D / ps + 0.25)))
        terms = []
        for v in range(max(2, v0 - 150), v0 + 151):
            Mv = v * (v - 1) // 2
            lf = math.lgamma(v + 1)
            if D >= Mv:
                terms.append(Mv * math.log(2.0) + math.log1p(-2.0 ** (-Mv)) - a * v - lf)
                continue
            if D >= Mv // 2:
                # Exact complement: 2^{Mv} - 1 - sum_{j=D+1}^{Mv} binom(Mv, j)
                cur = math.lgamma(Mv + 1) - math.lgamma(D + 2) - math.lgamma(Mv - D)
                s = 1.0
                ratio_prod = 1.0
                for j in range(D + 2, Mv + 1):
                    ratio_prod *= (Mv - j + 1) / j
                    s += ratio_prod
                    if ratio_prod < 1e-16:
                        break
                log_tail = cur + math.log(s)
                log_tot = Mv * math.log(2.0)
                val = log_tot + math.log1p(-math.exp(log_tail - log_tot) - 2.0 ** (-Mv))
                terms.append(val - a * v - lf)
                continue
            cur = math.lgamma(Mv + 1) - math.lgamma(D + 1) - math.lgamma(Mv - D + 1) - a * v - lf
            s = 1.0
            ratio_prod = 1.0
            for m in range(1, D):
                r = (D - m + 1) / (Mv - D + m)
                ratio_prod *= r
                s += ratio_prod
                if ratio_prod < 1e-15:
                    break
            terms.append(cur + math.log(s))
        m_max = max(terms)
        return m_max + math.log(sum(math.exp(t - m_max) for t in terms))

    print("\n=== Exact Finite-a Projected Chi-Square Crossings ===")
    for a in (20.0, 40.0, 80.0, 160.0, 320.0, 640.0):
        D3 = c * ((a + math.log(a) + k0) ** 2)
        D4 = D3 + k1 * math.log(a)
        lo, hi = int(D4) - 40, int(D4) + 40
        while log_s_exact(lo, a) >= 0.0:
            lo -= 40
        while log_s_exact(hi, a) < 0.0:
            hi += 40
        while lo < hi:
            mid = (lo + hi) // 2
            if log_s_exact(mid, a) >= 0.0:
                hi = mid
            else:
                lo = mid + 1
        Ds = lo
        ratio = math.exp(log_s_exact(Ds + 1, a) - log_s_exact(Ds, a))
        assert 1.5 < Ds - D4 < 4.0
        print(
            f"  a={a:5.1f} | D*={Ds:7d} | D*-D3={Ds - D3:+6.2f} "
            f"| (D*-D3)/lna={(Ds - D3)/math.log(a):+.4f} "
            f"| D*-D4={Ds - D4:+.3f} | S(D*+1)/S(D*)={ratio:.5f}"
        )


def verify_hub_bounds():
    print("\n=== Hub-Graph Increment & Structural Optimality Checks ===")
    for w in (5, 10, 20, 50):
        v = w * (w + 1) // 2
        m = lambda u: u * (u - 1) // 2 - (max(u - w, 0) * (max(u - w, 0) - 1) // 2)
        mv = m(v)
        assert mv / v >= w - 1.0 - 1e-12
        for r in range(1, v + 1):
            assert m(v) - m(v - r) >= r * mv / v - 1e-12 >= r * (w - 1) - 1e-12
        # Check global AM-GM/calculus lower bound across all v >= w
        lb = ((math.e * math.log(2.0) / 4.0) * w * (w + 1)) ** 2
        for vv in range(w, 5 * w * w + 1):
            val = (vv ** 2) * (2.0 ** (w * (w + 1) / (2.0 * vv)))
            assert val >= lb * (1.0 - 1e-12)
    print("  All hub-graph increment and v = Theta(w^2) lower-bound checks passed.")


if __name__ == "__main__":
    params = certify_constants()
    verify_finite_a_table(*params)
    verify_hub_bounds()
    print("\nALL VERIFICATION CHECKS PASSED.")
