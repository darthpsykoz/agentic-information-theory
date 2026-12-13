#!/usr/bin/env python3
"""
Exact rational (pure fractions.Fraction, zero floating-point trust) verifier for
general-dimension lattice quantizer lower bounds G_d^lat across d in
{3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24}.

Certifies:
  1. Certified bounds on pi via Machin's formula (4*(4*atan(1/5) - atan(1/239))).
  2. Self-contained q = 0 facet-count circular-cone baseline G_0(d) (Liu 2026)
     for every benchmark dimension d.
  3. Two-pass bootstrapped slice-concavity + exact doubled-cell spherical-cap
     lower bounds strictly beating G_0(d) in every dimension d in
     {3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24}.
"""

from fractions import Fraction as F
from math import isqrt, comb, factorial
import time


def root_lo(x: F) -> F:
    assert x >= 0
    return F(isqrt(int(x * 10**32)), 10**16)


def root_hi(x: F) -> F:
    r = root_lo(x)
    return r if r * r == x else r + F(1, 10**16)


def certify_pi():
    """Certify rational bounds pl < pi < pu via alternating Gregory series in Machin's formula."""
    def atan_inv_bounds(m: int, K: int):
        # sum_{j=0}^{2K-1} (-1)^j / ((2j+1) m^{2j+1}) < atan(1/m) < sum_{j=0}^{2K} ...
        s = F(0)
        for j in range(2 * K):
            term = F(1, (2 * j + 1) * (m ** (2 * j + 1)))
            s += term if j % 2 == 0 else -term
        lo = s
        hi = s + F(1, (4 * K + 1) * (m ** (4 * K + 1)))
        return lo, hi

    a5_lo, a5_hi = atan_inv_bounds(5, 16)
    a239_lo, a239_hi = atan_inv_bounds(239, 6)
    pl = 4 * (4 * a5_lo - a239_hi)
    pu = 4 * (4 * a5_hi - a239_lo)
    assert F("3.141592653589793") < pl < pu < F("3.141592653589794")
    return F("3.141592653589793"), F("3.141592653589794")


PL, PU = certify_pi()


def odd_double_fact(n: int) -> int:
    res = 1
    for k in range(1, n + 1, 2):
        res *= k
    return res


def kappa_bounds(n: int):
    """Exact rational (lo, hi) bounds on unit-ball volume kappa_n = pi^{n/2}/Gamma(n/2+1)."""
    if n % 2 == 0:
        r = n // 2
        den = factorial(r)
        return (PL**r) / den, (PU**r) / den
    else:
        r = (n - 1) // 2
        num_c = 2 ** (r + 1)
        den = odd_double_fact(n)
        return F(num_c, den) * (PL**r), F(num_c, den) * (PU**r)


def upper_H(d: int, h: F, a: F, b: F, k_hi: F) -> F:
    """Exact rational upper bound on H_d(h) = (2 k_{d-1}/(d(d+1))) int_h^b (t^2-a)(b^2-t^2)^{(d-1)/2} dt."""
    assert a <= h * h and h <= b
    if h == b:
        return F(0)
    x = b - h
    w = 2 * b * x
    zm = x / (2 * b)
    poly = [b * b - a, -2 * b * x, x * x]
    if d % 2 == 1:
        m = (d - 1) // 2
        s = F(0)
        zpow = F(1)
        for j in range(m + 1):
            cj = F(comb(m, j)) * ((-1) ** j) * zpow
            s += cj * sum(v * F(1, m + 1 + j + i) for i, v in enumerate(poly))
            zpow *= zm
        assert s >= 0
        return F(2, d * (d + 1)) * k_hi * x * (w**m) * s
    else:
        m = d // 2
        J = m + 8
        # Binomial series for (1 - z)^{m - 1/2}
        cs = [F(1)]
        for j in range(J - 1):
            cs.append(cs[-1] * F(2 * j + 1 - 2 * m, 2 * (j + 1)))
        tail = -sum(cs)
        if m % 2 == 0:
            # All terms j >= m are strictly positive: tail * z^J is an exact upper bound
            assert tail > 0
            cs.append(tail)
        else:
            # All terms j >= m are strictly negative: dropping j >= J is an exact upper bound
            assert tail < 0
        s = F(0)
        zpow = F(1)
        for j, cj in enumerate(cs):
            s += cj * zpow * sum(v * F(2, 2 * m + 1 + 2 * j + 2 * i) for i, v in enumerate(poly))
            zpow *= zm
        assert s >= 0
        return F(2, d * (d + 1)) * k_hi * x * (w ** (m - 1)) * root_hi(w) * s


def lower_Delta(d: int, h: F, R: F, q: F, k_lo: F) -> F:
    """Exact rational lower bound on Delta_{T,d}(h) = (2^{d+4}/(d+1)) k_{d-1} q int_h^R (R^2-t^2)^{(d+1)/2} dt."""
    if h >= R or q == 0:
        return F(0)
    x = R - h
    w = 2 * R * x
    zm = x / (2 * R)
    if d % 2 == 1:
        m = (d - 1) // 2
        deg = m + 1
        s = F(0)
        zpow = F(1)
        for j in range(deg + 1):
            cj = F(comb(deg, j)) * ((-1) ** j) * zpow
            s += cj * F(1, deg + 1 + j)
            zpow *= zm
        assert s >= 0
        return F(2 ** (d + 4), d + 1) * k_lo * q * x * (w**deg) * s
    else:
        m = d // 2
        J = m + 9
        # Binomial series for (1 - z)^{m + 1/2}
        ds = [F(1)]
        for j in range(J - 1):
            ds.append(ds[-1] * F(2 * j - 1 - 2 * m, 2 * (j + 1)))
        tail = -sum(ds)
        if m % 2 == 0:
            # All terms j >= m+1 are strictly negative: tail * z^J is an exact lower bound
            assert tail < 0
            ds.append(tail)
        else:
            # All terms j >= m+1 are strictly positive: dropping j >= J is an exact lower bound
            assert tail > 0
        s = F(0)
        zpow = F(1)
        for j, dj in enumerate(ds):
            s += dj * zpow * F(2, 2 * m + 3 + 2 * j)
            zpow *= zm
        assert s >= 0
        return F(2 ** (d + 4), d + 1) * k_lo * q * x * (w**m) * root_lo(w) * s


def m1_m2(d: int, r: F):
    """Exact rational moments (m_{1,d}(r), m_{2,d}(r)) for truncated (d-1)-power cone density."""
    if r == 1:
        return F(1, 2), F(1, 3)
    b = 1 - r
    rd = r**d
    I0 = (1 - rd) / (d * b)
    I1 = ((1 - rd) / d - (1 - rd * r) / (d + 1)) / (b * b)
    I2 = ((1 - rd) / d - 2 * (1 - rd * r) / (d + 1) + (1 - rd * r * r) / (d + 2)) / (b**3)
    return I1 / I0, I2 / I0


def certify_q0(d: int, L0: F, b0: F) -> F:
    """Certify Liu's q = 0 facet-count circular-cone baseline for dimension d."""
    k_lo, k_hi = kappa_bounds(d - 1)
    _, kd_hi = kappa_bounds(d)
    A_hi = d * kd_hi
    N = 2 * (2**d - 1)
    a0 = F(d * (d + 1), 2) * L0 - F(d - 1, 2) * b0 * b0
    M0 = ((d + 2) * L0 - b0 * b0) * (b0**d) / F(d * (d + 2))
    assert d * L0 < b0 * b0 < (d + 2) * L0 and a0 > 0
    ha_lo, ha_hi = root_lo(a0), root_hi(a0)
    # Upper bound on H_d(sqrt(a0)) - H_d(ha_hi) using max derivative on [sqrt(a0), ha_hi]
    diff_rad = b0 * b0 - a0
    if d % 2 == 1:
        pow_rad = diff_rad ** ((d - 1) // 2)
    else:
        pow_rad = (diff_rad ** (d // 2 - 1)) * root_hi(diff_rad)
    H_extra = F(2, d * (d + 1)) * k_hi * (ha_hi * ha_hi - a0) * pow_rad * (ha_hi - ha_lo)
    e0 = upper_H(d, ha_hi, a0, b0, k_hi) + H_extra
    return L0 - M0 * A_hi - N * e0


def certify_slice_cap(d: int, g_lo: F, D_hi: F, L: F, b: F, R: F, q: F, e: F, y: F):
    """Exact rational verification of one bootstrap pass in dimension d."""
    k_lo, k_hi = kappa_bounds(d - 1)
    _, kd_hi = kappa_bounds(d)
    A_hi = d * kd_hi
    N = 2 * (2**d - 1)
    T = 4 * R * R
    a = F(d * (d + 1), 2) * L - F(d - 1, 2) * b * b
    M_eff = ((d + 2) * L - b * b) * (b**d) / F(d * (d + 2))
    if d % 2 == 0:
        T_pow = T ** (d // 2 + 1)
    else:
        # T = 4 R^2 => T^{(d+2)/2} = (2 R)^{d+2} (exact rational!)
        T_pow = (2 * R) ** (d + 2)
    M_tot = M_eff + 4 * q * T_pow / F(d * (d + 2))
    assert d * L < b * b < (d + 2) * L and R * R <= d * L and a > 0 and T > D_hi and q > 0

    ha_lo, ha_hi = root_lo(a), root_hi(a)

    # Memoize find_K for speed
    def find_K(h_top: F) -> F:
        # Check unconditional regime: h_top^2 * m2(0) > g_lo
        m2_0 = F(2, (d + 1) * (d + 2))
        if h_top * h_top * m2_0 > g_lo:
            # Unconditional symmetric-body bound: E[Z]^2 >= ((d+2)/(2(d+1))) * g_lo
            return root_lo(F(d + 2, 2 * (d + 1)) * g_lo)
        # Check uniform regime: h_top^2 / 3 <= g_lo
        if h_top * h_top <= 3 * g_lo:
            return h_top / 2
        lo_i, hi_i = 0, 10**6
        while lo_i + 1 < hi_i:
            mid = (lo_i + hi_i) // 2
            if h_top * h_top * m1_m2(d, F(mid, 10**6))[1] <= g_lo:
                lo_i = mid
            else:
                hi_i = mid
        m1, m2 = m1_m2(d, F(lo_i, 10**6))
        assert h_top * h_top * m2 <= g_lo
        return h_top * m1

    # Check (0, ha_hi]: H <= H(sqrt(a)), Delta >= Delta(ha_hi), K(h) >= K(ha_hi)
    K0 = find_K(ha_hi)
    assert K0 < ha_hi
    P0 = max(F(0), T - D_hi - 4 * ha_hi * ha_hi + 4 * K0 * ha_hi)
    diff_rad = b * b - a
    if d % 2 == 1:
        pow_rad = diff_rad ** ((d - 1) // 2)
    else:
        pow_rad = (diff_rad ** (d // 2 - 1)) * root_hi(diff_rad)
    H_a_extra = F(2, d * (d + 1)) * k_hi * (ha_hi * ha_hi - a) * pow_rad * (ha_hi - ha_lo)
    assert upper_H(d, ha_hi, a, b, k_hi) + H_a_extra - lower_Delta(d, ha_hi, R, q, k_lo) - q * P0 < e

    # Check [y, b]: H(h) <= H(y) < e
    assert ha_hi < y < b
    assert upper_H(d, y, a, b, k_hi) < e

    # Adaptive bisection on [ha_hi, y]
    def check_iv(hl: F, hr: F, depth: int = 0) -> int:
        Ki = find_K(hr)
        Pi = max(F(0), T - D_hi - 4 * hr * hr + 4 * Ki * hl)
        if upper_H(d, hl, a, b, k_hi) - lower_Delta(d, hr, R, q, k_lo) - q * Pi < e:
            return 1
        assert depth < 16, f"Bisection depth exceeded at d={d}, [{float(hl):.6f}, {float(hr):.6f}]"
        hm = (hl + hr) / 2
        return check_iv(hl, hm, depth + 1) + check_iv(hm, hr, depth + 1)

    boxes = check_iv(ha_hi, y)
    bound = L - M_tot * A_hi - N * e + 2 * q * (T - D_hi)
    return bound, boxes


# Certified parameters for all 11 benchmark dimensions d in {3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24}
# Format: d: (L0, b0, g0_target, L, b, R, q, g_target)
BENCHMARKS = {
    3:  ("0.1295488", "0.6693927", "0.077729", "0.1263887", "0.6702687", "0.6157600", "0.000317329", "0.077742"),
    4:  ("0.1136940", "0.7146277", "0.075796", "0.1114954", "0.7170622", "0.6678100", "0.000124985", "0.075871"),
    5:  ("0.1039427", "0.7568717", "0.074244", "0.1025929", "0.7598101", "0.7092700", "0.000045142", "0.074351"),
    6:  ("0.0972997", "0.7966723", "0.072974", "0.0964111", "0.7998880", "0.7455596", "0.000017853", "0.073098"),
    7:  ("0.0924636", "0.8344273", "0.071916", "0.0918678", "0.8377906", "0.7820952", "0.000007152", "0.072046"),
    8:  ("0.0887747", "0.8704337", "0.071019", "0.0883940", "0.8740270", "0.8149500", "0.000003036", "0.071151"),
    9:  ("0.0858618", "0.9049203", "0.070250", "0.0855657", "0.9082629", "0.8506128", "0.000001243", "0.070378"),
    10: ("0.0834991", "0.9380679", "0.069582", "0.0833984", "0.9419623", "0.8818418", "0.000000545", "0.069704"),
    12: ("0.0798911", "1.0009055", "0.068478", "0.0797751", "1.0040622", "0.9394012", "0.000000111", "0.068586"),
    16: ("0.0752432", "1.1155314", "0.066882", "0.0752069", "1.1181846", "1.0573146", "0.00000000426", "0.066966"),
    24: ("0.0703737", "1.3139745", "0.064960", "0.0703818", "1.3159727", "1.2553798", "0.00000000000901", "0.065012"),
}


def find_e_and_y(d: int, g_lo: F, D_hi: F, L: F, b: F, R: F, q: F):
    """Automatically choose tight rational (e, y) to pass into exact verifier."""
    k_lo, k_hi = kappa_bounds(d - 1)
    T = 4 * R * R
    a = F(d * (d + 1), 2) * L - F(d - 1, 2) * b * b
    ha = root_hi(a)
    # Sample 200 points plus the kink where P(h) = 0 to estimate max of H - Delta - q*P
    def eval_point(h: F):
        m2_0 = F(2, (d + 1) * (d + 2))
        if h * h * m2_0 > g_lo:
            K = root_lo(F(d + 2, 2 * (d + 1)) * g_lo)
        elif h * h <= 3 * g_lo:
            K = h / 2
        else:
            lo_i, hi_i = 0, 2000
            while lo_i + 1 < hi_i:
                mid = (lo_i + hi_i) // 2
                if h * h * m1_m2(d, F(mid, 2000))[1] <= g_lo:
                    lo_i = mid
                else:
                    hi_i = mid
            K = h * m1_m2(d, F(lo_i, 2000))[0]
        P_raw = T - D_hi - 4 * h * h + 4 * K * h
        v = upper_H(d, h, a, b, k_hi) - lower_Delta(d, h, R, q, k_lo) - q * max(F(0), P_raw)
        return v, P_raw

    emax = F(0)
    for i in range(201):
        h = ha + (b - ha) * F(i, 200)
        v, _ = eval_point(h)
        if v > emax:
            emax = v
    # Locate P(h) = 0 kink via bisection
    lo_k, hi_k = ha, b
    if eval_point(lo_k)[1] > 0 > eval_point(hi_k)[1]:
        for _ in range(30):
            mid = (lo_k + hi_k) / 2
            if eval_point(mid)[1] > 0:
                lo_k = mid
            else:
                hi_k = mid
        for h_cand in (lo_k, hi_k):
            v, _ = eval_point(h_cand)
            if v > emax:
                emax = v
    # Add tiny headroom to keep bisection fast while preserving 6-digit sharpness
    headroom = F(10005, 10000) if d <= 5 else F(1002, 1000)
    e = emax * headroom + F(1, 10**11 * (2**d))
    # Find y in (ha, b) with upper_H(y) < e
    lo, hi = ha, b
    for _ in range(25):
        mid = (lo + hi) / 2
        if upper_H(d, mid, a, b, k_hi) < e:
            hi = mid
        else:
            lo = mid
    y = hi
    return e, y


def main():
    t0 = time.time()
    print(f"{'d':>3} | {'Liu q=0 cert':>13} | {'Slice+Cap cert':>14} | {'Target':>9} | {'Gain/Liu':>10} | {'Boxes':>5}")
    print("-" * 70)
    for d, (L0s, b0s, g0t, Ls, bs, Rs, qs, gt) in BENCHMARKS.items():
        L0, b0, g0_tgt = F(L0s), F(b0s), F(g0t)
        L, b, R, q, g_tgt = F(Ls), F(bs), F(Rs), F(qs), F(gt)
        g0 = certify_q0(d, L0, b0)
        assert g0 > g0_tgt, f"d={d}: q=0 baseline failed ({float(g0):.8f} <= {float(g0_tgt):.8f})"
        # Pass 1: bootstrap from g0_tgt using D_hi = d * (g_tgt + 5e-6)
        D_hi1 = d * (g_tgt + F(5, 10**6))
        e1, y1 = find_e_and_y(d, g0_tgt, D_hi1, L, b, R, q)
        val1, boxes1 = certify_slice_cap(d, g0_tgt, D_hi1, L, b, R, q, e1, y1)
        # Pass 2: bootstrap from val1_floor using D_hi = d * g_tgt + 1e-7
        g_mid = F(int(val1 * 10**7), 10**7)
        D_hi2 = d * (g_tgt + F(1, 10**7))
        if val1 > g_tgt:
            val_final, boxes_final = val1, boxes1
        else:
            assert g_mid > g0_tgt
            e2, y2 = find_e_and_y(d, g_mid, D_hi2, L, b, R, q)
            val_final, boxes_final = certify_slice_cap(d, g_mid, D_hi2, L, b, R, q, e2, y2)
        assert val_final > g_tgt and d * g_tgt < D_hi2, (
            f"d={d}: cert failed ({float(val_final):.8f} <= {float(g_tgt):.8f})"
        )
        print(
            f"{d:>3} | {float(g0):>13.8f} | {float(val_final):>14.8f} | >{gt:>8} | "
            f"+{float(val_final - g0):>9.7f} | {boxes_final:>5}"
        )
    print(f"\nALL 11 BENCHMARK DIMENSIONS CERTIFIED IN EXACT RATIONAL ARITHMETIC ({time.time() - t0:.2f} s).")


if __name__ == "__main__":
    main()
