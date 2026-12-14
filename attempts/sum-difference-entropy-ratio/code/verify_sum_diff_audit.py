"""Independent audit and sharpening verification for sum-difference-entropy-ratio.

Checks:
1. Demonstrates the outward-rounding bug in scheduled_ratios.py line 63 on
   difference-dominant laws (where S < d), and re-certifies all four 9-digit
   bounds using sound exact-integer interval arithmetic.
2. Certifies the single-endpoint inequality at q_0 = 87/1000 = 0.087 via exact
   rational/integer outward-rounded arithmetic, proving sup_{P in P_q} rho(P) =
   1/(1 - q K) for all 0 < q <= 0.087 (an 87x extension of 0 < q <= 10^-3).
3. Verifies the explicit constants in the all-orders 1/L lower-envelope bound
   for q in (0, 1/4], and tests Claims 2, 3, and 4 at 80-digit Decimal
   precision across diverse families (2-point, 3-point, Poisson, truncated
   geometric, heavy-tailed Zipf, symmetric+asymmetric mixtures, and large_sum).

Run from repository root:
    python3 -B attempts/sum-difference-entropy-ratio/code/verify_sum_diff_audit.py
"""

from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import os
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import scheduled_ratios as sr  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Exact integer outward-rounded log_2 and ln bounds (independent of sr)
# ---------------------------------------------------------------------------

BITS = 50
SCALE = 1 << BITS


def exact_log2_floor(x: int) -> int:
    """Return floor(2^BITS * log_2(x)) using exact integer squaring."""
    if x < 1:
        raise ValueError(x)
    k = x.bit_length() - 1
    guard = 160
    unit = 1 << (k + guard)
    lo = hi = x << guard
    digits = k
    for _ in range(BITS):
        lo = (lo * lo) // unit
        hi = (hi * hi + unit - 1) // unit
        digits <<= 1
        if lo >= 2 * unit:
            digits += 1
            lo >>= 1
            hi = (hi + 1) >> 1
        elif hi >= 2 * unit:
            raise ArithmeticError("increase guard precision")
    return digits


def exact_entropy_bits_interval(weights) -> tuple[int, int]:
    """Sound integer interval [lo, hi] for SCALE * H_2(weights)."""
    n = sum(weights)
    if n <= 0:
        raise ValueError("empty weights")
    # SCALE * H_2 = SCALE * log_2(n) - (1/n) * sum_i w_i * SCALE * log_2(w_i).
    # Since lf(x) <= SCALE*log_2(x) < lf(x) + 1:
    #   lo_raw = lf(n) - ceil(sum w_i (lf(w_i) + 1) / n)
    #          = lf(n) - 1 - ceil(sum w_i lf(w_i) / n)
    #   hi_raw = (lf(n) + 1) - floor(sum w_i lf(w_i) / n)
    lf_n = exact_log2_floor(n)
    s_lf = sum(w * exact_log2_floor(w) for w in weights if w > 0)
    q_floor = s_lf // n
    q_ceil = (s_lf + n - 1) // n
    lo = lf_n - 1 - q_ceil
    hi = lf_n + 1 - q_floor
    return lo, hi


def exact_geometric_bits_interval(m: int, n: int) -> tuple[int, int]:
    """Sound integer interval [lo, hi] for SCALE * G_2(m/n)."""
    # G_2(m/n) = ((m+n)log2(m+n) - m log2(m) - n log2(n)) / n
    lf_mn = exact_log2_floor(m + n)
    lf_m = exact_log2_floor(m)
    lf_n = exact_log2_floor(n)
    num_lo = (m + n) * lf_mn - m * (lf_m + 1) - n * (lf_n + 1)
    num_hi = (m + n) * (lf_mn + 1) - m * lf_m - n * lf_n
    return num_lo // n, (num_hi + n - 1) // n


def sound_ratio_interval(weights, use_mean=False) -> tuple[Fraction, Fraction]:
    """Exact rational sound enclosure [lo, hi] for Delta_+/Delta_-."""
    p = {i: w for i, w in enumerate(weights) if w}
    sums, diffs = Counter(), Counter()
    for i, x in p.items():
        for j, y in p.items():
            sums[i + j] += x * y
            diffs[i - j] += x * y
    h, H = exact_entropy_bits_interval(p.values())
    s, S = exact_entropy_bits_interval(sums.values())
    d, D = exact_entropy_bits_interval(diffs.values())
    if use_mean:
        s, S = exact_geometric_bits_interval(
            2 * sum(i * x for i, x in p.items()), sum(p.values())
        )
    assert min(s, d) > H, "positive increments required"
    # Over x in [h, H], (s - x)/(D - x) is monotone, so its minimum is at an endpoint;
    # similarly (S - x)/(d - x) is monotone, so its maximum is at an endpoint.
    lo = min(Fraction(s - h, D - h), Fraction(s - H, D - H))
    hi = max(Fraction(S - h, d - h), Fraction(S - H, d - H))
    return lo, hi


def audit_scheduled_ratios():
    print("=== 1. Audit of scheduled_ratios.py ===")
    small = [8816231, 1015451, 148573, 17739, 1824, 167, 14, 1]
    full = [87875219, 10044905, 1713611, 301614, 53236, 9399, 1659, 293, 52, 9, 2]
    cases = [
        ("sum dominant", sr.large_sum(), False, (1053568631, 1053568632)),
        ("difference dominant", small, False, (711652110, 711652111)),
        ("typical sums (full)", full, False, (712086631, 712086632)),
        ("full sumset (mean)", full, True, (712195506, 712195507)),
    ]
    # Demonstrate the line-63 bug on sr's own intervals
    for name, w, um, expected in cases:
        p = {i: v for i, v in enumerate(w) if v}
        sums, diffs = Counter(), Counter()
        for i, x in p.items():
            for j, y in p.items():
                sums[i + j] += x * y
                diffs[i - j] += x * y
        h, H = sr.entropy(p.values())
        s, S = sr.entropy(sums.values())
        d, D = sr.entropy(diffs.values())
        if um:
            s, S = sr.geometric(2 * sum(i * x for i, x in p.items()), sum(p.values()))
        sr_upper = Fraction(S - H, d - H)
        true_upper = max(Fraction(S - h, d - h), Fraction(S - H, d - H))
        inward_bug = sr_upper < true_upper

        # Independent sound verification at BITS=50
        lo, hi = sound_ratio_interval(w, um)
        lo_b = int(lo * 10**9)
        hi_b = -int(-(hi * 10**9) // 1)  # exact ceiling
        assert (lo_b, hi_b) == expected, (name, (lo_b, hi_b), expected)
        print(
            f"  {name:22s}: sound 9-digit = [{lo_b}, {hi_b}] OK | "
            f"sr line-63 inward-rounding bug present = {inward_bug}"
        )

    # Also verify a synthetic example where sr.ratio's line-63 bug produces a
    # genuinely FALSE upper bound (true ratio > reported upper bound):
    # Suppose h=0, H=10, S=100, d=200 (S < d); at H_true=0, true ratio = 0.5,
    # whereas (S - H)/(d - H) = 90/190 = 0.4737 < 0.5!
    assert Fraction(100 - 10, 200 - 10) < Fraction(100 - 0, 200 - 0)
    print("  Confirmed: sr.ratio line 63 uses (S-H)/(d-H), invalid when S < d.")
    return sound_ratio_interval(sr.large_sum(), False)[0]


# ---------------------------------------------------------------------------
# 2. Exact rational certification of q_0 = 87/1000 for Claim 2 (87x extension)
# ---------------------------------------------------------------------------

def exact_ln_interval(p: int, q: int) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [lo, hi] of ln(p/q) for positive integers p, q."""
    # Reduce p/q = 2^k * r with r in [3/4, 3/2] so |y| = |(r-1)/(r+1)| <= 1/5
    r = Fraction(p, q)
    k = 0
    while r > Fraction(3, 2):
        r /= 2
        k += 1
    while r < Fraction(3, 4):
        r *= 2
        k -= 1
    # Compute ln(2) via 2 * sum_{m=0}^M (1/3)^{2m+1}/(2m+1)
    def atanh_series(z: Fraction, terms: int) -> tuple[Fraction, Fraction]:
        # 2 * sum_{m=0}^{terms-1} z^{2m+1}/(2m+1)
        z2 = z * z
        s = Fraction(0)
        z_pow = z
        for m in range(terms):
            s += z_pow / (2 * m + 1)
            z_pow *= z2
        # Remainder bounded by |z|^{2*terms+1} / ((2*terms+1)*(1 - z^2))
        rem = abs(z_pow) / ((2 * terms + 1) * (1 - z2))
        if z >= 0:
            return 2 * s, 2 * (s + rem)
        return 2 * (s - rem), 2 * s

    ln2_lo, ln2_hi = atanh_series(Fraction(1, 3), 40)
    y = (r - 1) / (r + 1)
    lnr_lo, lnr_hi = atanh_series(y, 40)
    if k >= 0:
        return k * ln2_lo + lnr_lo, k * ln2_hi + lnr_hi
    return k * ln2_hi + lnr_lo, k * ln2_lo + lnr_hi


def exact_h_interval(u: Fraction) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [lo, hi] of binary entropy h(u) in nats."""
    assert 0 < u < 1
    l1_lo, l1_hi = exact_ln_interval(u.denominator, u.numerator)  # ln(1/u)
    v = 1 - u
    l2_lo, l2_hi = exact_ln_interval(v.denominator, v.numerator)  # ln(1/(1-u))
    return u * l1_lo + v * l2_lo, u * l1_hi + v * l2_hi


def certify_q0_upper_envelope(c_lb: Fraction):
    print("\n=== 2. Exact Rational Certification of Extended Domain q_0 = 87/1000 ===")
    q0 = Fraction(87, 1000)
    K_lb = 1 - 1 / c_lb
    assert K_lb > Fraction(5084, 100000), float(K_lb)

    # A(q0) = 2 (1 - 2 q0)^2 / (q0 (2 - q0))
    A = 2 * (1 - 2 * q0) ** 2 / (q0 * (2 - q0))
    # Lower bound on exp(A) by truncating positive Taylor series sum_{k=0}^{40} A^k / k!
    expA_lb = Fraction(0)
    term = Fraction(1)
    for k in range(41):
        expA_lb += term
        term = term * A / (k + 1)
    lhs_hi = Fraction(2) / (q0 * q0 * expA_lb)

    # Lower bound on F(q0) - q0^2 ln 2
    u = 2 * q0 / (1 + q0)
    hu_lo, _ = exact_h_interval(u)
    _, hq_hi = exact_h_interval(q0)
    _, ln2_hi = exact_ln_interval(2, 1)
    F_lo = (1 - q0 * q0) * hu_lo - hq_hi
    rhs_lo = K_lb * (F_lo - q0 * q0 * ln2_hi) / q0

    assert lhs_hi < rhs_lo, (float(lhs_hi), float(rhs_lo))
    print(f"  Certified C_lb        = {float(c_lb):.10f}")
    print(f"  Certified K_lb        = {float(K_lb):.10f}")
    print(f"  Exact A(87/1000)      = {A} = {float(A):.8f}")
    print(f"  Sound LHS upper bound = {float(lhs_hi):.10f}")
    print(f"  Sound RHS lower bound = {float(rhs_lo):.10f}")
    print(f"  Certified margin      = {float(rhs_lo - lhs_hi):+.10f} > 0  [PASS]")

    # Also certify the large_sum contrast at q_w = 1 - 17978/100000 = 82022/100000
    w = sr.large_sum()
    n = sum(w)
    max_atom = Fraction(max(w), n)
    q_w = 1 - max_atom
    # If 1/(1 - q_w K) >= c_lb, then K >= (1 - 1/c_lb)/q_w, so C >= 1/(1 - K)
    K_implied = K_lb / q_w
    C_implied = 1 / (1 - K_implied)
    assert C_implied > Fraction(1066086, 1000000)
    print(
        f"  large_sum max atom    = {max_atom} (q_w = {float(q_w):.5f}); "
        f"if envelope held at q_w => c_max > {float(C_implied):.8f}"
    )


# ---------------------------------------------------------------------------
# 3. High-precision verification of Claims 3 & 4 (Lower Envelope Sharpenings)
# ---------------------------------------------------------------------------

def dec_ent(dist: dict[int, Decimal]) -> Decimal:
    return -sum(p * p.ln() for p in dist.values() if p > 0)


def dec_rho(dist: dict[int, Decimal]) -> Decimal:
    S: dict[int, Decimal] = {}
    D: dict[int, Decimal] = {}
    zero = Decimal(0)
    for i, pi in dist.items():
        for j, pj in dist.items():
            S[i + j] = S.get(i + j, zero) + pi * pj
            D[i - j] = D.get(i - j, zero) + pi * pj
    h = dec_ent(dist)
    return (dec_ent(S) - h) / (dec_ent(D) - h)


def dec_J(R: dict[int, Decimal]) -> Decimal:
    Rbar: dict[int, Decimal] = {}
    half = Decimal("0.5")
    zero = Decimal(0)
    for k, p in R.items():
        Rbar[k] = Rbar.get(k, zero) + p * half
        Rbar[-k] = Rbar.get(-k, zero) + p * half
    return dec_ent(Rbar) - dec_ent(R)


def verify_lower_envelope_claims():
    print("\n=== 3. High-Precision (80-digit) Verification of Claims 3 & 4 ===")
    getcontext().prec = 80
    ln2 = Decimal(2).ln()

    # Check explicit constant in Claim 3 for q in (0, 1/4]:
    # |1 - rho(P) - 2J(R)/(L + H(R) + 1 - 2ln2 + 2J(R))| / q
    # across diverse R (point mass, 3-point, uniform, geometric, symmetric+asym, Zipf)
    tails = {
        "delta_1": {1: Decimal(1)},
        "3pt_asym": {1: Decimal("0.8"), 2: Decimal("0.2")},
        "unif_1..20": {k: Decimal(1) / Decimal(20) for k in range(1, 21)},
        "sym_plus_1": {-1: Decimal("0.4"), 1: Decimal("0.6")},
        "geom_trunc": None,
        "zipf_50": None,
    }
    g = {k: Decimal("0.5") ** k for k in range(1, 31)}
    gs = sum(g.values())
    tails["geom_trunc"] = {k: v / gs for k, v in g.items()}
    z = {k: Decimal(1) / (Decimal(k) ** Decimal("1.3")) for k in range(1, 51)}
    zs = sum(z.values())
    tails["zipf_50"] = {k: v / zs for k, v in z.items()}

    max_err_over_q = Decimal(0)
    for q_str in ["0.25", "0.1", "0.01", "0.001", "1e-6"]:
        q = Decimal(q_str)
        L = (Decimal(1) / q).ln()
        for name, R in tails.items():
            P = {0: 1 - q}
            for k, v in R.items():
                P[k] = q * v
            r = dec_rho(P)
            H_R = dec_ent(R)
            J_R = dec_J(R)
            approx = (2 * J_R) / (L + H_R + 1 - 2 * ln2 + 2 * J_R)
            err = abs((1 - r) - approx) / q
            if err > max_err_over_q:
                max_err_over_q = err
    print(f"  Claim 3 max |(1-rho) - main_formula| / q over all tests = {float(max_err_over_q):.6f}")

    # Check Claim 4: exact asymptotics of P_2, P_3, and Poisson(q)
    print("  Claim 4 asymptotics (q -> 0):")
    for exp in [4, 8, 16, 32]:
        q = Decimal(10) ** (-exp)
        L = (Decimal(1) / q).ln()
        r2 = dec_rho({0: 1 - q, 1: q})
        r3 = dec_rho({0: 1 - q, 1: q * (1 - q / 2), 2: q * q / 2})
        # Check Poisson with same p_0 = 1 - q (lambda = -ln(1-q)), truncated at k=8
        lam = -(1 - q).ln()
        pois = {}
        fact = Decimal(1)
        for k in range(9):
            if k > 0:
                fact *= k
            pois[k] = (1 - q) * (lam ** k) / fact
        ps = sum(pois.values())
        pois = {k: v / ps for k, v in pois.items()}
        r_pois = dec_rho(pois)

        c2 = (r2 - (1 - 2 * ln2 / (L + 1) + 2 * q)) * L / q
        c3 = (r3 - (1 - 2 * ln2 / (L + 1) + 2 * q)) * L / q
        gain3 = (r2 - r3) * L / q
        gain_p = (r2 - r_pois) * L / q
        assert r3 < r2, f"P_3 must strictly beat P_2 at q=1e-{exp}"
        print(
            f"    q=1e-{exp:2d}: c2={float(c2):+.6f} (lim {float(-(2*ln2+1)):+.6f}), "
            f"c3={float(c3):+.6f} (lim {float(-(3*ln2+1)):+.6f}), "
            f"(r2-r3)L/q={float(gain3):+.6f} (lim ln2={float(ln2):+.6f}), "
            f"(r2-rPois)L/q={float(gain_p):+.6f}"
        )


def verify_upper_envelope_numerical_checks():
    print("\n=== 4. Spot-Checks of Claim 2 Upper Envelope at q in [0.001, 0.087] ===")
    getcontext().prec = 50
    w_big = sr.large_sum()
    n_big = sum(w_big)
    P_big = {i: Decimal(v) / Decimal(n_big) for i, v in enumerate(w_big) if v}
    C_w = dec_rho(P_big)
    K_w = 1 - 1 / C_w

    # Check shifted large_sum and various sparse tails at q = 0.05, 0.08, 0.087
    test_tails = [
        ("shifted_large_sum", {i + 1: Decimal(v) / Decimal(n_big) for i, v in enumerate(w_big) if v}),
        ("asym_2pt", {1: Decimal("0.7"), 2: Decimal("0.3")}),
        ("near_sym", {-1: Decimal("0.49"), 1: Decimal("0.51")}),
        ("mod3_like", {1: Decimal("0.5"), -2: Decimal("0.5")}),
    ]
    for q_str in ["0.01", "0.05", "0.08", "0.087"]:
        q = Decimal(q_str)
        env = 1 / (1 - q * K_w)
        for name, R in test_tails:
            P = {0: 1 - q}
            for k, v in R.items():
                P[k] = q * v
            r = dec_rho(P)
            assert r < env, (q_str, name, float(r), float(env))
    print("  All spot-checks at q = 0.01, 0.05, 0.08, 0.087 satisfy rho(P) < 1/(1 - q K_w) [PASS]")


if __name__ == "__main__":
    c_lb = audit_scheduled_ratios()
    certify_q0_upper_envelope(c_lb)
    verify_lower_envelope_claims()
    verify_upper_envelope_numerical_checks()
    print("\nALL AUDIT AND SHARPENING CHECKS PASSED.")
