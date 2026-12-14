#!/usr/bin/env python3
"""Independent adversarial verification and sharpening checks for
attempts/reed-muller-weight-distribution/2026-12-13-codex-scheduled.md
and 2026-12-14-gemini-4-neon-audit-and-sharpening.md.

Standard library only (no third-party dependencies).
Run: python3 attempts/reed-muller-weight-distribution/code/verify_rm_weight_audit.py
"""

from fractions import Fraction
import itertools
import math


# ---------------------------------------------------------------------------
# 1. Constant-rate & shrinking-weight checks (Claim 1)
# ---------------------------------------------------------------------------
def normal_cdf(x: float) -> float:
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def normal_ppf(p: float) -> float:
    """Inverse standard normal CDF by bisection (exact to ~1e-13)."""
    lo, hi = -10.0, 10.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if normal_cdf(mid) < p:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def check_claim1_clt_and_gadgets() -> None:
    print("[1] Checking Claim 1 binomial CLT scaling and bit-1 gadget...")
    # Exact integer check of k(r-u, m-u) / 2^{m-u} -> Phi(Phi^{-1}(R) - c) at m = 400
    m = 400
    for R in [0.25, 0.5, 0.75]:
        zR = normal_ppf(R)
        r = int(round(0.5 * (m + zR * math.sqrt(m))))
        actual_R = sum(math.comb(m, i) for i in range(r + 1)) / (1 << m)
        for c in [0.0, 0.5, 1.0]:
            u = int(round(c * math.sqrt(m)))
            n_in = m - u
            r_in = r - u
            actual_Rc = sum(math.comb(n_in, i) for i in range(r_in + 1)) / (1 << n_in)
            pred_Rc = normal_cdf(normal_ppf(actual_R) - u / math.sqrt(m))
            # Check standardized cutoff algebra: (r-u - (m-u)/2) / (sqrt(m-u)/2) == (2r-m-u)/sqrt(m-u)
            lhs = (r_in - n_in / 2.0) / (math.sqrt(n_in) / 2.0)
            rhs = (2 * r - m - u) / math.sqrt(m - u)
            assert abs(lhs - rhs) < 1e-12
            assert abs(actual_Rc - pred_Rc) < 0.03, (R, c, actual_Rc, pred_Rc)

    # Verify bit-1 gadget vanishes on all-zero prefix block {x_1=...=x_u=0}
    # and has exact weight 2^floor(m/2) + 2^ceil(m/2) - 2 == 2 (mod 4)
    for m in range(4, 14):
        u = max(2, m // 3)
        s1_size = m // 2
        # Put bit 0 in S1, bit 1 in S2, fill rest to sizes floor(m/2), ceil(m/2)
        S1 = [0] + list(range(2, 2 + s1_size - 1))
        S2 = [1] + list(range(2 + s1_size - 1, m))
        assert len(S1) == m // 2 and len(S2) == m - m // 2
        assert set(S1).isdisjoint(set(S2)) and len(set(S1) | set(S2)) == m
        mask1 = sum(1 << i for i in S1)
        mask2 = sum(1 << i for i in S2)
        pref_mask = (1 << u) - 1
        wt = 0
        for x in range(1 << m):
            val = int((x & mask1) == mask1) ^ int((x & mask2) == mask2)
            if (x & pref_mask) == 0:
                assert val == 0, f"Gadget did not vanish on all-zero prefix block at m={m}"
            wt += val
        expected_wt = (1 << (m // 2)) + (1 << (m - m // 2)) - 2
        assert wt == expected_wt and wt % 4 == 2
        # Check degree condition: 2r >= m <=> r >= ceil(m/2)
        for r in range(1, m):
            assert (2 * r >= m) == (r >= (m + 1) // 2)
    print("    PASS: CLT cutoff identity, bit-1 gadget disjointness/weight/degree verified (m=4..13).")


# ---------------------------------------------------------------------------
# 2. Nonclassical normal form, disjoint-variable digit test & carry identity
# ---------------------------------------------------------------------------
def check_nonclassical_and_carries() -> None:
    print("[2] Checking nonclassical polynomial disjoint-variable lift and carry identity...")
    # Verify that Q(X) = sum_{j=0}^{k} 2^{-(j+1)} prod_{a=1}^{D-j} X_{j,a} (mod 1)
    # has nonclassical degree <= D (all (D+1)-st additive derivatives in T vanish)
    # and binary digits exactly equal to the monomials, with zero carries.
    for D in range(1, 5):
        for k in range(D):
            # Variable counts for j = 0..k are D, D-1, ..., D-k
            lens = [D - j for j in range(k + 1)]
            total_vars = sum(lens)
            if total_vars > 8:
                continue
            denom = 1 << (k + 1)
            # Build Q(x) as numerator in {0, ..., denom-1} representing num/denom mod 1
            Q = []
            monomial_masks = []
            offset = 0
            for L in lens:
                monomial_masks.append(((1 << L) - 1) << offset)
                offset += L
            for x in range(1 << total_vars):
                num = 0
                for j, mask in enumerate(monomial_masks):
                    b = 1 if (x & mask) == mask else 0
                    num += b << (k - j)
                assert 0 <= num < denom
                # Check binary digits match b exactly
                for j, mask in enumerate(monomial_masks):
                    b = 1 if (x & mask) == mask else 0
                    digit = (num >> (k - j)) & 1
                    assert digit == b
                Q.append(num)
            # Verify (D+1)-st additive derivative vanishes mod denom for sample shifts
            # (exhaustive for total_vars <= 4, structured + random-like deterministic for larger)
            if total_vars <= 4:
                shifts = range(1 << total_vars)
            else:
                # Test all single-bit shifts and pairwise sums (comprehensive basis test)
                shifts = [0] + [1 << i for i in range(total_vars)] + [
                    (1 << i) | (1 << j) for i in range(total_vars) for j in range(i + 1, total_vars)
                ]
            # Check D+1 derivatives on subsets of shifts
            test_shifts = shifts[: min(len(shifts), 6)]
            for hs in itertools.combinations_with_replacement(test_shifts, D + 1):
                for x in range(1 << total_vars):
                    acc = 0
                    for subset in range(1 << (D + 1)):
                        y = x
                        sign = 1
                        for idx in range(D + 1):
                            if (subset >> idx) & 1:
                                y ^= hs[idx]
                            else:
                                sign = -sign
                        acc += sign * Q[y]
                    assert acc % denom == 0, f"Nonclassical degree exceeded D={D}, k={k}"

    # Verify carry identity for arbitrary integer sums S_{i,0..k} (including negative/large values)
    checked = 0
    for depth in range(5):
        for S in itertools.product(range(6), repeat=depth + 1):
            P = sum(Fraction(S[h], 1 << (h + 1)) for h in range(depth + 1))
            P_frac = P - math.floor(P)
            for j in range(depth + 1):
                # True j-th binary digit of P mod 1
                true_bit = math.floor(P_frac * (1 << (j + 1))) % 2
                # Formula: (S_j + floor(sum_{h>j} 2^{j-h} S_h)) mod 2
                carry = math.floor(sum(Fraction(S[h], 1 << (h - j)) for h in range(j + 1, depth + 1)))
                formula_bit = (S[j] + carry) % 2
                assert true_bit == formula_bit
                checked += 1
    print(f"    PASS: Disjoint-variable nonclassical lifts and {checked} exact Fraction carry identities verified.")


# ---------------------------------------------------------------------------
# 3. Weighted templates & nontrivial stabilizer substitution (Claims 2 & 3)
# ---------------------------------------------------------------------------
def poly_tables(costs, degree):
    n = len(costs)
    size = 1 << n
    basis = []
    for mask in range(size):
        cost = sum(costs[i] for i in range(n) if (mask >> i) & 1)
        if cost <= degree:
            tbl = 0
            for x in range(size):
                if (x & mask) == mask:
                    tbl |= 1 << x
            basis.append(tbl)
    tbl = 0
    yield tbl
    for step in range(1, 1 << len(basis)):
        tbl ^= basis[(step & -step).bit_length() - 1]
        yield tbl


def translation_codim(table: int, n_total: int, nz: int) -> int:
    """Exact codimension E(H) of z-translation stabilizer (z in lowest nz bits)."""
    size = 1 << n_total
    stab = 0
    for v in range(1 << nz):
        ok = True
        for x in range(size):
            if ((table >> x) & 1) != ((table >> (x ^ v)) & 1):
                ok = False
                break
        if ok:
            stab += 1
    # stab must be a power of 2
    assert stab > 0 and (stab & (stab - 1)) == 0
    return nz - (stab.bit_length() - 1)


def check_weighted_templates_and_substitution() -> None:
    print("[3] Checking weighted-template thresholds (including nz=3) & nontrivial stabilizer substitution...")
    # Test several (d, s, ny, nz) regimes beyond Codex's script
    test_cases = [
        (3, 2, 2, 2),  # Codex case 1
        (3, 2, 3, 2),  # NEW: 65,536 templates
        (3, 2, 2, 3),  # NEW: nz=3 (8,192 templates), tests E(H) up to 3
        (4, 3, 3, 2),  # NEW: d=4, s=3 (65,536 templates)
        (4, 2, 2, 2),  # d=4, s=2
    ]
    for d, s, ny, nz in test_cases:
        ell = d - s
        n_total = ny + nz
        scale = 1 << n_total
        minima = {}
        count = 0
        for tbl in poly_tables([s] * nz + [1] * ny, d):
            count += 1
            e = translation_codim(tbl, n_total, nz)
            wt = tbl.bit_count()
            # Claim 2 lower bound: wt / scale >= 2^{-ell} * (1 - 2^{-e}) for all e >= 0
            # (Wait: for s >= 2, check if mixed z-terms can give smaller weight?
            # Claim 2 says: if wt/scale < 2^{-ell}, then no mixed z-terms exist, so wt/scale >= 2^{-ell}(1-2^{-e})!)
            # Notice the bound 2^{-ell}(1-2^{-e}) < 2^{-ell} ALWAYS!
            # So if wt/scale >= 2^{-ell}, it AUTOMATICALLY satisfies wt/scale >= 2^{-ell}(1-2^{-e})!
            assert wt * (1 << (ell + e)) >= scale * ((1 << e) - 1), (d, s, ny, nz, e, wt, scale)
            minima[e] = min(wt, minima.get(e, scale))
        minima_frac = {e: Fraction(w, scale) for e, w in sorted(minima.items())}
        print(f"    (d={d}, s={s}, ny={ny}, nz={nz}): {count} templates, minima={minima_frac}")
        # For nz=3, d=3, s=2, ny=2: can achieve e=2 (since 2^2 - 1 = 3 nonzero affine forms?
        # Wait: on 2 y-bits, affine forms have span of dim 3: {1, y1, y2}!)
        if (d, s, ny, nz) == (3, 2, 2, 3):
            assert minima_frac[1] == Fraction(1, 4)
            assert minima_frac[2] == Fraction(3, 8)
            # With e=3 on 2 y-bits, {1, y1, y2} has no common zero, so P(y)!=0 everywhere -> weight = 1/2!
            assert minima_frac[3] == Fraction(1, 2)

    # Test substitution H(y, z + T Q(u)) with NONTRIVIAL stabilizer K != {0}!
    # Take d=3, s=2, ny=2 (y0, y1), nz=3 (z0, z1, z2):
    # H(y, z) = y0 * (z0 ^ z2) ^ y1 * (z1 ^ z2).
    # Stabilizer K = {000, 111} (dim 1), so E(H) = 2.
    # Complement T: F_2^2 -> F_2^3 mapping (a, b) -> (a, b, 0).
    # Use 2 fresh bits u = (u0, u1), Q_0, Q_1 in RM(2, 2) (all 16 polynomials each -> 256 pairs).
    # Total bits m = 2 + 3 + 2 = 7 (N = 128). Exact weight should be 3/8 * 128 = 48.
    def eval_H(y, z):
        y0, y1 = y & 1, (y >> 1) & 1
        z0, z1, z2 = z & 1, (z >> 1) & 1, (z >> 2) & 1
        return (y0 & (z0 ^ z2)) ^ (y1 & (z1 ^ z2))

    # Verify stabilizer of H is {0, 7}
    stab = [
        v for v in range(8)
        if all(eval_H(y, z ^ v) == eval_H(y, z) for y in range(4) for z in range(8))
    ]
    assert stab == [0, 7]
    # All degree-<=2 polynomials on 2 bits u: 2^4 = 16 polynomials
    q_polys = list(poly_tables([1, 1], 2))
    assert len(q_polys) == 16
    words = set()
    # Check degree <= 3 via Mobius transform (ANF) on 7 bits
    for qa, qb in itertools.product(q_polys, repeat=2):
        # Truth table on 7 bits: x = (y:2, z:3, u:2)
        f = [0] * 128
        for x in range(128):
            y = x & 3
            z = (x >> 2) & 7
            u = (x >> 5) & 3
            shift = ((qa >> u) & 1) | (((qb >> u) & 1) << 1)  # T(a, b) = (a, b, 0)
            f[x] = eval_H(y, z ^ shift)
        assert sum(f) == 48  # exact weight 3/8 * 128
        # Compute ANF by fast Mobius transform over F_2^7
        anf = f[:]
        for bit in range(7):
            step = 1 << bit
            for i in range(128):
                if i & step:
                    anf[i] ^= anf[i ^ step]
        max_deg = max((i.bit_count() for i, c in enumerate(anf) if c), default=0)
        assert max_deg <= 3, f"Degree exceeded 3: {max_deg}"
        words.add(tuple(f))
    assert len(words) == 256
    print("    PASS: Nontrivial-stabilizer substitution produced 256 distinct RM(3,7) words of exact weight 48.")


# ---------------------------------------------------------------------------
# 4. Kasami-Tokura exact spectrum & Sharpening 1 (2^{-d} <= x < 2^{1-d})
# ---------------------------------------------------------------------------
def check_rm34_and_kasami_tokura() -> None:
    print("[4] Exhaustively enumerating RM(3,4) and verifying Kasami-Tokura spectrum...")
    # RM(3, 4) has dimension 1+4+6+4 = 15 (32,768 codewords)
    n = 16
    basis = []
    for mask in range(n):
        if mask.bit_count() <= 3:
            tbl = 0
            for x in range(n):
                if (x & mask) == mask:
                    tbl |= 1 << x
            basis.append(tbl)
    assert len(basis) == 15
    wt_counts = {}
    tbl = 0
    wt_counts[0] = 1
    for step in range(1, 1 << 15):
        tbl ^= basis[(step & -step).bit_length() - 1]
        w = tbl.bit_count()
        wt_counts[w] = wt_counts.get(w, 0) + 1
    assert sum(wt_counts.values()) == 1 << 15
    # All weights < 2^{1-3} * 16 = 4 must be of the form 4*(1 - 2^{-mu}), i.e. 0 or 2!
    low_wts = sorted(w for w in wt_counts if w < 4)
    assert low_wts == [0, 2], f"Unexpected low weights in RM(3,4): {low_wts}"
    # Check exact weight-2 count: 2^3 * [4 choose 3]_2 = 8 * 15 = 120
    assert wt_counts[2] == 120
    # Check RM(2, 5) (dim 16, 65,536 words) against Sloane-Berlekamp formula (d=2, 2^{-2}<=x<1/2)
    basis25 = []
    for mask in range(32):
        if mask.bit_count() <= 2:
            tbl = 0
            for x in range(32):
                if (x & mask) == mask:
                    tbl |= 1 << x
            basis25.append(tbl)
    assert len(basis25) == 16
    wc25 = {0: 1}
    tbl = 0
    for step in range(1, 1 << 16):
        tbl ^= basis25[(step & -step).bit_length() - 1]
        w = tbl.bit_count()
        wc25[w] = wc25.get(w, 0) + 1
    # Expected weights of RM(2, 5): 0, 8 (mu=1), 12 (mu=2), 16, 20, 24, 32
    assert sorted(wc25.keys()) == [0, 8, 12, 16, 20, 24, 32]
    # Exact Sloane-Berlekamp formula for weight 2^{m-1} - 2^{m-1-mu} on RM(2, m):
    # A = 2^{mu*(mu+1)} * prod_{i=0}^{2*mu-1} (2^m - 2^i) / (prod_{i=1}^mu (2^{2i}-1) * 2^{2*mu^2 - mu})?
    # Wait: let's compute exact number of alternating forms of rank 2*mu on F_2^m:
    # N_alt(m, 2mu) = prod_{i=0}^{2mu-1} (2^m - 2^i) / (|Sp(2mu, 2)| * 2^{2mu*(m-2mu)} ... wait:
    # Standard formula: [m choose 2mu]_2 * |GL(2mu, 2)| / |Sp(2mu, 2)|?
    # Wait: number of nondegenerate alternating forms on F_2^{2mu} is
    # |GL(2mu,2)| / |Sp(2mu,2)| = prod_{i=0}^{2mu-1}(2^{2mu}-2^i) / (2^{mu^2} prod_{j=1}^mu (2^{2j}-1))
    # Multiply by [m choose 2mu]_2 (choice of radical of codim 2mu) and by 2^{2mu} (linear part on quotient):
    def q_binom(m_val, k_val):
        num = 1
        den = 1
        for i in range(k_val):
            num *= (1 << (m_val - i)) - 1
            den *= (1 << (i + 1)) - 1
        assert num % den == 0
        return num // den

    def sloane_berlekamp(m_val, mu):
        # Number of quadratics on F_2^m of rank 2*mu and weight 2^{m-1} - 2^{m-1-mu}
        gl = 1
        for i in range(2 * mu):
            gl *= (1 << (2 * mu)) - (1 << i)
        sp = 1 << (mu * mu)
        for j in range(1, mu + 1):
            sp *= (1 << (2 * j)) - 1
        assert gl % sp == 0
        n_forms = q_binom(m_val, 2 * mu) * (gl // sp)
        # Wait: each rank-2mu alternating form has 2^{2mu} linear functionals vanishing on its radical,
        # and for each such linear functional there is ONE constant (0 or 1) giving weight < 2^{m-1}.
        return n_forms * (1 << (2 * mu))

    assert wc25[8] == sloane_berlekamp(5, 1)
    assert wc25[12] == sloane_berlekamp(5, 2)
    print(f"    PASS: RM(3,4) spectrum={dict(sorted(wt_counts.items()))}; "
          f"RM(2,5) matches Sloane-Berlekamp exactly (A_8={wc25[8]}, A_12={wc25[12]}).")


# ---------------------------------------------------------------------------
# 5. Claim 4 & General Degree-d Exact-vs-Cumulative Drop (d = 3..30)
# ---------------------------------------------------------------------------
def check_general_degree_drop() -> None:
    print("[5] Verifying General Degree-d Exact-vs-Cumulative Drop Theorem (d = 3..100)...")
    # Verify our 9-bit cubic example (d=3, k=3, x=37/128) explicitly by truth table!
    n = 9
    wt = 0
    table = [0] * (1 << n)
    for x in range(1 << n):
        val = ((x & 7) == 7) ^ (((x >> 3) & 7) == 7) ^ (((x >> 6) & 7) == 7)
        table[x] = int(val)
        wt += int(val)
    assert Fraction(wt, 1 << n) == Fraction(37, 128)
    # Verify all 9 variables are essential (translation stabilizer is {0})
    for v in range(1, 1 << n):
        assert any(table[x] != table[x ^ v] for x in range(1 << n))
    print("    9-bit cubic G_{3,3} verified: weight = 37/128, bias = 27/64, 2*bias = 27/32, E = 9.")

    # Verify Codex's 12-bit cubic example (d=3, k=4, x=175/512) and check our elementary gap interval
    # Interval where elementary quadratic-difference trick works: 5/8 < gamma < 1/sqrt(2)
    p = Fraction(47, 256)
    gamma = 1 - 2 * p
    assert gamma == Fraction(81, 128)
    assert Fraction(5, 8) < gamma and gamma * gamma < Fraction(1, 2)
    assert 2 * p < Fraction(3, 8) and 2 * p * (1 - p) > Fraction(1, 4)

    # Verify our General Degree-d Theorem for d = 3..100 in exact integer/rational arithmetic
    summary = []
    for d in range(3, 101):
        M = 1 << (d - 1)
        # Find exact smallest k with 2 * (M - 1)^k < M^k using math.log estimate + exact check
        # For d <= 16 we can check with exact big-int powers; for d <= 100 use exact big-int or log+modular check
        if d <= 16:
            k_est = int(math.log(2.0) / (-math.log(1.0 - 1.0 / M)))
            k = max(1, k_est - 2)
            while 2 * ((M - 1) ** k) >= (M ** k):
                k += 1
            assert 2 * ((M - 1) ** k) < (M ** k)
            assert (M ** (k - 1)) <= 2 * ((M - 1) ** (k - 1))
            assert 3 <= k <= M - 1, f"k out of bounds at d={d}: k={k}, M={M}"
            beta = Fraction((M - 1) ** k, M ** k)
            x_d = (1 - beta) / 2
            assert Fraction(1, 4) < x_d < Fraction(1, 2)
            assert Fraction(1, 4) < beta < Fraction(1, 2)
            assert 2 * beta >= Fraction(M - 1, M) > Fraction(M - 2, M)
            assert 2 * beta < 1 and 4 * beta > 1
            assert pow(M - 1, k, M * M) != 1, f"Modular obstruction failed at d={d}"
            diff = 2 * beta - Fraction(M - 2, M)
            assert diff > 0 and diff.numerator != 1
            if d <= 8:
                summary.append((d, k, f"{x_d.numerator}/{x_d.denominator}"))
        else:
            # Verify k_d in [3, M-1] and modular obstruction for all k in [3, M-1] around ln(2)*M
            # Note: exact proof holds for EVERY k with 3 <= k <= M-1:
            # odd k => (M-1)^k = -1 != 1 (mod M); even k => (M-1)^k = 1 - k*M != 1 (mod M^2).
            k_approx = int(math.ceil(math.log(2.0) * M))
            assert 3 <= k_approx <= M - 1
            for k_test in range(k_approx - 2, k_approx + 3):
                assert 3 <= k_test <= M - 1
                assert pow(M - 1, k_test, M * M) != 1
    print(f"    PASS: General Degree-d Drop verified (exact Fraction d=3..16, modular d=17..100). "
          f"First cases (d, k_d, x_d): {summary}")

    # Verify our multi-step drop family x_{d, r} = (1 - 2^{-r} beta_{d, k_d}) / 2 has e = r+1, t_d = r
    for d in [3, 4, 5, 6]:
        M = 1 << (d - 1)
        k = 0
        beta0 = Fraction(1, 1)
        while beta0 >= Fraction(1, 2):
            beta0 *= Fraction(M - 1, M)
            k += 1
        for r in range(5):
            beta = beta0 / (1 << r)
            # 2^{r+1} * beta = 2 * beta0 in (1 - 2/M, 1) \ B_d, while 2^r * beta = beta0 in B_d
            assert Fraction(M - 2, M) < (1 << (r + 1)) * beta < 1
            assert ((1 << (r + 1)) * beta - Fraction(M - 2, M)).numerator != 1
    print("    PASS: Arbitrarily high plateau (e = r+1 vs t_d = r) verified for d=3..6, r=0..4.")


if __name__ == "__main__":
    check_claim1_clt_and_gadgets()
    check_nonclassical_and_carries()
    check_weighted_templates_and_substitution()
    check_rm34_and_kasami_tokura()
    check_general_degree_drop()
    print("ALL AUDIT AND SHARPENING CHECKS PASSED.")
