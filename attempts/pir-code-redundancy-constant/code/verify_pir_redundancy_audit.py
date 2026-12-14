#!/usr/bin/env python3
"""Independent stdlib-only verification script for the Wave 17B Batch 2 audit
and sharpening of `pir-code-redundancy-constant`.

Verifies:
  1. Refutation of the 3/sqrt(2) asymptotic claim in 2026-12-13-codex-scheduled.md
     (Claim 4 arithmetic bug), plus verification of its valid Claims 1-2.
  2. Universal Lifted AG(d, q) construction (Theorem 1) for q = 3, 4, 5, 7
     (including composite m and even-server +1 extension to k = q + 3 for odd q),
     with full end-to-end linear-form XOR and disjointness checks.
  3. Exact exterior-square kernel dimension k(k-3)/2 for k = 4..8 (Theorem 2),
     plus concrete check on the lifted-ternary-line code (d=2, m=1).
  4. Affine-plane C_4-free partition of K_{L,L} and the Cyclomatic Barrier
     (Theorem 4) > (3/sqrt(2)) sqrt(s) for all 1 <= s <= 5000.
  5. Problem (P) affine-subspace lower bound (Theorem 5) and witness check for
     n = 5, h = 4, plus codex-scheduled Claim 1 grid witnesses for n <= 20.
"""

from fractions import Fraction
import itertools
import math
import random


def f2_rank(bitmasks):
    """Compute F_2-rank of a collection of integer bitmasks."""
    basis = {}
    for v in bitmasks:
        while v:
            b = v.bit_length() - 1
            if b not in basis:
                basis[b] = v
                break
            v ^= basis[b]
    return len(basis)


# ---------------------------------------------------------------------------
# 1. Audit of 2026-12-13-codex-scheduled.md (Claims 1, 2, 4)
# ---------------------------------------------------------------------------

def verify_codex_scheduled_audit():
    print("=== 1. Audit of 2026-12-13-codex-scheduled.md ===")

    # 1a. Refutation of Claim 4's r/N algebra:
    # Claim 3 blue parity count: C(d, 2) * (n / L) * (q - 1) * (L/2 + 1)
    # Divided by N = d * n * q:
    for d in [2, 3, 4, 10, 100]:
        for L in [2, 4, 16, 64]:
            for q in [4, 16, 64]:
                n = L ** d if d <= 4 and L <= 4 else 1  # cancels in ratio
                N = d * n * q
                blue = (d * (d - 1) // 2) * n * (q - 1) * Fraction(L // 2 + 1, L)
                actual_ratio = blue / N
                exact_formula = Fraction(d - 1, 2) * (Fraction(1, 2) + Fraction(1, L)) * (1 - Fraction(1, q))
                assert actual_ratio == exact_formula
                claimed_formula = (1 - Fraction(1, d)) * (Fraction(1, 2) + Fraction(1, L))
                if d >= 3:
                    # Actual blue/N exceeds claimed by factor ~ d/2
                    assert actual_ratio / (1 - Fraction(1, q)) == claimed_formula * Fraction(d, 2)

    # Even with zero red parities and L, q -> inf, (N + r_blue) / sqrt(s_0) >= 2.5 > sqrt(6) > 3/sqrt(2)
    min_ratio = float("inf")
    prev = 0.0
    for d in range(2, 10001):
        val = math.sqrt(2 * d / (d - 1)) + 0.5 * math.sqrt(d * (d - 1) / 2)
        if d == 2:
            assert abs(val - 2.5) < 1e-12
        else:
            assert val > prev, f"Expected strictly increasing at d={d}"
        prev = val
        min_ratio = min(min_ratio, val)
    assert min_ratio >= 2.5 - 1e-12
    assert 2.5 > math.sqrt(6) > 3.0 / math.sqrt(2)
    print(f"  [PASS] Claim 4 bug certified: blue/N = ((d-1)/2)(1/2+1/L)(1-1/q), "
          f"min_(d>=2) (N+blue)/sqrt(s0) = {min_ratio:.6f} > sqrt(6)={math.sqrt(6):.6f} > 3/sqrt(2)={3/math.sqrt(2):.6f}")

    # 1b. Verify Claim 1 grid construction h_P(n) <= 4 * ceil(sqrt(n)) for n = 2..20
    for n in range(2, 21):
        ell = math.isqrt(n - 1) + 1
        h = 4 * ell
        # Place vertices in cells (r, c) of ell x ell grid
        cells = [(v // ell, v % ell) for v in range(n)]
        # Linear forms: bit 0 of row r + bit 0 of col c; bit 1 of row r + bit 1 of col c
        # Coordinate layout: [0..ell-1]=row_bit0, [ell..2ell-1]=col_bit0,
        #                    [2ell..3ell-1]=row_bit1, [3ell..4ell-1]=col_bit1
        lam = {}
        mu = {}
        for y, (r, c) in enumerate(cells):
            lam[y] = (1 << r) | (1 << (ell + c))
            mu[y] = (1 << (2 * ell + r)) | (1 << (3 * ell + c))
            assert (lam[y] & mu[y]) == 0  # disjoint supports

        for u, v in itertools.combinations(range(n), 2):
            r1, c1 = cells[u]
            r2, c2 = cells[v]
            # Assign 2-bit colors to rows and cols before complementing cols
            row_col = [2] * ell  # '10' for unused rows
            col_col = [3] * ell  # '11' for unused cols
            if r1 != r2 and c1 != c2:
                row_col[r1] = col_col[c1] = 0  # '00'
                row_col[r2] = col_col[c2] = 1  # '01'
            elif r1 == r2:
                row_col[r1] = col_col[c1] = col_col[c2] = 0
            else:
                col_col[c1] = row_col[r1] = row_col[r2] = 0
            # Complement both bits on all columns
            col_col = [x ^ 3 for x in col_col]
            x_e = 0
            for r in range(ell):
                if row_col[r] & 1:
                    x_e |= 1 << r
                if (row_col[r] >> 1) & 1:
                    x_e |= 1 << (2 * ell + r)
            for c in range(ell):
                if col_col[c] & 1:
                    x_e |= 1 << (ell + c)
                if (col_col[c] >> 1) & 1:
                    x_e |= 1 << (3 * ell + c)
            for y in range(n):
                l_val = (lam[y] & x_e).bit_count() & 1
                m_val = (mu[y] & x_e).bit_count() & 1
                expected = 1 if y in (u, v) else 0
                assert l_val * m_val == expected
    print("  [PASS] Claim 1 grid construction h_P(n) <= 4*ceil(sqrt(n)) verified for all n = 2..20")

    # 1c. Verify Claim 2 probabilistic union bound < 1 for all m = 5..30
    for m in range(5, 31):
        q = 1 << m
        h = (4 * q + m - 1) // m
        # Bound: q * sum_{k=1}^m 2^(m*k + 2^k - k*(h-1))
        total_fail = 0.0
        for k in range(1, m + 1):
            exp = m * k + (1 << k) - k * (h - 1)
            assert exp < -10 or m == 5  # rapidly negative
            total_fail += (2.0 ** exp) if exp > -1000 else 0.0
        total_fail *= q
        assert total_fail < 1.0, f"Failed at m={m}: {total_fail}"
    print("  [PASS] Claim 2 probabilistic union bound < 1 verified for all m = 5..30 (max at m=5)")


# ---------------------------------------------------------------------------
# 2. Theorem 1: Universal Lifted AG(d, q) Construction (q = 3, 4, 5, 7)
# ---------------------------------------------------------------------------

def gf4_add(a, b):
    return a ^ b


def gf4_mul(a, b):
    # F_4 = F_2[x]/(x^2 + x + 1): 0, 1, 2=x, 3=x+1
    table = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    return table[a][b]


def gf_ops(q):
    """Return (add, sub, mul) on {0, ..., q-1} for prime q or q = 4."""
    if q == 4:
        return gf4_add, gf4_add, gf4_mul
    return (
        lambda a, b: (a + b) % q,
        lambda a, b: (a - b) % q,
        lambda a, b: (a * b) % q,
    )


def verify_lifted_ag_full(q, d, m, omega, sample_targets=None, check_even_ext=False, seed=20261214):
    """End-to-end linear-form check of the Universal Lifted AG(d, q) (q+2)-PIR code."""
    add, sub, mul = gf_ops(q)
    if m > 1:
        assert pow(omega, q - 1, m) == 1
        ev = [0] + [pow(omega, r, m) for r in range(q - 1)]
        assert len(set(ev)) == q
        for i in range(q):
            for j in range(i + 1, q):
                assert math.gcd((ev[i] - ev[j]) % m, m) == 1
    else:
        ev = [0] * q

    pts_aff = list(itertools.product(range(q), repeat=d))
    V = [(v, a) for v in pts_aff for a in range(m)]

    # Enumerate affine lines in F_q^d
    lines = set()
    for v0 in pts_aff:
        for u in pts_aff:
            if not any(u):
                continue
            line = tuple(sorted(
                tuple(add(v0[c], mul(t, u[c])) for c in range(d))
                for t in range(q)
            ))
            lines.add(line)
    lines = sorted(lines)
    expected_lines = (q ** d) * (q ** d - 1) // (q * (q - 1))
    assert len(lines) == expected_lines

    # Build all m^2 lifts per line
    blocks = []
    for line in lines:
        for alpha in range(m):
            for beta in range(m):
                blk = frozenset((line[j], (alpha * ev[j] + beta) % m) for j in range(q))
                blocks.append(blk)
    assert len(blocks) == expected_lines * m * m

    # Build transversal Q of mu_{q-1} acting freely on (Z/mZ)\{0} and S0
    mu_grp = [pow(omega, r, m) for r in range(q - 1)]
    Q = set()
    seen_m = set()
    for x in range(1, m):
        if x not in seen_m:
            orb = {(x * u) % m for u in mu_grp}
            assert len(orb) == q - 1
            Q.add(x)
            seen_m |= orb
    S0 = set()
    for x in range(1, m):
        cnt = sum(1 for u in mu_grp if u != 1 and (x * (1 - u)) % m in Q)
        if cnt % 2 == 0:
            S0.add(x)

    def check_subset(B):
        idx = {U: i for i, U in enumerate(B)}
        inc = {w: [] for w in V}
        for U in B:
            for w in U:
                inc[w].append(U)

        # Precompute linear forms as bitmasks over B
        p_form = {}
        for w in V:
            mask = 0
            for U in inc[w]:
                mask |= 1 << idx[U]
            p_form[w] = mask
        g_form = (1 << len(B)) - 1

        # Overall extension column for even-server +1 theorem (sum of all columns)
        all_cols_keys = ([("x", U) for U in B] + [("p", w) for w in V] + [("g",)])
        ext_form = 0
        for U in B:
            ext_form ^= 1 << idx[U]
        for w in V:
            ext_form ^= p_form[w]
        ext_form ^= g_form

        def col_form(col):
            if col[0] == "x":
                return 1 << idx[col[1]]
            if col[0] == "p":
                return p_form[col[1]]
            if col[0] == "g":
                return g_form
            if col[0] == "ext":
                return ext_form
            raise AssertionError(col)

        targets = B if sample_targets is None else random.Random(seed).sample(B, min(sample_targets, len(B)))
        for T in targets:
            Tl = sorted(T)
            line_pts = [v for v, _ in Tl]
            above = {v: a for v, a in Tl}
            v0, v1 = line_pts[0], line_pts[1]
            D_vec = tuple(sub(v1[c], v0[c]) for c in range(d))
            line_set = set(line_pts)

            def coset_rep(w):
                s_vec = tuple(sub(w[c], v0[c]) for c in range(d))
                return min(
                    tuple(add(s_vec[c], mul(t, D_vec[c])) for c in range(d))
                    for t in range(q)
                )

            off_chosen = set()
            off_seen = set()
            for v in pts_aff:
                if v in line_set:
                    continue
                rep = coset_rep(v)
                if rep not in off_seen:
                    sub_1d = {
                        coset_rep(tuple(add(v0[c], mul(lam, sub(v[c], v0[c]))) for c in range(d)))
                        for lam in range(1, q)
                    }
                    assert len(sub_1d) == q - 1
                    off_chosen.add(rep)
                    off_seen |= sub_1d

            pos_in_line = {v: j for j, v in enumerate(line_pts)}
            C = set()
            for v, a in V:
                if (v, a) in T:
                    continue
                if v not in line_set:
                    if coset_rep(v) in off_chosen:
                        C.add((v, a))
                else:
                    j = pos_in_line[v]
                    diff = (a - above[v]) % m
                    assert diff != 0
                    if (j == 0 and diff in S0) or (j > 0 and diff in Q):
                        C.add((v, a))

            recs = [[("x", T)]]
            for w in T:
                recs.append([("p", w)] + [("x", U) for U in inc[w] if U != T])
            r_last = [("g",)] + [("p", w) for w in C]
            r_last += [("x", U) for U in B if not (U & T) and (len(U & C) % 2 == 0)]
            recs.append(r_last)

            assert len(recs) == q + 2
            seen_cols = set()
            for R in recs:
                f = 0
                for col in R:
                    assert col not in seen_cols, f"Overlap {col}"
                    seen_cols.add(col)
                    f ^= col_form(col)
                assert f == (1 << idx[T])

            if check_even_ext:
                assert (q + 2) % 2 == 1  # odd server count
                r_ext = [("ext",)] + [col for col in all_cols_keys if col not in seen_cols]
                f = 0
                for col in r_ext:
                    assert col not in seen_cols
                    f ^= col_form(col)
                assert f == (1 << idx[T])

    check_subset(blocks)
    # Also check a random sub-design (truncation)
    rng = random.Random(seed)
    sub_B = rng.sample(blocks, max(1, len(blocks) // 3))
    check_subset(sub_B)
    s_full = len(blocks)
    r_full = len(V) + 1
    ratio = r_full / math.sqrt(s_full)
    ext_str = f" (+even ext k={q+3})" if check_even_ext else ""
    print(f"  [PASS] q={q} (k={q+2}{ext_str}), d={d}, m={m}: "
          f"s={s_full}, r={r_full}, r/sqrt(s)={ratio:.4f} (asymp sqrt({q*(q-1)})={math.sqrt(q*(q-1)):.4f})")


def verify_theorem_1():
    print("=== 2. Theorem 1: Universal Lifted AG(d, q) Construction ===")
    # q=3 (k=5, 6), odd m
    verify_lifted_ag_full(3, 1, 1, 1, check_even_ext=True)
    verify_lifted_ag_full(3, 2, 1, 1, check_even_ext=True)
    verify_lifted_ag_full(3, 2, 5, 4, sample_targets=60, check_even_ext=True)
    # q=4 (F_4, k=6), m=7 (7 = 1 mod 3, 2^3 = 1 mod 7)
    verify_lifted_ag_full(4, 1, 7, 2, sample_targets=49, check_even_ext=False)
    verify_lifted_ag_full(4, 2, 7, 2, sample_targets=30, check_even_ext=False)
    # q=5 (k=7, 8), prime m=5, 13 and composite m=25 (7^2 = -1 mod 25)
    verify_lifted_ag_full(5, 1, 5, 2, check_even_ext=True)
    verify_lifted_ag_full(5, 2, 5, 2, sample_targets=40, check_even_ext=True)
    verify_lifted_ag_full(5, 1, 13, 5, sample_targets=40, check_even_ext=True)
    verify_lifted_ag_full(5, 1, 25, 7, sample_targets=30, check_even_ext=True)
    # q=7 (k=9, 10), m=7 (omega=3) and m=13 (omega=4)
    verify_lifted_ag_full(7, 1, 7, 3, check_even_ext=True)
    verify_lifted_ag_full(7, 1, 13, 4, sample_targets=40, check_even_ext=True)


# ---------------------------------------------------------------------------
# 3. Theorem 2: Exact Exterior-Square Kernel Dimension k(k-3)/2
# ---------------------------------------------------------------------------

def verify_theorem_2():
    print("=== 3. Theorem 2: Exact Exterior-Square Kernel Dimension ===")
    for k in range(4, 9):
        expected = k * (k - 3) // 2
        assert expected == (k - 1) * (k - 2) // 2 - 1

        # Case 1: T_k = empty, k-1 nonempty disjoint parity sets -> Lambda^2(F_2^{k-1})
        pairs1 = list(itertools.combinations(range(k - 1), 2))
        p1_idx = {p: i for i, p in enumerate(pairs1)}
        gens1 = []
        for a, b, c in itertools.permutations(range(k - 1), 3):
            if a < b:
                e1 = (min(a, c), max(a, c))
                e2 = (min(b, c), max(b, c))
                gens1.append((1 << p1_idx[e1]) ^ (1 << p1_idx[e2]))
        r1 = f2_rank(gens1)
        assert r1 == expected, (k, r1, expected)

        # Case 2: all k nonempty disjoint parity sets -> C_4 generators in Lambda^2(F_2^k)
        pairs2 = list(itertools.combinations(range(k), 2))
        p2_idx = {p: i for i, p in enumerate(pairs2)}
        gens2 = []
        for quad in itertools.combinations(range(k), 4):
            a, b, c, d_ = quad
            for (u1, u2), (v1, v2) in [((a, b), (c, d_)), ((a, c), (b, d_)), ((a, d_), (b, c))]:
                mask = 0
                for u in (u1, u2):
                    for v in (v1, v2):
                        e = (min(u, v), max(u, v))
                        mask ^= 1 << p2_idx[e]
                gens2.append(mask)
        r2 = f2_rank(gens2)
        assert r2 == expected, (k, r2, expected)
        print(f"  [PASS] k={k}: dim K_i^(k) = {expected} (Case 1 rank={r1}, Case 2 rank={r2})")

    # Concrete test on lifted ternary lines (d=2, m=1): s=12, r=10, C(10,2)=45
    pts = list(itertools.product(range(3), repeat=2))
    lines = sorted({
        frozenset(tuple((v0[c] + t * u[c]) % 3 for c in range(2)) for t in range(3))
        for v0 in pts for u in pts if any(u)
    })
    assert len(lines) == 12
    # Parity columns: 0..8 = vertex stars, 9 = global parity g
    r = 10
    pairs = list(itertools.combinations(range(r), 2))
    pidx = {p: i for i, p in enumerate(pairs)}
    # Build P columns in F_2^{12}
    P_cols = []
    for v in pts:
        col = sum(1 << i for i, L in enumerate(lines) if v in L)
        P_cols.append(col)
    P_cols.append((1 << 12) - 1)  # global parity

    # Evaluation map E(e_j ^ e_k) = P_cols[j] & P_cols[k]
    eval_img = [P_cols[j] & P_cols[k] for (j, k) in pairs]
    assert f2_rank(eval_img) == 12  # surjective!

    def eval_wedge(w_mask):
        out = 0
        m = w_mask
        while m:
            lsb = m & -m
            idx_p = lsb.bit_length() - 1
            out ^= eval_img[idx_p]
            m ^= lsb
        return out

    def wedge_vec(u_mask, v_mask):
        assert (u_mask & v_mask) == 0
        out = 0
        for j in range(r):
            if (u_mask >> j) & 1:
                for k in range(r):
                    if (v_mask >> k) & 1:
                        e = (min(j, k), max(j, k))
                        out ^= 1 << pidx[e]
        return out

    # For each line T, compute its 4 nonempty parity recovery sets T_1..T_4 and 5D kernel K_T^(5)
    pt_idx = {v: i for i, v in enumerate(pts)}
    all_K_vecs = []
    for T in lines:
        Tl = sorted(T)
        v0, v1 = Tl[0], Tl[1]
        D_vec = tuple((v1[c] - v0[c]) % 3 for c in range(2))
        def coset_rep(w):
            sv = tuple((w[c] - v0[c]) % 3 for c in range(2))
            return min(tuple((sv[c] + t * D_vec[c]) % 3 for c in range(2)) for t in range(3))
        chosen = set()
        seen = set()
        for v in pts:
            if v in T:
                continue
            rep = coset_rep(v)
            if rep not in seen:
                neg_rep = coset_rep(tuple((v0[c] - (v[c] - v0[c])) % 3 for c in range(2)))
                chosen.add(rep)
                seen.add(rep)
                seen.add(neg_rep)
        t_vecs = [1 << pt_idx[w] for w in Tl]
        t4 = (1 << 9) | sum(1 << pt_idx[v] for v in pts if v not in T and coset_rep(v) in chosen)
        t_vecs.append(t4)
        # Generate K_T^(5) via (t_a + t_b) ^ t_c
        K_T = []
        for a, b, c in itertools.permutations(range(4), 3):
            if a < b:
                w = wedge_vec(t_vecs[a] ^ t_vecs[b], t_vecs[c])
                assert eval_wedge(w) == 0  # strictly in ker E!
                K_T.append(w)
        assert f2_rank(K_T) == 5
        all_K_vecs.extend(K_T)
    dim_sum_K = f2_rank(all_K_vecs)
    assert dim_sum_K == 33  # ALL of ker E (45 - 12 = 33) is spanned by sum K_i^(5)!
    print(f"  [PASS] Concrete lifted-ternary-line (d=2,m=1,s=12,r=10): "
          f"each dim K_i^(5)=5, dim(sum K_i^(5))={dim_sum_K} == dim(ker E)={45-12}")


# ---------------------------------------------------------------------------
# 4. Theorem 4: Affine-Plane C_4-Free Partition & Cyclomatic Barrier
# ---------------------------------------------------------------------------

def verify_theorem_4():
    print("=== 4. Theorem 4: Affine-Plane C_4-Free Partition & Cyclomatic Barrier ===")
    # Verify T_c = {((u1,u2),(v1,v2)) : u1*v1 + u2 + v2 = c} over F_q0 for q0 = 2, 4
    for q0 in [2, 4]:
        add, _, mul = gf_ops(q0)
        L = q0 * q0
        verts = list(itertools.product(range(q0), repeat=2))
        parts = {c: set() for c in range(q0)}
        for u in verts:
            for v in verts:
                c = add(add(mul(u[0], v[0]), u[1]), v[1])
                parts[c].add((u, v))
        assert sum(len(E) for E in parts.values()) == L * L
        for c, E in parts.items():
            assert len(E) == q0 ** 3
            # Check C_4-free: every pair of distinct left vertices shares at most 1 right neighbor
            nbrs = {u: {v for (u2, v) in E if u2 == u} for u in verts}
            for u1, u2 in itertools.combinations(verts, 2):
                assert len(nbrs[u1] & nbrs[u2]) <= 1
        print(f"  [PASS] F_{q0} affine-plane partition of K_{{{L},{L}}} into {q0} C_4-free parts (each {q0**3} edges)")

    # Verify Cyclomatic Barrier exact finite minimum > (3/sqrt(2)) sqrt(s) for all 1 <= s <= 5000
    c32 = 3.0 / math.sqrt(2.0)
    worst_gap = float("inf")
    for s in range(1, 5001):
        N_min = math.ceil(math.sqrt(2 * s + 0.25) + 0.5)
        # Minimize max(N_min + b, b + ceil(s / b) + 1) over b >= 1
        b0 = max(1, int(math.sqrt(s / 2.0)))
        best = min(
            max(N_min + b, b + (s + b - 1) // b + 1)
            for b in range(max(1, b0 - 5), b0 + 10)
        )
        gap = best - c32 * math.sqrt(s)
        assert gap > 0.0, f"Failed at s={s}: best={best}, bound={c32*math.sqrt(s)}"
        worst_gap = min(worst_gap, gap)
    print(f"  [PASS] Cyclomatic Barrier verified for all 1 <= s <= 5000 (min excess over 3/sqrt(2)*sqrt(s) = +{worst_gap:.4f})")


# ---------------------------------------------------------------------------
# 5. Theorem 5: Problem (P) Affine-Subspace Bound & n=5 Witness
# ---------------------------------------------------------------------------

def verify_theorem_5():
    print("=== 5. Theorem 5: Problem (P) Affine-Subspace Bound & Witness ===")
    # Check lower bound max(quad_rank, affine_subspace) against exact h_P(n) for n=2..6
    exact_hP = {2: 2, 3: 3, 4: 4, 5: 4, 6: 5}
    for n in range(2, 21):
        quad_lb = 1
        while quad_lb * (quad_lb - 1) // 2 < n - 1:
            quad_lb += 1
        aff_lb = (n - 2).bit_length() + 2  # ceil(log2(n-1)) + 2
        lb = max(quad_lb, aff_lb)
        if n in exact_hP:
            assert lb == exact_hP[n], (n, lb, exact_hP[n])
    # Note strict improvement of aff_lb over quad_lb at n = 4, 6, 9, 10
    improved_ns = []
    for n in range(2, 21):
        quad_lb = next(h for h in range(1, 30) if h * (h - 1) // 2 >= n - 1)
        aff_lb = (n - 2).bit_length() + 2
        if aff_lb > quad_lb:
            improved_ns.append((n, quad_lb, aff_lb))
    assert improved_ns == [(4, 3, 4), (6, 4, 5), (7, 4, 5), (10, 5, 6), (11, 5, 6)]

    # Verify Opus's published n=5, h=4 witness by finding all 10 distinct edge points in F_2^4
    lam = [0b0110, 0b0011, 0b0010, 0b0101, 0b0100]
    mu = [0b0001, 0b1100, 0b1001, 0b1000, 0b1010]
    for y in range(5):
        assert (lam[y] & mu[y]) == 0
    edge_pts = {}
    for u, v in itertools.combinations(range(5), 2):
        valid = []
        for x in range(16):
            ok = True
            for y in range(5):
                val = ((lam[y] & x).bit_count() & 1) * ((mu[y] & x).bit_count() & 1)
                if val != (1 if y in (u, v) else 0):
                    ok = False
                    break
            if ok:
                valid.append(x)
        assert len(valid) >= 1, f"No edge point for {(u, v)}"
        edge_pts[(u, v)] = valid[0]
    assert len(set(edge_pts.values())) == 10
    print(f"  [PASS] SAT-free lower bound matches exact h_P(2..6) = [2,3,4,4,5]; "
          f"beats quadratic-rank at (n,quad,aff)={improved_ns}; n=5,h=4 witness verified (10 distinct points)")


if __name__ == "__main__":
    verify_codex_scheduled_audit()
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_4()
    verify_theorem_5()
    print("\nALL AUDIT AND SHARPENING CHECKS PASSED (exit 0).")
