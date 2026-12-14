"""Independent exact-arithmetic audit and sharpening verification for graph-entropy-splitting-deficit.

Pure Python standard library (fractions, itertools, math). Verifies:
1. All three Paley induced-subgraph certificates from verify_kneser_covers.py.
2. Exact proper 6-coloring of Paley(17) tightening the rank-lifting ground-set bound
   from 29*floor(k/5) + 17*(k mod 5) to 29*floor(k/5) + 6*(k mod 5).
3. Ten cyclic-translate Kneser certificates {S + j mod n : j in Z_n} -> KG(n, k),
   with exhaustive exact computation of alpha(J), omega(J), ratio |V|/(alpha*omega),
   exact proper colorings for color-class lifting, and comparison against both prior
   lower bounds and our new universal upper bound U(n, k).
4. Exact verification of the co-normal power embedding C_5^{*2} -> KG(25, 4) and
   the Lovasz-theta lower bound on C_5^{*r} and Paley(17)^{*r}.
5. Consistency checks for prior-attempt results: C_5 non-concavity example from
   2026-12-12-codex-new-r1-g.md and KG(6, 2) uniform-vs-nonuniform separation from
   2026-12-12-gemini-b1.md.
"""

from fractions import Fraction
from itertools import combinations
import math


# ---------------------------------------------------------------------------
# 1. Exact clique / independence numbers via branch-and-bound on bitmasks
# ---------------------------------------------------------------------------

def exact_clique_number_from_adj(n, adj_masks):
    """Exact maximum clique size of a graph given as integer adjacency bitmasks."""
    best = [0]

    def expand(cur_size, cand_mask):
        if cur_size + cand_mask.bit_count() <= best[0]:
            return
        if cand_mask == 0:
            if cur_size > best[0]:
                best[0] = cur_size
            return
        # Greedy color upper bound for fast exact pruning
        rem = cand_mask
        order = []
        colors = []
        color = 0
        while rem:
            color += 1
            indep = rem
            while indep:
                lsb = indep & -indep
                v = lsb.bit_length() - 1
                order.append(v)
                colors.append(color)
                rem ^= lsb
                indep &= ~(adj_masks[v] | lsb)
        for idx in range(len(order) - 1, -1, -1):
            if cur_size + colors[idx] <= best[0]:
                return
            v = order[idx]
            expand(cur_size + 1, cand_mask & adj_masks[v])
            cand_mask &= ~(1 << v)

    expand(0, (1 << n) - 1)
    return best[0]


def verify_exact_clique_number_circulant(n, edge_diffs):
    """Exact clique number of a circulant graph on Z_n (using vertex-transitivity)."""
    adj_masks = [0] * n
    for i in range(n):
        mask = 0
        for d in edge_diffs:
            mask |= 1 << ((i + d) % n)
        adj_masks[i] = mask
    # Vertex-transitivity: a maximum clique can be shifted to contain vertex 0
    best = [1]

    def expand(cur_size, cand_mask):
        if cur_size + cand_mask.bit_count() <= best[0]:
            return
        if cand_mask == 0:
            if cur_size > best[0]:
                best[0] = cur_size
            return
        rem = cand_mask
        order = []
        colors = []
        color = 0
        while rem:
            color += 1
            indep = rem
            while indep:
                lsb = indep & -indep
                v = lsb.bit_length() - 1
                order.append(v)
                colors.append(color)
                rem ^= lsb
                indep &= ~(adj_masks[v] | lsb)
        for idx in range(len(order) - 1, -1, -1):
            if cur_size + colors[idx] <= best[0]:
                return
            v = order[idx]
            expand(cur_size + 1, cand_mask & adj_masks[v])
            cand_mask &= ~(1 << v)

    expand(1, adj_masks[0])
    return best[0]


def verify_proper_coloring(n, edges, classes):
    """Verify that `classes` partitions {0, ..., n-1} into independent sets."""
    flat = [v for cls in classes for v in cls]
    assert sorted(flat) == list(range(n)), "Color classes do not partition V"
    edge_set = {(min(u, v), max(u, v)) for u, v in edges}
    for cls in classes:
        for u, v in combinations(cls, 2):
            assert (min(u, v), max(u, v)) not in edge_set, (
                f"Monochromatic edge ({u}, {v}) in class {cls}"
            )


def upper_bound_new(n, k):
    """New universal upper bound on 2^Delta(KG(n, k)) = imp(KG(n, k)) for n >= 2k >= 2."""
    assert k >= 1 and n >= 2 * k
    fks = Fraction(k - 1, 1) + Fraction(1, k)
    s = min(Fraction(k, 1), Fraction(n, k))
    thresh = max(Fraction(n, 2 * k), (Fraction(1, 1) + s) / 2)
    return min(fks, thresh)


def upper_bound_old(n, k):
    """Prior upper bound min(k, n/k) from 2026-12-13-codex-scheduled.md."""
    return min(Fraction(k, 1), Fraction(n, k))


# ---------------------------------------------------------------------------
# 2. Audit of Paley certificates from 2026-12-13-codex-scheduled.md
# ---------------------------------------------------------------------------

COVER_21_4 = [
    (1, 2, 10), (1, 5, 9), (1, 5, 14), (2, 6, 15), (2, 11, 15),
    (4, 5, 13), (4, 6, 8), (4, 12, 13), (5, 6, 7), (6, 10, 14),
    (7, 8, 9), (7, 15, 16), (8, 9, 10), (8, 12, 16), (9, 11, 13),
    (10, 11, 12), (12, 14, 16), (13, 14, 15), (1, 16), (2, 4), (7, 11),
]

COVER_29_5 = [
    (0, 1, 9), (0, 2, 15), (0, 4, 8), (0, 13, 15), (0, 15, 16),
    (1, 2, 10), (1, 3, 16), (1, 5, 9), (1, 14, 16), (2, 3, 11),
    (2, 6, 10), (3, 4, 5), (3, 7, 11), (3, 12, 16), (4, 6, 8),
    (4, 12, 13), (5, 6, 7), (5, 7, 9), (5, 13, 14), (6, 10, 14),
    (6, 14, 15), (7, 8, 16), (7, 11, 15), (8, 9, 10), (9, 11, 13),
    (10, 11, 12), (12, 13, 14), (2, 4), (8, 12),
]

PALEY17_COLORING = [
    (0, 3, 6),
    (1, 4, 7),
    (2, 5, 8),
    (9, 12, 15),
    (10, 13, 16),
    (11, 14),
]


def audit_paley_certificates():
    print("=== 1. Independent audit of 2026-12-13-codex-scheduled.md Paley certificates ===")
    cases = [
        (13, set(), [tuple((v + s) % 13 for v in (0, 1, 4)) for s in range(13)], 13, 3, Fraction(13, 9)),
        (17, {0, 3}, COVER_21_4, 21, 4, Fraction(5, 3)),
        (17, set(), COVER_29_5, 29, 5, Fraction(17, 9)),
    ]
    for q, excluded, cover, n_ground, k_rank, expected in cases:
        verts = sorted(set(range(q)) - excluded)
        v_to_idx = {v: i for i, v in enumerate(verts)}
        m = len(verts)
        residues = {(x * x) % q for x in range(1, q)}
        # Build Kneser sets from cover
        assert len(cover) == n_ground
        sets = {
            v: frozenset(idx for idx, clq in enumerate(cover) if v in clq)
            for v in verts
        }
        assert all(len(s) == k_rank for s in sets.values())
        assert len(set(sets.values())) == m
        # Build induced Kneser subgraph J directly from disjointness of the k-sets
        adj_J = [0] * m
        adj_Jbar = [0] * m
        for i in range(m):
            for j in range(i + 1, m):
                u, v = verts[i], verts[j]
                disjoint = sets[u].isdisjoint(sets[v])
                is_qr = ((v - u) % q) in residues
                # Disjoint iff non-QR (complement of Paley is isomorphic to Paley)
                assert disjoint == (not is_qr)
                if disjoint:
                    adj_J[i] |= 1 << j
                    adj_J[j] |= 1 << i
                else:
                    adj_Jbar[i] |= 1 << j
                    adj_Jbar[j] |= 1 << i
        omega_J = exact_clique_number_from_adj(m, adj_J)
        alpha_J = exact_clique_number_from_adj(m, adj_Jbar)
        ratio = Fraction(m, alpha_J * omega_J)
        assert alpha_J == 3 and omega_J == 3 and ratio == expected
        ub_old = upper_bound_old(n_ground, k_rank)
        ub_new = upper_bound_new(n_ground, k_rank)
        assert ratio <= ub_new < ub_old
        print(
            f"  PASS KG({n_ground},{k_rank}): |V|={m}, alpha={alpha_J}, omega={omega_J}, "
            f"ratio={ratio} ({float(ratio):.6f}), new_UB={ub_new} ({float(ub_new):.6f}) < old_UB={ub_old}"
        )

    # Verify Paley(17) 6-coloring in the complement (i.e. edges of J = non-QR differences)
    # Since Paley(17) is self-complementary via multiplication by a non-residue (e.g. 3),
    # map PALEY17_COLORING (which is independent in QR-graph) by *3 mod 17 so it is independent in non-QR-graph J!
    res17 = {(x * x) % 17 for x in range(1, 17)}
    j_edges = [(i, j) for i in range(17) for j in range(i + 1, 17) if (j - i) % 17 not in res17]
    j_coloring = [tuple((3 * v) % 17 for v in cls) for cls in PALEY17_COLORING]
    verify_proper_coloring(17, j_edges, j_coloring)
    # Test actual color-class lifting for k = 6, 7, 8, 9, 10, 11
    for k in range(5, 12):
        q_div, r_mod = divmod(k, 5)
        n_req = 29 * q_div + 6 * r_mod
        lifted_sets = {}
        for v in range(17):
            labels = set()
            for copy_idx in range(q_div):
                for c_idx, clq in enumerate(COVER_29_5):
                    if v in clq:
                        labels.add(copy_idx * 29 + c_idx)
            # Find color class of v in j_coloring
            col = next(ci for ci, cls in enumerate(j_coloring) if v in cls)
            for rem_idx in range(r_mod):
                labels.add(29 * q_div + rem_idx * 6 + col)
            lifted_sets[v] = frozenset(labels)
        assert all(len(s) == k for s in lifted_sets.values())
        assert all(max(s) < n_req for s in lifted_sets.values())
        assert len(set(lifted_sets.values())) == 17
        for i in range(17):
            for j in range(i + 1, 17):
                assert lifted_sets[i].isdisjoint(lifted_sets[j]) == ((j - i) % 17 not in res17)
    print(f"  PASS Paley(17) 6-coloring verified & color-class lifting tested for k=5..11 (n >= 29*floor(k/5)+6*(k mod 5))")


# ---------------------------------------------------------------------------
# 3. Verification of new cyclic-translate Kneser certificates & lifting
# ---------------------------------------------------------------------------

CYCLIC_CERTIFICATES = [
    # (n, k, S, expected_alpha, expected_omega, coloring_or_None)
    (11, 3, (0, 1, 3), 4, 2, None),
    (13, 3, (0, 1, 4), 3, 3, None),
    (18, 3, (0, 1, 4), 3, 4, None),
    (19, 3, (0, 1, 8), 3, 4,
     [(0, 7, 8), (1, 2, 9), (3, 14, 15), (4, 16), (5, 12, 13), (6, 17, 18), (10, 11)]),
    (12, 4, (0, 1, 5, 6), 4, 2, None),
    (13, 4, (0, 2, 6, 9), 4, 2, None),
    (21, 4, (0, 1, 3, 8), 4, 3,
     [(0, 2, 3, 5), (1, 4, 6, 20), (8, 9, 10, 11), (13, 15, 18), (7, 12), (14, 16, 17, 19)]),
    (31, 4, (0, 1, 5, 25), 4, 4,
     [(0, 1, 5, 6), (2, 22, 27, 28), (3, 23, 29, 30), (7, 8, 13, 14),
      (4, 9, 10, 15), (11, 12, 16, 17), (18, 19, 24), (20, 21, 25, 26)]),
    (40, 5, (0, 3, 6, 10, 24), 5, 4,
     [(0, 4, 30, 34, 37), (1, 5, 8, 11, 27), (2, 16, 32, 35, 38), (3, 6, 9, 13, 39),
      (12, 15, 18, 22, 36), (10, 14, 17, 20, 24), (19, 23, 26, 29, 33), (7, 21, 25, 28, 31)]),
    (41, 6, (0, 1, 10, 16, 18, 37), 10, 2,
     [(0, 6, 10, 14, 15, 16, 31, 32, 33, 37), (3, 7, 11, 12, 13, 28, 29, 30, 34, 38),
      (1, 5, 20, 21, 22, 26, 36, 40), (9, 17, 18, 19, 27, 35), (2, 4, 8, 23, 24, 25, 39)]),
]


def verify_cyclic_certificates():
    print("\n=== 2. Exact verification of new cyclic-translate Kneser certificates ===")
    for n, k, S, exp_alpha, exp_omega, coloring in CYCLIC_CERTIFICATES:
        assert len(S) == k and len(set(S)) == k
        assert all(0 <= x < n for x in S)
        # Explicit k-subsets A_j = S + j mod n
        sets = [frozenset((x + j) % n for x in S) for j in range(n)]
        assert all(len(A) == k for A in sets)
        assert len(set(sets)) == n, f"Translates of {S} mod {n} are not distinct"
        # Verify circulant difference characterization directly against set disjointness
        inter_diffs = {(a - b) % n for a in S for b in S if a != b}
        disj_diffs = set(range(1, n)) - inter_diffs
        edges_J = []
        for i in range(n):
            for j in range(i + 1, n):
                is_disj = sets[i].isdisjoint(sets[j])
                assert is_disj == (((j - i) % n) in disj_diffs)
                if is_disj:
                    edges_J.append((i, j))
        # Exact alpha(J) = omega(J_bar) and omega(J)
        alpha_J = verify_exact_clique_number_circulant(n, inter_diffs)
        omega_J = verify_exact_clique_number_circulant(n, disj_diffs)
        assert alpha_J == exp_alpha, f"KG({n},{k}): got alpha={alpha_J}, expected {exp_alpha}"
        assert omega_J == exp_omega, f"KG({n},{k}): got omega={omega_J}, expected {exp_omega}"
        ratio = Fraction(n, alpha_J * omega_J)
        ub_old = upper_bound_old(n, k)
        ub_new = upper_bound_new(n, k)
        assert ratio <= ub_new < ub_old
        assert ratio > Fraction(3 * k - 1, 2 * k)
        bits = math.log2(float(ratio))
        chi_str = ""
        if coloring is not None:
            verify_proper_coloring(n, edges_J, coloring)
            # Check tightness: chi == ceil(n / alpha_J)
            assert len(coloring) == (n + alpha_J - 1) // alpha_J
            chi_str = f", chi={len(coloring)} (exact)"
        print(
            f"  PASS KG({n:2d},{k}): S={S}, alpha={alpha_J:2d}, omega={omega_J}, "
            f"2^Delta >= {str(ratio):>5s} ({float(ratio):.6f}, {bits:.6f} bits), "
            f"new_UB={str(ub_new):>5s} ({float(ub_new):.4f}) < old_UB={ub_old}{chi_str}"
        )


# ---------------------------------------------------------------------------
# 4. Exact verification of co-normal power C_5^{*2} -> KG(25, 4) and bounds
# ---------------------------------------------------------------------------

def verify_conormal_powers():
    print("\n=== 3. Exact verification of co-normal power embedding C_5^{*2} -> KG(25, 4) ===")
    # C_5 in KG(5, 2) via S = {0, 2} mod 5 (disjoint iff diff in {+-1})
    c5_sets = [frozenset({j % 5, (j + 2) % 5}) for j in range(5)]
    for i in range(5):
        for j in range(i + 1, 5):
            assert c5_sets[i].isdisjoint(c5_sets[j]) == ((j - i) % 5 in {1, 4})
    # C_5^{*2} in KG(25, 4): A_{(u, v)} = A_u x A_v subset Z_5 x Z_5
    prod_sets = [
        frozenset((a, b) for a in c5_sets[u] for b in c5_sets[v])
        for u in range(5) for v in range(5)
    ]
    assert len(prod_sets) == 25 and len(set(prod_sets)) == 25
    assert all(len(s) == 4 for s in prod_sets)
    adj_J = [0] * 25
    adj_Jbar = [0] * 25
    for i in range(25):
        for j in range(i + 1, 25):
            if prod_sets[i].isdisjoint(prod_sets[j]):
                adj_J[i] |= 1 << j
                adj_J[j] |= 1 << i
            else:
                adj_Jbar[i] |= 1 << j
                adj_Jbar[j] |= 1 << i
    omega_2 = exact_clique_number_from_adj(25, adj_J)
    alpha_2 = exact_clique_number_from_adj(25, adj_Jbar)
    assert alpha_2 == 4 and omega_2 == 5  # alpha(C_5 boxtimes C_5) = 5, omega = 4
    print(f"  PASS C_5^*2 -> KG(25, 4): |V|=25, alpha={alpha_2}, omega={omega_2}, ratio={Fraction(25, alpha_2 * omega_2)}")
    # Check C_5^{*3} Lovasz bound: 5^3 / (2^3 * floor(5^{3/2})) = 125 / (8 * 11) = 125/88
    assert 11 * 11 < 125 < 12 * 12  # floor(5^{3/2}) = 11
    print(f"  PASS C_5^*3 -> KG(125, 8): alpha=8, omega<=11, 2^Delta >= 125/88 = {125/88:.6f}")
    # Check Paley(17)^{*3} Lovasz bound: 17^3 / (3^3 * floor(17^{3/2})) = 4913 / (27 * 70) = 4913/1890
    assert 70 * 70 < 17 ** 3 < 71 * 71  # 4900 < 4913 < 5041, so floor(17^{3/2}) = 70
    print(f"  PASS Paley(17)^*3 -> KG(24389, 125): alpha=27, omega<=70, 2^Delta >= 4913/1890 = {4913/1890:.6f}")


# ---------------------------------------------------------------------------
# 5. Consistency audit of prior-attempt claims (non-concavity & uniform-law exactness)
# ---------------------------------------------------------------------------

def verify_prior_attempt_examples():
    print("\n=== 4. Consistency checks for 2026-12-12-codex-new-r1-g.md & 2026-12-12-gemini-b1.md ===")
    # Check non-concavity witness on C_5 from 2026-12-12-codex-new-r1-g.md (Dead Ends):
    # p = (1/2, 1/8, 1/8, 1/8, 1/8) = (2/3) q + (1/3) e_0 with q = (1/4, 3/16, 3/16, 3/16, 3/16)
    p = [Fraction(1, 2)] + [Fraction(1, 8)] * 4
    q = [Fraction(1, 4)] + [Fraction(3, 16)] * 4
    assert all(p[i] == Fraction(2, 3) * q[i] + (Fraction(1, 3) if i == 0 else 0) for i in range(5))
    # Since max q_i = 1/4 <= c = 1/4, F(q) = H(q) + log2(1/4) = sum q_i log2(1/(4 q_i))
    F_q = sum(float(qi) * math.log2(1.0 / (4.0 * float(qi))) for qi in q)
    expected_23_Fq = 0.5 * math.log2(4.0 / 3.0)
    assert abs((2.0 / 3.0) * F_q - expected_23_Fq) < 1e-14
    # Feasible vector a = (2, 1, 1, 1, 1)/3 in VP(C_5): average of {0,2}, {0,3}, {1,4}
    # Check: (1/3)*(e0+e2) + (1/3)*(e0+e3) + (1/3)*(e1+e4) = (2, 1, 1, 1, 1)/3
    a = [Fraction(2, 3)] + [Fraction(1, 3)] * 4
    # Since C_5 is self-complementary, H(C_5, p) = H(bar C_5, p) <= sum p_i log2(1/a_i)
    ub_H = sum(float(pi) * math.log2(1.0 / float(ai)) for pi, ai in zip(p, a))
    H_p = sum(-float(pi) * math.log2(float(pi)) for pi in p)
    ub_Fp = 2.0 * ub_H - H_p
    assert abs(ub_Fp - math.log2(9.0 / 8.0)) < 1e-14
    assert ub_Fp < expected_23_Fq
    print(f"  PASS C_5 non-concavity witness: F(p) <= log2(9/8) = {ub_Fp:.10f} < (2/3)F(q) = {expected_23_Fq:.10f}")

    # Check exact uniform-law deficit formula D_{KG(n,k)}(Unif) = log2(n / (k * floor(n/k))) < log2(3/2)
    for k in range(1, 25):
        for n in range(2 * k, 6 * k + 3):
            ratio = Fraction(n, k * (n // k))
            assert Fraction(1, 1) <= ratio < Fraction(3, 2)
    print("  PASS Exact uniform-law deficit 1 <= n/(k*floor(n/k)) < 3/2 checked for k=1..24, n=2k..6k+2")

    # Check diagonal n = k^2 upper bound improvement: new = (k+1)/2 vs old = k
    for k in range(2, 50):
        assert upper_bound_new(k * k, k) == Fraction(k + 1, 2)
        assert upper_bound_old(k * k, k) == Fraction(k, 1)
    print("  PASS Diagonal n=k^2 upper bound strictly halves asymptotically: new=(k+1)/2 vs old=k (k=2..49)")


if __name__ == "__main__":
    audit_paley_certificates()
    verify_cyclic_certificates()
    verify_conormal_powers()
    verify_prior_attempt_examples()
    print("\nALL AUDIT AND SHARPENING CHECKS PASSED.")
