#!/usr/bin/env python3
"""
ZERO-DEPENDENCY PURE-PYTHON EXACT RATIONAL VERIFIER for Vamos matroid port lower bounds.
Uses ONLY Python standard library (fractions.Fraction, json, pathlib). No SciPy, no floats!

Independently re-derives every constraint semantics from scratch:
  1. Vamos rank function and dealer-stabilizer automorphism group Aut(V, e).
  2. Exact share-cap, perfect-secrecy/recovery, marginal, conditional-independence,
     and elemental Shannon (submodularity + monotonicity) validity of EVERY term in the dual proof.
  3. Exact rational nonpositivity (u <= 0), exact dual-feasibility (A^T u + E^T v <= e_M),
     and exact objective identity (b^T u + f^T v == num/den).
"""

from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import json

NON_BASES = {15, 51, 60, 195, 204}


def vamos_rank(x: int) -> int:
    return min(4, x.bit_count()) - int(x in NON_BASES)


def dealer_auts(dealer: int):
    auts = []
    for p12 in [(0, 1, 2, 3), (2, 3, 0, 1)]:
        for p34 in [(4, 5, 6, 7), (6, 7, 4, 5)]:
            for s1 in [(0, 1), (1, 0)]:
                for s2 in [(0, 1), (1, 0)]:
                    for s3 in [(0, 1), (1, 0)]:
                        for s4 in [(0, 1), (1, 0)]:
                            perm = [
                                p12[s1[0]], p12[s1[1]], p12[2 + s2[0]], p12[2 + s2[1]],
                                p34[s3[0]], p34[s3[1]], p34[2 + s4[0]], p34[2 + s4[1]],
                            ]
                            if perm[dealer] == dealer:
                                auts.append(perm)
    return auts


def map_mask(perm, m: int) -> int:
    res = 0
    for i in range(8):
        if (m >> i) & 1:
            res |= 1 << perm[i]
    return res


def apply_p(mask: int, idx_perm, nbits: int) -> int:
    res = 0
    for i in range(nbits):
        if (mask >> i) & 1:
            res |= 1 << idx_perm[i]
    return res


def freeze(obj):
    if isinstance(obj, list):
        return tuple(freeze(x) for x in obj)
    return obj


def verify_certificate(cert_path: Path):
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    dealer = cert["dealer"]
    num, den = cert["bound"]
    target = F(num, den)
    auts = dealer_auts(dealer)

    # Check every aut truly preserves Vamos rank and fixes dealer!
    for perm in auts:
        assert perm[dealer] == dealer
        for x in range(256):
            assert vamos_rank(x) == vamos_rank(map_mask(perm, x))

    g_canon = [min(map_mask(p, x) for p in auts) for x in range(256)]

    def g_key(x):
        return ("g", g_canon[x])

    # Setup D1 canonicalizer (if present)
    d1 = cert["d1"]
    d1_spine, d1_page, d1_k = d1["spine"], d1["page"], d1["k"]
    if d1_k > 0:
        assert sum(d1_spine) & sum(d1_page) == 0, "D1 spine/page not disjoint"
        n_sp, n_pg = len(d1_spine), len(d1_page)
        sp_set, pg_set = set(d1_spine), set(d1_page)
        global_syms, per_page_syms = [], []
        for perm in auts:
            sp_img = [map_mask(perm, m) for m in d1_spine]
            pg_img = [map_mask(perm, m) for m in d1_page]
            if set(sp_img) == sp_set and set(pg_img) == pg_set:
                global_syms.append(
                    ([d1_spine.index(x) for x in sp_img], [d1_page.index(x) for x in pg_img])
                )
                if all(sp_img[idx] == d1_spine[idx] for idx in range(n_sp)):
                    per_page_syms.append([d1_page.index(x) for x in pg_img])
        pg_canon = [min(apply_p(pm, pp, n_pg) for pp in per_page_syms) for pm in range(1 << n_pg)]

        def d1_key(sp_m, pages_t):
            norm_p = tuple(sorted(pg_canon[x] for x in pages_t))
            best = (sp_m, norm_p)
            for sp_p, pg_p in global_syms:
                ns = apply_p(sp_m, sp_p, n_sp)
                np_t = tuple(sorted(pg_canon[apply_p(x, pg_p, n_pg)] for x in norm_p))
                if (ns, np_t) < best:
                    best = (ns, np_t)
            return ("hd1", best[0], best[1])

        def d1_to_g(sp_m, pg_m):
            m = 0
            for i in range(n_sp):
                if (sp_m >> i) & 1: m |= d1_spine[i]
            for i in range(n_pg):
                if (pg_m >> i) & 1: m |= d1_page[i]
            return m

    # Setup D2 canonicalizer (if present)
    d2 = cert["d2"]
    if d2 is not None:
        s1_B, s1_P = d2["s1_B"], d2["s1_P"]
        B2_s1, P2_s1 = d2["B2_s1"], d2["P2_s1"]
        h2_syms = d2["h2_syms"]
        assert sum(s1_B) & sum(s1_P) == 0, "S1 spine/page not disjoint"
        assert sum(B2_s1) & sum(P2_s1) == 0, "S2 spine/page not disjoint"
        # Verify every h2_sym is induced by an exact symmetry of (g averaged over auts, h1 i.i.d. swap)!
        # Specifically: every h2_sym must map S2_to_S1(bp, p) -> h1_canon-preserving map!
        def h1_c(mask):
            bp = mask & 15; pa = (mask >> 4) & 7; pb = (mask >> 7) & 7
            if pa > pb: pa, pb = pb, pa
            return bp | (pa << 4) | (pb << 7)

        def h1_key(mask):
            return ("h1", h1_c(mask))

        def s1_to_g(bp, pp):
            m = 0
            for i in range(4):
                if (bp >> i) & 1: m |= s1_B[i]
            for j in range(3):
                if (pp >> j) & 1: m |= s1_P[j]
            return m

        # Explicitly verify h2_syms induce valid h1-preserving permutations (from auts + a<->b copy swap)!
        valid_s1_perms = []
        for perm in auts:
            if [map_mask(perm, m) for m in s1_P] == s1_P:
                sp_img = [map_mask(perm, m) for m in s1_B]
                if set(sp_img) == set(s1_B):
                    sp_p = [s1_B.index(x) for x in sp_img]
                    for swap_ab in [False, True]:
                        if not swap_ab:
                            valid_s1_perms.append(sp_p + [4, 5, 6, 7, 8, 9])
                        else:
                            valid_s1_perms.append(sp_p + [7, 8, 9, 4, 5, 6])

        def map_s1(p10, m):
            res = 0
            for i in range(10):
                if (m >> i) & 1: res |= 1 << p10[i]
            return res

        nb2, np2 = len(B2_s1), len(P2_s1)
        for sp_p, pg_p in h2_syms:
            # Check there exists a valid_s1_perm realizing (sp_p, pg_p) on B2_s1 and P2_s1!
            ok_sym = False
            for p10 in valid_s1_perms:
                if (all(map_s1(p10, B2_s1[i]) == B2_s1[sp_p[i]] for i in range(nb2))
                    and all(map_s1(p10, P2_s1[j]) == P2_s1[pg_p[j]] for j in range(np2))):
                    ok_sym = True
                    break
            assert ok_sym, f"Invalid h2 symmetry {(sp_p, pg_p)}"

        def h2_key(bp, p1, p2):
            best = (bp, (p1, p2) if p1 <= p2 else (p2, p1))
            for sp_p, pg_p in h2_syms:
                ns = apply_p(bp, sp_p, nb2)
                np1 = apply_p(p1, pg_p, np2); np2_v = apply_p(p2, pg_p, np2)
                cand = (ns, (np1, np2_v) if np1 <= np2_v else (np2_v, np1))
                if cand < best:
                    best = cand
            return ("h2", best[0], best[1])

        def s2_to_s1(bp, pp):
            m = 0
            for i in range(nb2):
                if (bp >> i) & 1: m |= B2_s1[i]
            for j in range(np2):
                if (pp >> j) & 1: m |= P2_s1[j]
            return m

    # Accumulate dual residual c = e_M - (A^T u + E^T v) and objective val = b^T u + f^T v
    c = defaultdict(F)
    c[("M",)] = F(1)
    val = F(0)

    # 1. Verify EVERY inequality row in dual_ub
    for item in cert["dual_ub"]:
        w = F(item["w"][0], item["w"][1])
        assert w < 0, f"Dual inequality weight must be negative, got {w}"
        tag = item["tag"]
        pos = [freeze(k) for k in item["pos"]]
        neg = [freeze(k) for k in item["neg"]]
        rhs = item["rhs"]
        kind = tag[0]

        if kind == "cap":
            i = tag[1]
            assert i != dealer and 0 <= i < 8
            exp_pos, exp_neg, exp_rhs = [g_key(1 << i)], [("M",)], 0
        elif kind == "g_submod":
            a, i, j = tag[1], tag[2], tag[3]
            assert (a & i) == 0 and (a & j) == 0 and i != j and i.bit_count() == 1 and j.bit_count() == 1
            exp_pos, exp_neg, exp_rhs = [g_key(a), g_key(a | i | j)], [g_key(a | i), g_key(a | j)], 0
        elif kind == "g_mono":
            i = tag[1]
            exp_pos, exp_neg, exp_rhs = [g_key(255 ^ (1 << i))], [g_key(255)], 0
        elif kind == "d1_mono":
            sp_m, pages_t, mv = tag[1], tag[2], tag[3]
            who, bit = mv
            ns, np = sp_m, list(pages_t)
            if who == 0: assert not ((ns >> bit) & 1); ns |= 1 << bit
            else: assert not ((np[who - 1] >> bit) & 1); np[who - 1] |= 1 << bit
            exp_pos, exp_neg, exp_rhs = [d1_key(sp_m, pages_t)], [d1_key(ns, np)], 0
        elif kind == "d1_submod":
            sp_m, pages_t, m1, m2 = tag[1], tag[2], tag[3], tag[4]
            assert m1 != m2
            def st_d1(mvs):
                ns, np = sp_m, list(pages_t)
                for who, bit in mvs:
                    if who == 0: assert not ((ns >> bit) & 1); ns |= 1 << bit
                    else: assert not ((np[who - 1] >> bit) & 1); np[who - 1] |= 1 << bit
                return d1_key(ns, np)
            exp_pos = [d1_key(sp_m, pages_t), st_d1([m1, m2])]
            exp_neg = [st_d1([m1]), st_d1([m2])]
            exp_rhs = 0
        elif kind == "h1_mono":
            cm, bit = tag[1], tag[2]
            assert (cm & bit) == 0 and bit.bit_count() == 1
            exp_pos, exp_neg, exp_rhs = [h1_key(cm)], [h1_key(cm | bit)], 0
        elif kind == "h1_submod":
            cm, i, j = tag[1], tag[2], tag[3]
            assert (cm & i) == 0 and (cm & j) == 0 and i != j and i.bit_count() == 1 and j.bit_count() == 1
            exp_pos, exp_neg, exp_rhs = [h1_key(cm), h1_key(cm | i | j)], [h1_key(cm | i), h1_key(cm | j)], 0
        elif kind == "h2_mono":
            bp, p1, p2, mv = tag[1], tag[2], tag[3], tag[4]
            who, bit = mv
            ns, q1, q2 = bp, p1, p2
            if who == 0: assert not ((ns >> bit) & 1); ns |= 1 << bit
            elif who == 1: assert not ((q1 >> bit) & 1); q1 |= 1 << bit
            else: assert not ((q2 >> bit) & 1); q2 |= 1 << bit
            exp_pos, exp_neg, exp_rhs = [h2_key(bp, p1, p2)], [h2_key(ns, q1, q2)], 0
        elif kind == "h2_submod":
            bp, p1, p2, m1, m2 = tag[1], tag[2], tag[3], tag[4], tag[5]
            assert m1 != m2
            def st_h2(mvs):
                ns, q1, q2 = bp, p1, p2
                for who, bit in mvs:
                    if who == 0: assert not ((ns >> bit) & 1); ns |= 1 << bit
                    elif who == 1: assert not ((q1 >> bit) & 1); q1 |= 1 << bit
                    else: assert not ((q2 >> bit) & 1); q2 |= 1 << bit
                return h2_key(ns, q1, q2)
            exp_pos = [h2_key(bp, p1, p2), st_h2([m1, m2])]
            exp_neg = [st_h2([m1]), st_h2([m2])]
            exp_rhs = 0
        else:
            raise AssertionError(f"Unknown ub tag {kind}")

        assert sorted(pos) == sorted(exp_pos), f"UB pos mismatch on {tag}: {pos} vs {exp_pos}"
        assert sorted(neg) == sorted(exp_neg), f"UB neg mismatch on {tag}: {neg} vs {exp_neg}"
        assert rhs == exp_rhs
        val += w * rhs
        for k in pos: c[k] -= w
        for k in neg: c[k] += w

    # 2. Verify EVERY equality row in dual_eq
    d_bit = 1 << dealer
    for item in cert["dual_eq"]:
        w = F(item["w"][0], item["w"][1])
        tag = item["tag"]
        pos = [freeze(k) for k in item["pos"]]
        neg = [freeze(k) for k in item["neg"]]
        rhs = item["rhs"]
        kind = tag[0]

        if kind == "empty":
            exp_pos, exp_neg, exp_rhs = [g_key(0)], [], 0
        elif kind == "secret":
            x = tag[1]
            assert (x & d_bit) == 0 and 0 <= x < 256
            exp_pos, exp_neg, exp_rhs = [g_key(x | d_bit)], [g_key(x)], vamos_rank(x | d_bit) - vamos_rank(x)
        elif kind == "d1_marg":
            sp_m, pages_t = tag[1], tag[2]
            nz = [x for x in pages_t if x != 0]
            assert len(nz) <= 1
            exp_pos, exp_neg, exp_rhs = [d1_key(sp_m, pages_t)], [g_key(d1_to_g(sp_m, nz[0] if nz else 0))], 0
        elif kind == "d1_ci":
            sp_m, pages_t = tag[1], tag[2]
            all_sp = (1 << len(d1_spine)) - 1
            nz = [x for x in pages_t if x != 0]
            assert sp_m == all_sp and len(nz) >= 2
            exp_pos = [d1_key(sp_m, pages_t)] + [g_key(sum(d1_spine))] * (len(nz) - 1)
            exp_neg = [g_key(d1_to_g(all_sp, pm)) for pm in nz]
            exp_rhs = 0
        elif kind == "h1_marg":
            cm = tag[1]
            bp = cm & 15; pa = (cm >> 4) & 7; pb = (cm >> 7) & 7
            assert pa == 0
            exp_pos, exp_neg, exp_rhs = [h1_key(cm)], [g_key(s1_to_g(bp, pb))], 0
        elif kind == "h1_ci":
            cm = tag[1]
            bp = cm & 15; pa = (cm >> 4) & 7; pb = (cm >> 7) & 7
            assert bp == 15 and pa != 0 and pb != 0
            exp_pos = [h1_key(cm), g_key(sum(s1_B))]
            exp_neg = [g_key(s1_to_g(15, pa)), g_key(s1_to_g(15, pb))]
            exp_rhs = 0
        elif kind == "h2_marg":
            bp, p1, p2 = tag[1], tag[2], tag[3]
            assert p1 == 0
            exp_pos, exp_neg, exp_rhs = [h2_key(bp, p1, p2)], [h1_key(s2_to_s1(bp, p2))], 0
        elif kind == "h2_ci":
            bp, p1, p2 = tag[1], tag[2], tag[3]
            all_b2 = (1 << len(B2_s1)) - 1
            assert bp == all_b2 and p1 != 0 and p2 != 0
            exp_pos = [h2_key(bp, p1, p2), h1_key(sum(B2_s1))]
            exp_neg = [h1_key(s2_to_s1(all_b2, p1)), h1_key(s2_to_s1(all_b2, p2))]
            exp_rhs = 0
        else:
            raise AssertionError(f"Unknown eq tag {kind}")

        assert sorted(pos) == sorted(exp_pos), f"EQ pos mismatch on {tag}: {pos} vs {exp_pos}"
        assert sorted(neg) == sorted(exp_neg), f"EQ neg mismatch on {tag}: {neg} vs {exp_neg}"
        assert rhs == exp_rhs
        val += w * rhs
        for k in pos: c[k] -= w
        for k in neg: c[k] += w

    # 3. Check exact dual feasibility and exact objective!
    bad = [(k, v) for k, v in c.items() if v < 0]
    assert not bad, f"Dual infeasibility: {bad[:5]}"
    assert val == target, f"Objective mismatch: {val} != {target}"
    print(
        f"VERIFIED PURE-FRACTION: {cert_path.name} -> dealer={dealer}, "
        f"sigma >= {val} ({float(val):.10f}) | "
        f"ub_terms={len(cert['dual_ub'])}, eq_terms={len(cert['dual_eq'])}, "
        f"nonzero_slack_vars={sum(1 for v in c.values() if v > 0)}"
    )


if __name__ == "__main__":
    code_dir = Path(__file__).resolve().parent
    for fname in [
        "cert_2triple_54_47.json",
        "cert_2triple_404_351.json",
        "cert_3triple_42_37.json",
        "cert_3triple_67_59.json",
    ]:
        verify_certificate(code_dir / fname)
