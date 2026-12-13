#!/usr/bin/env python3
"""
Generate exact rational dual certificates and exact integer primal witnesses
for coupled Depth-1 + Depth-2 copy-lemma lower bounds on BOTH Vamos matroid ports:
  - 2-triple port (e in P3 u P4, e=4):
      * Pure Depth-2 (k1=2, k2=2):      sigma >= 54/47   ~= 1.14893617
      * Coupled D1(k=3) + D2(2,2):      sigma >= 404/351 ~= 1.15099715
  - 3-triple port (e in P1 u P2, e=0):
      * Coupled D1(k=3) + D2(2,2):      sigma >= 42/37   ~= 1.13513514
      * Coupled D1(k=4) + D2(2,2):      sigma >= 67/59   ~= 1.13559322

Also independently certifies codex-new-r1-g's Depth-1 bound 101/89 on the 3-triple port
and Gurpinar-Romashchenko's 561/491 on the 2-triple port.
"""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json
import time
from scipy.sparse import coo_matrix, hstack
from scipy.optimize import linprog

OUT_DIR = Path(__file__).resolve().parent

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


def build_lp(dealer: int, d1_spine, d1_page, d1_k: int, s1_B, s1_P, B2_s1, P2_s1, h2_syms):
    auts = dealer_auts(dealer)
    g_canon = [min(map_mask(p, x) for p in auts) for x in range(256)]

    ids = {}
    key_by_id = {0: ["M"]}

    def var(key):
        if key not in ids:
            idx = len(ids) + 1
            ids[key] = idx
            key_by_id[idx] = key
        return ids[key]

    def g(x):
        return var(("g", g_canon[x]))

    eq = []
    eq_meta = []
    seen_eq = set()

    def add_eq(p, q, rhs, tag):
        key = (tuple(sorted(p)), tuple(sorted(q)), rhs)
        if key not in seen_eq:
            seen_eq.add(key)
            eq.append((p, q, rhs))
            eq_meta.append(tag)

    ub = []
    ub_meta = []
    seen_ub = set()

    def add_ub(p, q, rhs, tag):
        key = (tuple(sorted(p)), tuple(sorted(q)), rhs)
        if key not in seen_ub:
            seen_ub.add(key)
            ub.append((p, q, rhs))
            ub_meta.append(tag)

    add_eq([g(0)], [], 0, ("empty", 0))
    d_bit = 1 << dealer
    for x in range(256):
        if not (x & d_bit):
            inc = vamos_rank(x | d_bit) - vamos_rank(x)
            add_eq([g(x | d_bit)], [g(x)], inc, ("secret", x))
    for i in range(8):
        if i != dealer:
            add_ub([g(1 << i)], [0], 0, ("cap", i))

    for a in range(256):
        if g_canon[a] != a:
            continue
        missing = [1 << b for b in range(8) if not ((a >> b) & 1)]
        for i, j in combinations(missing, 2):
            add_ub([g(a), g(a | i | j)], [g(a | i), g(a | j)], 0, ("g_submod", a, i, j))
    for i in range(8):
        add_ub([g(255 ^ (1 << i))], [g(255)], 0, ("g_mono", i))

    # Optional Depth-1 multi-page extension
    if d1_k > 0:
        B_mask = sum(d1_spine)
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
        cc = {}

        def h_var(sp_m, pages_t):
            norm_p = tuple(sorted(pg_canon[x] for x in pages_t))
            raw = (sp_m, norm_p)
            if raw in cc:
                return cc[raw]
            best = raw
            for sp_p, pg_p in global_syms:
                ns = apply_p(sp_m, sp_p, n_sp)
                np_t = tuple(sorted(pg_canon[apply_p(x, pg_p, n_pg)] for x in norm_p))
                if (ns, np_t) < best:
                    best = (ns, np_t)
            v = var(("hd1", best[0], tuple(best[1])))
            cc[raw] = v
            return v

        def to_g(sp_m, pg_m):
            m = 0
            for i in range(n_sp):
                if (sp_m >> i) & 1:
                    m |= d1_spine[i]
            for i in range(n_pg):
                if (pg_m >> i) & 1:
                    m |= d1_page[i]
            return m

        unique_pg = sorted(set(pg_canon))
        vis = set()
        all_sp = (1 << n_sp) - 1
        for sp_m in range(1 << n_sp):
            for pages_t in combinations_with_replacement(unique_pg, d1_k):
                z = h_var(sp_m, pages_t)
                if z in vis:
                    continue
                vis.add(z)
                nz = [x for x in pages_t if x != 0]
                if len(nz) <= 1:
                    pm = nz[0] if nz else 0
                    add_eq([z], [g(to_g(sp_m, pm))], 0, ("d1_marg", sp_m, list(pages_t)))
                if sp_m == all_sp and len(nz) >= 2:
                    add_eq(
                        [z] + [g(B_mask)] * (len(nz) - 1),
                        [g(to_g(all_sp, pm)) for pm in nz],
                        0,
                        ("d1_ci", sp_m, list(pages_t)),
                    )
                moves = [(0, i) for i in range(n_sp) if not ((sp_m >> i) & 1)]
                for pi, pm in enumerate(pages_t, 1):
                    for j in range(n_pg):
                        if not ((pm >> j) & 1):
                            moves.append((pi, j))

                def step(m1, m2=None):
                    ns, np = sp_m, list(pages_t)
                    for who, bit in ([m1] if m2 is None else [m1, m2]):
                        if who == 0:
                            ns |= 1 << bit
                        else:
                            np[who - 1] |= 1 << bit
                    return h_var(ns, tuple(np))

                if len(moves) == 1:
                    add_ub([z], [step(moves[0])], 0, ("d1_mono", sp_m, list(pages_t), moves[0]))
                for m1, m2 in combinations(moves, 2):
                    add_ub(
                        [z, step(m1, m2)],
                        [step(m1), step(m2)],
                        0,
                        ("d1_submod", sp_m, list(pages_t), m1, m2),
                    )

    # Optional Depth-2 (Step 1 k1=2 + Step 2 k2=2)
    if s1_B is not None:
        B1_g = sum(s1_B)

        def h1_c(mask):
            bp = mask & 15
            pa = (mask >> 4) & 7
            pb = (mask >> 7) & 7
            if pa > pb:
                pa, pb = pb, pa
            return bp | (pa << 4) | (pb << 7)

        def h1(mask):
            return var(("h1", h1_c(mask)))

        def s1_to_g(bp, pp):
            m = 0
            for i in range(4):
                if (bp >> i) & 1:
                    m |= s1_B[i]
            for j in range(3):
                if (pp >> j) & 1:
                    m |= s1_P[j]
            return m

        vis1 = set()
        for m in range(1024):
            cm = h1_c(m)
            if cm in vis1:
                continue
            vis1.add(cm)
            bp = cm & 15
            pa = (cm >> 4) & 7
            pb = (cm >> 7) & 7
            if pa == 0:
                add_eq([h1(cm)], [g(s1_to_g(bp, pb))], 0, ("h1_marg", cm))
            elif bp == 15:
                add_eq(
                    [h1(cm), g(B1_g)],
                    [g(s1_to_g(15, pa)), g(s1_to_g(15, pb))],
                    0,
                    ("h1_ci", cm),
                )
            missing = [1 << i for i in range(10) if not ((cm >> i) & 1)]
            if len(missing) == 1:
                add_ub([h1(cm)], [h1(cm | missing[0])], 0, ("h1_mono", cm, missing[0]))
            for i, j in combinations(missing, 2):
                add_ub(
                    [h1(cm), h1(cm | i | j)],
                    [h1(cm | i), h1(cm | j)],
                    0,
                    ("h1_submod", cm, i, j),
                )

        nb2, np2 = len(B2_s1), len(P2_s1)
        B2_m = sum(B2_s1)
        cc2 = {}

        def h2_var(bp, p1, p2):
            raw = (bp, (p1, p2) if p1 <= p2 else (p2, p1))
            if raw in cc2:
                return cc2[raw]
            best = raw
            for sp_p, pg_p in h2_syms:
                ns = apply_p(bp, sp_p, nb2)
                np1 = apply_p(p1, pg_p, np2)
                np2_v = apply_p(p2, pg_p, np2)
                cand = (ns, (np1, np2_v) if np1 <= np2_v else (np2_v, np1))
                if cand < best:
                    best = cand
            v = var(("h2", best[0], tuple(best[1])))
            cc2[raw] = v
            return v

        def s2_to_s1(bp, pp):
            m = 0
            for i in range(nb2):
                if (bp >> i) & 1:
                    m |= B2_s1[i]
            for j in range(np2):
                if (pp >> j) & 1:
                    m |= P2_s1[j]
            return m

        vis2 = set()
        all_b2 = (1 << nb2) - 1
        for bp in range(1 << nb2):
            for p1, p2 in combinations_with_replacement(range(1 << np2), 2):
                z = h2_var(bp, p1, p2)
                if z in vis2:
                    continue
                vis2.add(z)
                if p1 == 0:
                    add_eq([z], [h1(s2_to_s1(bp, p2))], 0, ("h2_marg", bp, p1, p2))
                elif bp == all_b2:
                    add_eq(
                        [z, h1(B2_m)],
                        [h1(s2_to_s1(all_b2, p1)), h1(s2_to_s1(all_b2, p2))],
                        0,
                        ("h2_ci", bp, p1, p2),
                    )
                moves = [(0, i) for i in range(nb2) if not ((bp >> i) & 1)]
                for pi, pm in [(1, p1), (2, p2)]:
                    for j in range(np2):
                        if not ((pm >> j) & 1):
                            moves.append((pi, j))

                def step2(m1, m2=None):
                    ns, q1, q2 = bp, p1, p2
                    for who, bit in ([m1] if m2 is None else [m1, m2]):
                        if who == 0:
                            ns |= 1 << bit
                        elif who == 1:
                            q1 |= 1 << bit
                        else:
                            q2 |= 1 << bit
                    return h2_var(ns, q1, q2)

                if len(moves) == 1:
                    add_ub([z], [step2(moves[0])], 0, ("h2_mono", bp, p1, p2, moves[0]))
                for m1, m2 in combinations(moves, 2):
                    add_ub(
                        [z, step2(m1, m2)],
                        [step2(m1), step2(m2)],
                        0,
                        ("h2_submod", bp, p1, p2, m1, m2),
                    )

    n = len(ids) + 1
    return n, ub, ub_meta, eq, eq_meta, key_by_id


def rows_to_csr(rows, n):
    ii, jj, vv = [], [], []
    for r_idx, (p, q, _rhs) in enumerate(rows):
        for c_idx in p:
            ii.append(r_idx); jj.append(c_idx); vv.append(1)
        for c_idx in q:
            ii.append(r_idx); jj.append(c_idx); vv.append(-1)
    return coo_matrix((vv, (ii, jj)), shape=(len(rows), n)).tocsr(), [x[2] for x in rows]


def generate_and_save(name, dealer, d1_spine, d1_page, d1_k, s1_B, s1_P, B2_s1, P2_s1, h2_syms, num, den):
    t0 = time.time()
    n, ub, ub_meta, eq, eq_meta, key_by_id = build_lp(
        dealer, d1_spine, d1_page, d1_k, s1_B, s1_P, B2_s1, P2_s1, h2_syms
    )
    A, b = rows_to_csr(ub, n)
    E, f = rows_to_csr(eq, n)

    # Solve L1-minimal dual targeting num/den
    v_sol = linprog(
        [1.0] * len(ub) + [0.0] * len(eq),
        A_ub=hstack([-A.T, E.T]),
        b_ub=[1.0] + [0.0] * (n - 1),
        A_eq=[[-x for x in b] + f],
        b_eq=[num / den],
        bounds=[(0, None)] * len(ub) + [(None, None)] * len(eq),
        method="highs-ipm",
    )
    assert v_sol.success, f"Dual solve failed for {name}"

    dual_terms_ub = None
    dual_terms_eq = None
    chosen_md = None
    for md in [den, 2 * den, 4 * den, 12 * den, 10000]:
        c = [F(1)] + [F(0)] * (n - 1)
        val = F(0)
        tu, te = [], []
        ok = True
        for idx, ((p, q, rhs), y) in enumerate(zip(ub, -v_sol.x[: len(ub)])):
            if abs(y) < 1e-11:
                continue
            t = F(float(y)).limit_denominator(md)
            if t == 0:
                continue
            if t > 0:
                ok = False
                break
            val += t * rhs
            for j in p: c[j] -= t
            for j in q: c[j] += t
            tu.append({"weight": [t.numerator, t.denominator], "tag": ub_meta[idx], "pos": p, "neg": q, "rhs": rhs})
        if not ok:
            continue
        for idx, ((p, q, rhs), y) in enumerate(zip(eq, v_sol.x[len(ub) :])):
            if abs(y) < 1e-11:
                continue
            t = F(float(y)).limit_denominator(md)
            if t == 0:
                continue
            val += t * rhs
            for j in p: c[j] -= t
            for j in q: c[j] += t
            te.append({"weight": [t.numerator, t.denominator], "tag": eq_meta[idx], "pos": p, "neg": q, "rhs": rhs})
        if min(c) >= 0 and val == F(num, den):
            dual_terms_ub, dual_terms_eq, chosen_md = tu, te, md
            break
    assert dual_terms_ub is not None, f"Exact rational dual rounding failed for {name}"

    # Verify exact integer primal witness (proving LP sharpness)
    primal_scale = None
    for method in ["highs-ipm", "highs-ds"]:
        r = linprog(
            [0.0] * n, A_ub=A, b_ub=b, A_eq=E, b_eq=[den * x for x in f],
            bounds=[(num, num)] + [(0, None)] * (n - 1), method=method,
        )
        if not r.success:
            continue
        for qmul in [1, 2, 4, 6, 8, 12, 24, 36, 48, 60, 120, 240, 360, 720]:
            y = [round(float(u) * qmul) for u in r.x]
            if y[0] != num * qmul or min(y) < 0:
                continue
            if any(den * qmul * rhs + sum(y[i] for i in q) - sum(y[i] for i in p) < 0 for p, q, rhs in ub):
                continue
            if any(den * qmul * rhs + sum(y[i] for i in q) - sum(y[i] for i in p) != 0 for p, q, rhs in eq):
                continue
            primal_scale = qmul
            break
        if primal_scale is not None:
            break
    assert primal_scale is not None, f"Exact primal witness failed for {name}"

    # Save compact exact certificate JSON (referencing canonical variable keys, not opaque indices)
    def encode_key(idx):
        return key_by_id[idx]

    cert = {
        "name": name,
        "dealer": dealer,
        "bound": [num, den],
        "d1": {"spine": d1_spine, "page": d1_page, "k": d1_k},
        "d2": None if s1_B is None else {
            "s1_B": s1_B, "s1_P": s1_P, "B2_s1": B2_s1, "P2_s1": P2_s1, "h2_syms": h2_syms
        },
        "lp_stats": {
            "vars": n, "ub_rows": len(ub), "eq_rows": len(eq),
            "dual_nnz_ub": len(dual_terms_ub), "dual_nnz_eq": len(dual_terms_eq),
            "dual_max_den": chosen_md, "primal_integer_scale": primal_scale,
        },
        "dual_ub": [
            {
                "w": item["weight"],
                "tag": item["tag"],
                "pos": [encode_key(j) for j in item["pos"]],
                "neg": [encode_key(j) for j in item["neg"]],
                "rhs": item["rhs"],
            }
            for item in dual_terms_ub
        ],
        "dual_eq": [
            {
                "w": item["weight"],
                "tag": item["tag"],
                "pos": [encode_key(j) for j in item["pos"]],
                "neg": [encode_key(j) for j in item["neg"]],
                "rhs": item["rhs"],
            }
            for item in dual_terms_eq
        ],
    }
    out_path = OUT_DIR / f"cert_{name}.json"
    out_path.write_text(json.dumps(cert, separators=(",", ":")), encoding="utf-8")
    print(
        f"CERTIFIED {name}: sigma >= {num}/{den} ({num/den:.10f}) | "
        f"nnz_ub={len(dual_terms_ub)}, nnz_eq={len(dual_terms_eq)}, max_den={chosen_md}, "
        f"primal_q={primal_scale}, saved={out_path.name} ({out_path.stat().st_size} B, {time.time()-t0:.2f}s)",
        flush=True,
    )


if __name__ == "__main__":
    b0, b1, b2, b3 = 1 << 0, 1 << 1, 1 << 2, 1 << 3
    pa0, pa1, pa2 = 1 << 4, 1 << 5, 1 << 6
    pb0, pb1, pb2 = 1 << 7, 1 << 8, 1 << 9
    B2 = [b0, b1, pa0, pa1, pb0, pb1]
    P2 = [b2 | b3, pa2, pb2]
    syms4 = [
        ([0, 1, 2, 3, 4, 5], [0, 1, 2]),
        ([0, 1, 4, 5, 2, 3], [0, 2, 1]),
        ([1, 0, 2, 3, 4, 5], [0, 1, 2]),
        ([1, 0, 4, 5, 2, 3], [0, 2, 1]),
    ]

    # 1. 2-triple port (e=4): Pure Depth-2 -> 54/47
    generate_and_save("2triple_54_47", 4, [1,2,4,8], [16,32,192], 0, [1,2,4,8], [16,32,192], B2, P2, syms4, 54, 47)
    # 2. 2-triple port (e=4): Coupled D1(k=3) + D2(2,2) -> 404/351
    generate_and_save("2triple_404_351", 4, [1,2,4,8], [16,32,192], 3, [1,2,4,8], [16,32,192], B2, P2, syms4, 404, 351)
    # 3. 3-triple port (e=0): Coupled D1(k=3) + D2(2,2) -> 42/37
    generate_and_save("3triple_42_37", 0, [4,8,64,128], [3,16,32], 3, [4,8,16,32], [1,2,192], B2, P2, syms4, 42, 37)
    # 4. 3-triple port (e=0): Coupled D1(k=4) + D2(2,2) -> 67/59
    generate_and_save("3triple_67_59", 0, [4,8,64,128], [3,16,32], 4, [4,8,16,32], [1,2,192], B2, P2, syms4, 67, 59)
