"""Extract sparse exact rational Shannon converse certificates from FastCachingLP
and export in the format verified by verify_cert.py.

Usage:
    python3 certify_fast.py N K t out.json d1 d2 ...
    where each demand is comma-separated 1-based file indices, e.g.
    python3 certify_fast.py 11 6 2 certs/N11K6_t2.json 1,1,2,3,4,5 1,1,1,6,7,8 1,1,1,9,10,11
"""
import argparse
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

from fast_lp import FastCachingLP


def simplest_fraction_in(lo, hi):
    """Find the fraction with smallest denominator in the open interval (lo, hi)."""
    assert lo < hi, (lo, hi)
    for d in range(1, 10000):
        # smallest integer n with n/d > lo
        n = int(np.floor(lo * d)) + 1
        if n / d < hi:
            return Fr(n, d)
    return Fr((lo + hi) / 2).limit_denominator(10000)


def exact_repair_sparse(A_ub, b_ub, A_eq, b_eq, ub_labels, y_num, z_num, w_num,
                        a_fix, b_fix, tol=1e-9):
    """Exact rational dual repair on the sparse numerical support using
    exact Fraction Gaussian elimination (sparse-friendly pivot selection).
    """
    nI, nv = A_ub.shape
    nE = A_eq.shape[0]
    Sy = [i for i in range(nI) if y_num[i] > tol]
    Sw = [c for c in range(nv - 1) if w_num[c] > tol]

    Acsr = A_ub.tocsr()
    Aeq_csr = A_eq.tocsr()
    cols = []  # (kind, idx, num_val, col_dict)
    for i in Sy:
        row = Acsr.getrow(i)
        col = {int(c): -Fr(int(round(v))) for c, v in zip(row.indices, row.data)}
        cols.append(("y", i, float(y_num[i]), col))
    for t in range(nE):
        row = Aeq_csr.getrow(t)
        col = {int(c): Fr(int(round(v))) for c, v in zip(row.indices, row.data)}
        cols.append(("z", t, float(z_num[t]), col))
    for c in Sw:
        cols.append(("w", c, float(w_num[c]), {c: Fr(1)}))

    # Only keep rows that actually appear in at least one column (plus R row and a,b rows)
    active_rows = set()
    for _, _, _, col in cols:
        active_rows.update(col.keys())
    active_rows.add(nv - 1)
    row_list = sorted(active_rows)
    row_to_idx = {r: idx for idx, r in enumerate(row_list)}
    nR_base = len(row_list)
    nR = nR_base + 2  # +2 for cache_sum = a_fix and b_eq . z = b_fix
    ncol = len(cols)

    # Sparse dict-of-dicts RREF (much faster when nR ~ 1000 and sparse!)
    rows = [{} for _ in range(nR)]
    for j, (kind, idx, _, col) in enumerate(cols):
        for r, v in col.items():
            ri = row_to_idx[r]
            rows[ri][j] = rows[ri].get(j, Fr(0)) + v
            if rows[ri][j] == 0:
                del rows[ri][j]
        if kind == "y" and ub_labels[idx][0] == "cache":
            rows[nR_base][j] = Fr(1)
        if kind == "z":
            rows[nR_base + 1][j] = Fr(int(round(b_eq[idx])))

    rhs = [Fr(0)] * nR
    rhs[row_to_idx[nv - 1]] = Fr(1)
    rhs[nR_base] = Fr(a_fix)
    rhs[nR_base + 1] = Fr(b_fix)

    # Gaussian elimination with minimum-fill row pivot selection
    piv_cols = []
    piv_rows = []
    used_rows = set()
    # Map col -> set of unused rows containing col
    col_rows = [set() for _ in range(ncol)]
    for ri in range(nR):
        for j in rows[ri]:
            col_rows[j].add(ri)

    for j in range(ncol):
        cands = [ri for ri in col_rows[j] if ri not in used_rows]
        if not cands:
            continue
        # Pick sparsest candidate row
        p = min(cands, key=lambda ri: len(rows[ri]))
        used_rows.add(p)
        piv_cols.append(j)
        piv_rows.append(p)
        pv = rows[p][j]
        inv = Fr(1) / pv
        if inv != 1:
            for k in list(rows[p].keys()):
                rows[p][k] *= inv
            rhs[p] *= inv
        prow = rows[p]
        prhs = rhs[p]
        # Eliminate column j from ALL other rows
        targets = [ri for ri in list(col_rows[j]) if ri != p]
        for ri in targets:
            f = rows[ri][j]
            rrow = rows[ri]
            for k, val in prow.items():
                nv_ = rrow.get(k, Fr(0)) - f * val
                if nv_ == 0:
                    if k in rrow:
                        del rrow[k]
                        col_rows[k].discard(ri)
                else:
                    if k not in rrow:
                        col_rows[k].add(ri)
                    rrow[k] = nv_
            rhs[ri] -= f * prhs

    # Check consistency on remaining unused rows
    for ri in range(nR):
        if ri not in used_rows:
            assert not rows[ri], f"Nonzero row left: {rows[ri]}"
            assert rhs[ri] == 0, f"Inconsistent stationarity rhs={rhs[ri]}"

    piv_set = set(piv_cols)
    free_cols = [j for j in range(ncol) if j not in piv_set]
    val = [Fr(0)] * ncol
    for j in free_cols:
        q = Fr(cols[j][2]).limit_denominator(10 ** 4)
        if cols[j][0] != "z" and abs(q) < Fr(1, 10 ** 8):
            q = Fr(0)
        val[j] = q
    for p, j in zip(piv_rows, piv_cols):
        s = rhs[p]
        for k, coef in rows[p].items():
            if k != j:
                s -= coef * val[k]
        val[j] = s

    yq = [Fr(0)] * nI
    zq = [Fr(0)] * nE
    wq = [Fr(0)] * (nv - 1)
    for (kind, idx, _, _), v in zip(cols, val):
        if kind == "y":
            assert v >= 0, f"Negative repaired y[{idx}] = {v} (num={y_num[idx]})"
            yq[idx] = v
        elif kind == "z":
            zq[idx] = v
        else:
            assert v >= 0, f"Negative repaired w[{idx}] = {v}"
            wq[idx] = v
    return yq, zq, wq


def mask_to_names(N, K, bm, U, W_mask):
    out = []
    for f in range(N):
        if (W_mask >> f) & 1:
            out.append(f"W{f+1}")
    for k in range(K):
        if (U >> k) & 1:
            out.append(f"Z{k+1}")
    j = 0
    b = bm
    while b:
        if b & 1:
            out.append(f"X{j}")
        b >>= 1
        j += 1
    return out


def item_to_name(spec):
    kind, idx = spec
    if kind == "W":
        return f"W{idx+1}"
    if kind == "Z":
        return f"Z{idx+1}"
    if kind == "X":
        return f"X{idx}"
    raise ValueError(spec)


def class_key_to_names(N, K, key, free_of_B):
    if key[0] == "full":
        return [f"W{i+1}" for i in range(N)]
    if key[0] == "WZ":
        nf, nu = key[1], key[2]
        return [f"W{i+1}" for i in range(nf)] + [f"Z{k+1}" for k in range(nu)]
    if key[0] == "B":
        bm, U, W_act, r = key[1]
        W_mask = W_act
        free_list = free_of_B[bm]
        for idx in range(r):
            W_mask |= (1 << free_list[idx])
        return mask_to_names(N, K, bm, U, W_mask)
    raise ValueError(key)


def certify_corner(N, K, t, D, out_path, rounds=6, fixed_a=None, max_B=None):
    M = Fr(t * N, K)
    target = Fr(K - t, t + 1)
    t0 = time.time()
    L = FastCachingLP(N, K, D, max_B=max_B, verbose=True)
    ipm_fast = {"run_crossover": "off"}
    v, res = L.solve(float(M), method="highs-ipm", options=ipm_fast)
    print(f"LP at M={M}: R >= {v:.10f} (target {float(target):.10f}, gap={float(target)-v:.2e})", flush=True)
    assert abs(v - float(target)) < 1e-6, f"Did not reach target: {v} vs {float(target)}"

    # Determine subdifferential interval [a_lo, a_hi] for cleanest possible rational slope a!
    if fixed_a is not None:
        a = Fr(fixed_a)
    else:
        eps = 1e-2
        v_lo, _ = L.solve(float(M) - eps, method="highs-ipm", options=ipm_fast)
        v_hi, _ = L.solve(float(M) + eps, method="highs-ipm", options=ipm_fast)
        a_hi = (v_lo - v) / eps
        a_lo = (v - v_hi) / eps
        print(f"Subdifferential slope interval: [{a_lo:.6f}, {a_hi:.6f}]", flush=True)
        # Re-solve at M to restore matrices
        if a_hi - a_lo > 1e-4:
            margin = 0.05 * (a_hi - a_lo)
            a = simplest_fraction_in(a_lo + margin, a_hi - margin)
        else:
            v, res = L.solve(float(M), method="highs-ipm")
            slope = -sum(
                x for x, y in zip(res.ineqlin.marginals, L.ub_labels) if y[0] == "cache"
            )
            a = Fr(slope).limit_denominator(10000)

    b = target + a * M
    print(f"Chosen exact supporting line: R + ({a}) M >= {b}", flush=True)

    # Iteratively reweighted L1 dual sparsification
    A = L.A_ub.tocsr()
    lab = L.ub_labels
    nI, nv = A.shape
    nE = L.A_eq.shape[0]
    is_cache = np.array([l[0] == "cache" for l in lab])
    is_elem = np.array([l[0] == "elem" for l in lab])

    blocks = sp.hstack([
        -A.T,
        L.A_eq.T.tocsc(),
        sp.vstack([sp.identity(nv - 1, format="csc"), sp.csc_matrix((1, nv - 1))]),
    ]).tocsr()
    rhs = np.zeros(nv); rhs[-1] = 1.0
    row_a = sp.csr_matrix(np.concatenate([is_cache.astype(float), np.zeros(nE), np.zeros(nv - 1)]))
    row_b = sp.csr_matrix(np.concatenate([np.zeros(nI), L.b_eq, np.zeros(nv - 1)]))
    Aeq = sp.vstack([blocks, row_a, row_b]).tocsr()
    beq = np.concatenate([rhs, [float(a), float(b)]])
    bounds = [(0, None)] * nI + [(None, None)] * nE + [(0, None)] * (nv - 1)
    wts = np.concatenate([is_elem.astype(float), np.zeros(nE), np.ones(nv - 1)])

    best = None
    for it in range(rounds):
        ts = time.time()
        r_sp = linprog(wts, A_eq=Aeq, b_eq=beq, bounds=bounds, method="highs-ipm")
        if r_sp.status != 0:
            r_sp = linprog(wts, A_eq=Aeq, b_eq=beq, bounds=bounds, method="highs")
        assert r_sp.status == 0, f"Sparsify iter {it} failed: {r_sp.message}"
        x = r_sp.x
        supp = int(((x[:nI] > 1e-9) & is_elem).sum())
        tot_w = float(x[:nI][is_elem].sum())
        print(f"  [sparsify it={it}] elem_supp={supp} total_w={tot_w:.4f} ({time.time()-ts:.1f}s)", flush=True)
        if best is None or supp < best[0]:
            best = (supp, x.copy())
        wts = np.concatenate([
            is_elem / (x[:nI] + 1e-3),
            np.zeros(nE),
            np.ones(nv - 1) / (x[nI + nE:] + 1e-3),
        ])

    x = best[1]
    print(f"Running exact rational repair on support of size {best[0]}...", flush=True)
    ts = time.time()
    yq, zq, wq = exact_repair_sparse(
        A, L.b_ub, L.A_eq, L.b_eq, lab,
        x[:nI], x[nI:nI + nE], x[nI + nE:], a, b, tol=1e-9
    )
    print(f"Exact rational repair SUCCEEDED in {time.time()-ts:.2f}s!", flush=True)

    # Map rate_cls -> concrete demand index j
    cls_to_dem_idx = {}
    for j in range(len(D)):
        cx = L.canonical_id(1 << j, 0, 0, 0)
        cls_to_dem_idx.setdefault(cx, j)

    cert = {
        "N": N,
        "K": K,
        "demands": [[x + 1 for x in d] for d in D],
        "claim": {
            "R_coeff": "1",
            "M_coeff": str(a),
            "rhs": str(b),
            "check_M": str(M),
            "check_R": str(target),
        },
        "elemental": [],
        "nonneg": [],
        "cache": [],
        "rate": [],
        "file_entropy": [],
    }

    for i, vq in enumerate(yq):
        if not vq:
            continue
        kind = lab[i]
        if kind[0] == "elem":
            meta = L.ineq_meta[kind[1]]
            if meta[0] == "I":
                _, sp_i, sp_j, (bm, U, W_mask) = meta
                cert["elemental"].append({
                    "type": "I(i;j|K)",
                    "i": item_to_name(sp_i),
                    "j": item_to_name(sp_j),
                    "K": mask_to_names(N, K, bm, U, W_mask),
                    "weight": str(vq),
                })
            elif meta[0] == "H":
                _, sp_i, (bm, U, W_mask) = meta
                cert["elemental"].append({
                    "type": "H(i|rest)",
                    "i": item_to_name(sp_i),
                    "rest": mask_to_names(N, K, bm, U, W_mask),
                    "weight": str(vq),
                })
            elif meta[0] == "Hsub":
                _, _, (bm, U, W_mask) = meta
                cert["elemental"].append({
                    "type": "H(V)-H(S)",
                    "S": mask_to_names(N, K, bm, U, W_mask),
                    "weight": str(vq),
                })
            else:
                raise ValueError(meta)
        elif kind[0] == "cache":
            cert["cache"].append({"Z": f"Z{kind[1]+1}", "weight": str(vq)})
        elif kind[0] == "rate_cls":
            j_idx = cls_to_dem_idx[kind[1]]
            cert["rate"].append({"X": f"X{j_idx}", "weight": str(vq)})

    for c_id, vq in enumerate(wq):
        if vq:
            key = L.id_to_class_key[c_id]
            cert["nonneg"].append({
                "set": class_key_to_names(N, K, key, L.free_of_B),
                "weight": str(vq),
            })

    for t_idx, vq in enumerate(zq):
        if vq:
            _, f_cnt = L.eq_labels[t_idx]
            cert["file_entropy"].append({
                "set": [f"W{i+1}" for i in range(f_cnt)],
                "weight": str(vq),
            })

    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(cert, f, indent=1)
    print(f"Written {out_path}: elem={len(cert['elemental'])}, nonneg={len(cert['nonneg'])}, "
          f"cache={len(cert['cache'])}, rate={len(cert['rate'])}, file_eq={len(cert['file_entropy'])} "
          f"(total {time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("N", type=int)
    p.add_argument("K", type=int)
    p.add_argument("t", type=int)
    p.add_argument("out", type=Path)
    p.add_argument("demands", nargs="+")
    p.add_argument("--rounds", type=int, default=6)
    p.add_argument("--a", type=str, default=None)
    p.add_argument("--max-B", type=int, default=None)
    args = p.parse_args()
    D = [tuple(int(x) - 1 for x in d.split(",")) for d in args.demands]
    certify_corner(args.N, args.K, args.t, D, args.out, rounds=args.rounds,
                   fixed_a=args.a, max_B=args.max_B)
