"""Exact (rational) Farkas certificates for the integer Ingleton frontier lower bound.

For a tight integer point h = point(1, d) and a copy scheme (see integer_frontier_cuts.py), the
copy-lemma system is   A x = b(h)   (15 rows fixing x|_{4 vars} = h, plus copy equalities),
                       G x >= 0     (elemental Shannon inequalities on the n final variables).
A Farkas certificate is (y, z) with z >= 0 and  y^T A + z^T G = 0,  y^T b = 1.  Then every
feasible x gives 1 = y^T A x = -z^T G x <= 0, a contradiction, so h is NOT almost entropic.

Pipeline: a float LP (HiGHS) finds a vertex certificate; its support is re-solved EXACTLY in
fractions.Fraction (Gaussian elimination); the exact (y, z) is then re-checked from scratch.
Only the exact check matters for correctness; floats are used only to guess the support.

Usage:
  python3 exact_frontier_lb.py W          # certify every d with sum_s rk_s d_s == W (m = 1)
Writes exact certificates to certs_W<W>.json (y and z as numerator/denominator strings).
"""
import sys
import json
import time
from fractions import Fraction as Fr
from itertools import combinations, product
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix
from integer_frontier_core import point, RANKS, R, V
from integer_frontier_cuts import scheme_rows, subsets

# Copy schemes: the 12 ZY-type single steps, plus the iterated schemes found by the cutting
# plane run of the 2026-12-08 attempt, plus any extra schemes discovered below.
ZY = [[((a,), B)] for a in range(4) for B in combinations([x for x in range(4) if x != a], 2)]
CUTS_1208 = [
    [((1, 2), (0, 3)), ((1, 3), (0, 2, 5))],
    [((0,), (2, 3)), ((1, 2), (0, 3, 4)), ((1,), (0, 5))],
    [((2,), (1, 3)), ((0, 2), (1, 3, 4)), ((4,), (1, 2, 3))],
    [((0, 3), (1, 2)), ((3,), (1, 2, 4)), ((3, 6), (0, 2, 4))],
    [((0, 3), (1, 2)), ((2,), (1, 3))],
]


def system(h, scheme):
    """Return (nv, eq_rows, b, ineq_rows); rows are dicts var_index -> int coef, var = mask-1."""
    n, eqs, ineqs = scheme_rows(scheme)
    nv = (1 << n) - 1
    eq_rows, b = [], []
    for S in range(1, 16):
        eq_rows.append({S - 1: 1})
        b.append(Fr(h[S]))
    for d in eqs:
        row = {}
        for S, c in d.items():
            row[S - 1] = row.get(S - 1, 0) + int(c)
        row = {k: v for k, v in row.items() if v}
        if row:
            eq_rows.append(row)
            b.append(Fr(0))
    g_rows = [{S - 1: int(c) for S, c in d.items()} for d in ineqs]
    return nv, eq_rows, b, g_rows


def float_farkas(nv, eq_rows, b, g_rows):
    """min sum z  s.t.  y^T A + z^T G = 0, y^T b = 1, z >= 0. Returns (y, z) floats or None."""
    ne, ng = len(eq_rows), len(g_rows)
    M = lil_matrix((nv + 1, ne + ng))
    for e, row in enumerate(eq_rows):
        for k, v in row.items():
            M[k, e] += v
        M[nv, e] = float(b[e])
    for g, row in enumerate(g_rows):
        for k, v in row.items():
            M[k, ne + g] += v
    rhs = np.zeros(nv + 1)
    rhs[nv] = 1.0
    c = np.concatenate([np.zeros(ne), np.ones(ng)])
    bounds = [(None, None)] * ne + [(0, None)] * ng
    res = linprog(c, A_eq=csr_matrix(M), b_eq=rhs, bounds=bounds, method="highs-ds")
    if res.status != 0:
        return None
    return res.x[:ne], res.x[ne:]


def exact_solve(cols, rhs):
    """Solve sum_j u_j cols[j] = rhs exactly (cols: list of dict row->Fraction). Free vars = 0."""
    rows = sorted({r for col in cols for r in col} | set(rhs))
    ridx = {r: i for i, r in enumerate(rows)}
    m, n = len(rows), len(cols)
    A = [[Fr(0)] * (n + 1) for _ in range(m)]
    for j, col in enumerate(cols):
        for r, v in col.items():
            A[ridx[r]][j] = Fr(v)
    for r, v in rhs.items():
        A[ridx[r]][n] = Fr(v)
    piv_cols = []
    row = 0
    for j in range(n):
        p = next((i for i in range(row, m) if A[i][j] != 0), None)
        if p is None:
            continue
        A[row], A[p] = A[p], A[row]
        inv = 1 / A[row][j]
        A[row] = [x * inv for x in A[row]]
        for i in range(m):
            if i != row and A[i][j] != 0:
                f = A[i][j]
                A[i] = [x - f * y for x, y in zip(A[i], A[row])]
        piv_cols.append(j)
        row += 1
        if row == m:
            break
    for i in range(row, m):
        if A[i][n] != 0:
            return None
    u = [Fr(0)] * n
    for i, j in enumerate(piv_cols):
        u[j] = A[i][n]
    return u


def exact_certificate(h, scheme, tol=1e-9):
    nv, eq_rows, b, g_rows = system(h, scheme)
    fl = float_farkas(nv, eq_rows, b, g_rows)
    if fl is None:
        return None
    yf, zf = fl
    supp = [g for g in range(len(g_rows)) if zf[g] > tol]
    cols = []
    for e, row in enumerate(eq_rows):
        col = dict(row)
        col[nv] = b[e]
        cols.append(col)
    for g in supp:
        cols.append(dict(g_rows[g]))
    u = exact_solve(cols, {nv: Fr(1)})
    if u is None:
        return None
    y = u[:len(eq_rows)]
    z = dict(zip(supp, u[len(eq_rows):]))
    if not check_certificate(h, scheme, y, z):
        return None
    return y, z


def check_certificate(h, scheme, y, z):
    """Independent exact re-check of y^T A + z^T G = 0, y^T b = 1, z >= 0."""
    nv, eq_rows, b, g_rows = system(h, scheme)
    if any(v < 0 for v in z.values()):
        return False
    tot = [Fr(0)] * nv
    for e, row in enumerate(eq_rows):
        for k, v in row.items():
            tot[k] += y[e] * v
    for g, w in z.items():
        for k, v in g_rows[g].items():
            tot[k] += w * v
    if any(t != 0 for t in tot):
        return False
    return sum(y[e] * b[e] for e in range(len(eq_rows))) == 1


def weight_vectors(W):
    """All d in Z_{>=0}^10 with sum rk_s d_s == W."""
    out = []

    def rec(s, left, cur):
        if s == 10:
            if left == 0:
                out.append(list(cur))
            return
        for k in range(left // RANKS[s] + 1):
            rec(s + 1, left - k * RANKS[s], cur + [k])
    rec(0, W, [])
    return out


if __name__ == "__main__":
    W = int(sys.argv[1])
    extra = json.loads(sys.argv[2]) if len(sys.argv) > 2 else []
    schemes = ZY + CUTS_1208 + [[tuple(map(tuple, st)) for st in sc] for sc in extra]
    t0 = time.time()
    results, failures = [], []
    for d in weight_vectors(W):
        h = point(1, d)
        got = None
        for si, sc in enumerate(schemes):
            cert = exact_certificate(h, sc)
            if cert is not None:
                y, z = cert
                got = {"d": d, "scheme": sc,
                       "y": [str(v) for v in y], "z": {str(k): str(v) for k, v in z.items()}}
                break
        if got is None:
            failures.append(d)
            print("NO exact certificate for d =", d, flush=True)
        else:
            results.append(got)
    print(f"W={W}: {len(results)} certified, {len(failures)} uncertified, {time.time()-t0:.1f}s")
    with open(f"certs_W{W}.json", "w") as f:
        json.dump({"W": W, "certified": results, "uncertified": failures}, f)
