"""End-to-end check: build the (3g, r=3, h=3, a=1) parity-check matrix from a set with
matching collinear triples (GGY Lemma 6.3: local rows all-ones, global columns
(0, -b_i, c_i) after scaling a_i + b_i + c_i = 0) and verify maximal recoverability
directly from the definition in the problem file: every erasure pattern E with
|E cap Gamma_i| = 1 + e_i, e_i >= 0, sum e_i = 3 must index linearly independent
columns of H over GF(q).  Exhaustive over all such patterns.

Usage: python mr_check.py q g     (finds a witness with mct_sat.solve, then checks it)
"""
import itertools
import sys

from mct_sat import solve
from pg2 import GF, pg2


def rank(F, rows):
    M = [list(r) for r in rows]
    rk, ncol = 0, len(M[0]) if M else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(M)) if M[i][c] != F.zero), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        iv = F.inv[M[rk][c]]
        M[rk] = [F.mul[iv][v] for v in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] != F.zero:
                f = M[i][c]
                M[i] = [F.add[v][neg(F, F.mul[f][w])] for v, w in zip(M[i], M[rk])]
        rk += 1
    return rk


def neg(F, a):
    return next(b for b in range(F.q) if F.add[a][b] == F.zero) if a != F.zero else a


def build_H(F, pts, triples):
    """Return H as list of rows (g local rows + 3 global rows), n = 3g columns."""
    g = len(triples)
    cols = []
    for i, (A, B, C) in enumerate(triples):
        a, b, c = pts[A], pts[B], pts[C]
        # find scalars beta, gamma with a + beta*b + gamma*c = 0 (a,b,c collinear, pairwise independent)
        sol = None
        for beta in range(F.q):
            for gamma in range(F.q):
                if all(F.add[F.add[a[k]][F.mul[beta][b[k]]]][F.mul[gamma][c[k]]] == F.zero for k in range(3)):
                    sol = (beta, gamma)
                    break
            if sol:
                break
        beta, gamma = sol
        bb = tuple(F.mul[beta][v] for v in b)
        cc = tuple(F.mul[gamma][v] for v in c)
        glob = [(F.zero,) * 3, tuple(neg(F, v) for v in bb), cc]
        for s in range(3):
            col = [F.zero] * g + list(glob[s])
            col[i] = F.one
            cols.append(col)
    return cols  # columns


def check_mr(F, cols, g, r=3, h=3, a=1):
    groups = [list(range(i * r, (i + 1) * r)) for i in range(g)]
    count = 0
    for extras in itertools.product(range(r - a + 1), repeat=g):
        if sum(extras) != h:
            continue
        choices = [itertools.combinations(groups[i], a + extras[i]) for i in range(g)]
        for pat in itertools.product(*choices):
            E = [c for part in pat for c in part]
            # rank of the |E| selected columns
            rows = [[cols[c][k] for c in E] for k in range(len(cols[0]))]
            count += 1
            if rank(F, rows) != len(E):
                return False, count
    return True, count


if __name__ == "__main__":
    q, g = int(sys.argv[1]), int(sys.argv[2])
    F = GF(q)
    pts, pidx, lines, lop = pg2(F)
    A, chk = solve(q, g)
    assert A is not None and chk[0]
    Aset = set(A)
    triples = [tuple(sorted(L & Aset)) for L in lines if len(L & Aset) == 3][:g]
    cols = build_H(F, pts, triples)
    ok, cnt = check_mr(F, cols, g)
    print(f"q={q} g={g}: MR={ok} after checking {cnt} erasure patterns")
    print("triples (projective points):", [[pts[i] for i in T] for T in triples])
