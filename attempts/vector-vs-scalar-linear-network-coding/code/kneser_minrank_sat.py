#!/usr/bin/env python3
"""Referee checks for attempts/vector-vs-scalar-linear-network-coding/2026-12-12-codex-new-r1-d.md.

The (k, n) linear codes on the codex Kneser network N_t exist over F iff there are
A_S in F^{3n x k}, B_S in F^{k x 3n} (S ranging over t-subsets of [3t]) with
    B_S A_S = I_k   and   B_S A_T = 0  whenever S, T are disjoint.        (*)
(Necessity is the codex reduction; sufficiency is the codex merge/copy-tree realization.)

Checks performed:
  P (projective SAT): k = 1, n = 1.  (*) is an independent representation of the Kneser
     graph KG(3t,t) in F_q^3: point p_S, hyperplane H_S with p_S not in H_S and p_T in H_S
     for every T disjoint from S.  Fields q in {2,3,4,5,7,8,9}.
  M (matrix SAT over F_2): n = k, general k, by a CNF encoding of (*) with XOR chains.
     Symmetry breaking: a fixed partition X,Y,Z is sent to coordinate blocks (WLOG, since
     im A_X + im A_Y + im A_Z is direct and spans F^{3k}).
  C (constructive): the Lovasz (t+2)-colouring index code gives a (1, ceil((t+2)/3)) code;
     the codex coordinate code gives (t, t).  Both verified directly against (*).

Usage:  python3 kneser_minrank_sat.py          (needs python-sat:  pip install python-sat)
        python3 kneser_minrank_sat.py M t k    (single (k,k) case over F_2)
"""
import itertools
import sys

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153

# ---------------------------------------------------------------- finite fields
IRRED = {4: (2, [1, 1, 1]), 8: (2, [1, 1, 0, 1]), 9: (3, [1, 0, 1])}  # low->high coeffs


def make_field(q):
    """Return (add, mul) tables for GF(q), q in {2,3,4,5,7,8,9}."""
    if q in (2, 3, 5, 7):
        add = [[(a + b) % q for b in range(q)] for a in range(q)]
        mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        return add, mul
    p, poly = IRRED[q]
    m = len(poly) - 1

    def digits(a):
        return [(a // p ** i) % p for i in range(m)]

    def undigits(d):
        return sum(c * p ** i for i, c in enumerate(d))

    add = [[undigits([(x + y) % p for x, y in zip(digits(a), digits(b))]) for b in range(q)]
           for a in range(q)]

    def pmul(a, b):
        da, db = digits(a), digits(b)
        prod = [0] * (2 * m - 1)
        for i, x in enumerate(da):
            for j, y in enumerate(db):
                prod[i + j] = (prod[i + j] + x * y) % p
        for deg in range(2 * m - 2, m - 1, -1):  # reduce by monic poly of degree m
            c = prod[deg]
            if c:
                for i in range(m + 1):
                    prod[deg - m + i] = (prod[deg - m + i] - c * poly[i]) % p
        return undigits(prod[:m])

    mul = [[pmul(a, b) for b in range(q)] for a in range(q)]
    # sanity: field axioms (every nonzero element invertible)
    for a in range(1, q):
        assert any(mul[a][b] == 1 for b in range(1, q)), (q, a)
    return add, mul


def proj_points(q, d, add, mul):
    pts = []
    for v in itertools.product(range(q), repeat=d):
        nz = [c for c in v if c]
        if nz and nz[0] == 1:
            pts.append(v)
    return pts


def dot(u, v, add, mul):
    s = 0
    for a, b in zip(u, v):
        s = add[s][mul[a][b]]
    return s


def kneser(t):
    V = list(itertools.combinations(range(3 * t), t))
    disj = {S: [T for T in V if not set(S) & set(T)] for S in V}
    return V, disj


# ---------------------------------------------------------------- check P
def check_projective(t, q):
    """SAT? independent representation of KG(3t,t) in F_q^3 (i.e. a (1,1) code)."""
    add, mul = make_field(q)
    pts = proj_points(q, 3, add, mul)
    hyps = pts  # dual vectors, same normalisation
    inc = {(i, h): dot(pts[i], hyps[h], add, mul) == 0
           for i in range(len(pts)) for h in range(len(hyps))}
    V, disj = kneser(t)
    pool = IDPool()
    x = lambda S, i: pool.id(('x', S, i))
    y = lambda S, h: pool.id(('y', S, h))
    cnf = []
    for S in V:
        lits = [x(S, i) for i in range(len(pts))]
        cnf.append(lits)
        cnf.extend(CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.seqcounter).clauses)
        cnf.append([y(S, h) for h in range(len(hyps))])
        for i in range(len(pts)):
            for h in range(len(hyps)):
                if inc[i, h]:
                    cnf.append([-x(S, i), -y(S, h)])
        for T in disj[S]:
            for h in range(len(hyps)):
                cnf.append([-y(S, h)] + [x(T, i) for i in range(len(pts)) if inc[i, h]])
    # symmetry breaking: partition X,Y,Z -> e1,e2,e3 and dual e1*,e2*,e3*
    X = tuple(range(t)); Y = tuple(range(t, 2 * t)); Z = tuple(range(2 * t, 3 * t))
    for j, P in enumerate((X, Y, Z)):
        e = tuple(1 if c == j else 0 for c in range(3))
        cnf.append([x(P, pts.index(e))])
        cnf.append([y(P, hyps.index(e))])
    with Cadical153(bootstrap_with=cnf) as s:
        sat = s.solve()
        if sat:
            model = set(l for l in s.get_model() if l > 0)
            u = {S: pts[next(i for i in range(len(pts)) if x(S, i) in model)] for S in V}
            w = {S: hyps[next(h for h in range(len(hyps)) if y(S, h) in model)] for S in V}
            for S in V:
                assert dot(u[S], w[S], add, mul) != 0
                for T in disj[S]:
                    assert dot(u[T], w[S], add, mul) == 0
    return sat


# ---------------------------------------------------------------- check M (F_2, n = k)
def check_matrix_f2(t, k):
    """SAT? (k,k) code on N_t over F_2, via (*)."""
    n = k
    D = 3 * n
    V, disj = kneser(t)
    pool = IDPool()
    A = {S: [[pool.id(('A', S, r, c)) for c in range(k)] for r in range(D)] for S in V}
    B = {S: [[pool.id(('B', S, r, c)) for c in range(D)] for r in range(k)] for S in V}
    cnf = []

    def and_var(a, b):
        z = pool.id(('and', a, b))
        cnf.extend([[-z, a], [-z, b], [z, -a, -b]])
        return z

    def xor_eq(lits, val):
        """XOR of lits == val (Tseitin chain)."""
        acc = lits[0]
        for l in lits[1:]:
            o = pool.id(('xor', acc, l))
            cnf.extend([[-o, acc, l], [-o, -acc, -l], [o, -acc, l], [o, acc, -l]])
            acc = o
        cnf.append([acc] if val else [-acc])

    def product_eq(S, T, target):
        for i in range(k):
            for l in range(k):
                prods = [and_var(B[S][i][j], A[T][j][l]) for j in range(D)]
                xor_eq(prods, target(i, l))

    for S in V:
        product_eq(S, S, lambda i, l: i == l)
        for T in disj[S]:
            product_eq(S, T, lambda i, l: False)
    X = tuple(range(t)); Y = tuple(range(t, 2 * t)); Z = tuple(range(2 * t, 3 * t))
    for b, P in enumerate((X, Y, Z)):
        for r in range(D):
            for c in range(k):
                v = (r == b * k + c)
                cnf.append([A[P][r][c]] if v else [-A[P][r][c]])
        for r in range(k):
            for c in range(D):
                v = (c == b * k + r)
                cnf.append([B[P][r][c]] if v else [-B[P][r][c]])
    with Cadical153(bootstrap_with=cnf) as s:
        sat = s.solve()
        if sat:
            m = set(l for l in s.get_model() if l > 0)
            Am = {S: [[int(A[S][r][c] in m) for c in range(k)] for r in range(D)] for S in V}
            Bm = {S: [[int(B[S][r][c] in m) for c in range(D)] for r in range(k)] for S in V}
            for S in V:
                for T in [S] + disj[S]:
                    P = [[sum(Bm[S][i][j] * Am[T][j][l] for j in range(D)) % 2
                          for l in range(k)] for i in range(k)]
                    want = [[int(i == l and T == S) for l in range(k)] for i in range(k)]
                    assert P == want
    return sat


# ---------------------------------------------------------------- check C
def check_constructions(t):
    V, disj = kneser(t)
    # Lovasz colouring: colour = min(S) if min(S) <= t, else t+1 (S inside {t+1..3t-1}, 2t-1 pts)
    col = {S: (min(S) if min(S) <= t else t + 1) for S in V}
    assert len(set(col.values())) == t + 2
    for S in V:
        for T in disj[S]:
            assert col[S] != col[T], "colour class not intersecting"
    # index code: A_S = e_col(S), B_S = e_col(S)^T  => B_S A_T = [col S == col T]
    ok_colour = all(col[S] != col[T] for S in V for T in disj[S])
    # coordinate code (k = n = t): A_S = embedding of coordinates S of F^{3t}; B_S = projection
    ok_coord = True
    for S in V:
        for T in [S] + disj[S]:
            # B_S A_T (t x t): entry (a,b) = [S[a] == T[b]]
            M = [[int(S[a] == T[b]) for b in range(t)] for a in range(t)]
            want = [[int(a == b and S == T) for b in range(t)] for a in range(t)]
            ok_coord &= (M == want)
    return ok_colour, ok_coord


def main():
    if len(sys.argv) == 4 and sys.argv[1] == "M":  # single matrix case: M t k
        t, k = int(sys.argv[2]), int(sys.argv[3])
        print(f"t={t} k=n={k}: SAT={check_matrix_f2(t, k)}  (codex Claim 3 predicts {k % t == 0})",
              flush=True)
        return
    print("== C: constructions (colouring code (1,ceil((t+2)/3)); coordinate code (t,t))")
    for t in range(1, 6):
        oc, ok = check_constructions(t)
        print(f"t={t}: colouring code valid={oc} (n={-(-(t + 2) // 3)}), coordinate code valid={ok}")
    print("== P: (1,1) code on N_t over F_q  <=>  independent rep of KG(3t,t) in F_q^3")
    for t, qs in ((2, (2, 3, 4, 5, 7, 8, 9)), (3, (2, 3, 4, 5))):
        for q in qs:
            print(f"t={t} q={q}: SAT={check_projective(t, q)}", flush=True)
    print("== M: (k,k) code on N_t over F_2")
    # the UNSAT cases (t,k) = (2,3), (3,2) are slow; run them as:  kneser_minrank_sat.py M 2 3
    for t, k in ((2, 1), (2, 2), (2, 4), (3, 1), (3, 3)):
        print(f"t={t} k=n={k}: SAT={check_matrix_f2(t, k)}  (codex Claim 3 predicts {k % t == 0})",
              flush=True)


if __name__ == "__main__":
    sys.exit(main())
