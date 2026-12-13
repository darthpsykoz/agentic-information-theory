"""Exact maximum number m3(q) of matching collinear triples in PG(2,q), by SAT.

A set A in PG(2,q) has matching collinear triples (GGY, Def. 6.1) if it is
partitioned into g collinear triples and these are its only collinear triples.
By GGY Lemma 6.3 (g >= 2), A with g triples exists iff an MR (3g, r=3, h=3, a=1)
LRC over GF(q) exists, except the degenerate (g, r) = (2, 3) case where a
non-all-ones local row is possible (see the codex attempt; q*(6,3,3,1) = 2).

Usage:  python mct_sat.py q g      -> prints SAT + a witness, or UNSAT.

Symmetry breaking (valid for g >= 2, proof in the attempt file): the first
triple is {(1,0,0),(0,1,0),(1,1,0)} on z=0; the second triple lies on a line
through (0,0,1) whose point at infinity is Q=(d1,d2,0) (Q not in the first
triple) and contains (0,0,1) and (d1,d2,1).  We loop over the q-2 choices of Q.
"""
import sys
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153

from pg2 import GF, pg2


def build(q, g):
    F = GF(q)
    pts, pidx, lines, lop = pg2(F)
    pool = IDPool()
    x = [pool.id(("x", i)) for i in range(len(pts))]
    t = [pool.id(("t", L)) for L in range(len(lines))]
    cls = []

    def add_enc(enc, guard=None):
        for c in enc.clauses:
            cls.append(c + ([guard] if guard is not None else []))

    for L, S in enumerate(lines):
        lits = [x[i] for i in S]
        add_enc(CardEnc.atmost(lits, bound=3, vpool=pool, encoding=EncType.seqcounter))
        add_enc(CardEnc.atmost(lits, bound=2, vpool=pool, encoding=EncType.seqcounter), guard=t[L])
        add_enc(CardEnc.atleast(lits, bound=3, vpool=pool, encoding=EncType.seqcounter), guard=-t[L])
    for i in range(len(pts)):
        Ls = sorted(lop[i])
        cls.append([-x[i]] + [t[L] for L in Ls])
        add_enc(CardEnc.atmost([t[L] for L in Ls], bound=1, vpool=pool, encoding=EncType.seqcounter), guard=-x[i])
    add_enc(CardEnc.atleast(t, bound=g, vpool=pool, encoding=EncType.seqcounter))
    return F, pts, pidx, lines, lop, x, t, cls


def solve(q, g):
    F, pts, pidx, lines, lop, x, t, cls = build(q, g)
    z, o = F.zero, F.one
    first = [pidx[(o, z, z)], pidx[(z, o, z)], pidx[(o, o, z)]]
    origin = pidx[(z, z, o)]
    L1 = [L for L in lop[first[0]] if first[1] in lines[L]][0]
    with Cadical153(bootstrap_with=cls) as s:
        for Qi, Q in enumerate(pts):
            if Q[2] != z or Qi in first:
                continue
            p2 = pidx[(Q[0], Q[1], o)]
            L2 = [L for L in lop[origin] if Qi in lines[L]][0]
            assump = [t[L1]] + [x[i] for i in first] + [t[L2], x[origin], x[p2]]
            if g < 2:
                assump = [t[L1]] + [x[i] for i in first]
            if s.solve(assumptions=assump):
                m = set(v for v in s.get_model() if v > 0)
                A = [i for i in range(len(pts)) if x[i] in m]
                return A, verify(A, lines)
            if g < 2:
                break
    return None, None


def verify(A, lines):
    """Independent check of the matching-collinear-triples property."""
    Aset = set(A)
    rich = [L & Aset for L in lines if len(L & Aset) >= 3]
    ok = all(len(R) == 3 for R in rich)
    cover = sorted(i for R in rich for i in R)
    ok = ok and cover == sorted(A)  # partition: each point in exactly one triple
    return ok, len(rich)


if __name__ == "__main__":
    q, g = int(sys.argv[1]), int(sys.argv[2])
    A, chk = solve(q, g)
    if A is None:
        print(f"q={q} g={g} UNSAT")
    else:
        print(f"q={q} g={g} SAT |A|={len(A)} verified={chk}")
