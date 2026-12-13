"""SAT search for (4g, r=4, h=3, a=1) MR-LRCs = g complete quadrilaterals in PG(2,q) with
  (a) no face line of group k contains a vertex of group j != k,
  (b) no line contains vertices of three distinct groups
(see quad_search.py and the codex attempt's 'Local elimination').  Group 1 is fixed to
the dual frame x=0, y=0, z=0, x+y+z=0 (PGL(3,q) is transitive on ordered 4-tuples of
lines in general position).  Every SAT witness is re-checked by `check`.

Usage: python quad_sat.py q g
"""
import itertools
import sys

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153

from pg2 import GF, pg2


def check(lines, lop, groups):
    """groups: list of 4-tuples of line indices.  Direct verification of the MR conditions."""
    def meet(L, M):
        return next(iter(lines[L] & lines[M]))
    Vs = []
    for Ls in groups:
        V = [meet(a, b) for a, b in itertools.combinations(Ls, 2)]
        if len(set(V)) != 6:
            return False
        Vs.append(set(V))
    for k, Ls in enumerate(groups):
        for j, V in enumerate(Vs):
            if j != k and any(v in lines[L] for L in Ls for v in V):
                return False
    for L in range(len(lines)):
        hit = sum(1 for V in Vs if lines[L] & V)
        if hit >= 3:
            return False
    return True


def solve(q, g):
    F = GF(q)
    pts, pidx, lines, lop = pg2(F)
    z, o = F.zero, F.one
    frame = [pidx[(o, z, z)], pidx[(z, o, z)], pidx[(z, z, o)], pidx[(o, o, o)]]
    nL, nP = len(lines), len(pts)
    pool = IDPool()
    y = [[pool.id(("y", k, L)) for L in range(nL)] for k in range(g)]
    v = [[pool.id(("v", k, P)) for P in range(nP)] for k in range(g)]
    h = [[pool.id(("h", k, L)) for L in range(nL)] for k in range(g)]
    cls = []

    def enc(e, guard=None):
        for c in e.clauses:
            cls.append(c + ([guard] if guard is not None else []))

    for k in range(g):
        enc(CardEnc.equals([y[k][L] for L in range(nL)], bound=4, vpool=pool, encoding=EncType.seqcounter))
        for P in range(nP):
            ys = [y[k][L] for L in lop[P]]
            enc(CardEnc.atmost(ys, bound=2, vpool=pool, encoding=EncType.seqcounter))
            enc(CardEnc.atleast(ys, bound=2, vpool=pool, encoding=EncType.seqcounter), guard=-v[k][P])
            enc(CardEnc.atmost(ys, bound=1, vpool=pool, encoding=EncType.seqcounter), guard=v[k][P])
            for L in lop[P]:
                cls.append([-v[k][P], h[k][L]])
    for k in range(g):
        for j in range(g):
            if j != k:
                for L in range(nL):
                    for P in lines[L]:
                        cls.append([-y[k][L], -v[j][P]])
    for L in range(nL):
        for trip in itertools.combinations(range(g), 3):
            cls.append([-h[k][L] for k in trip])
    assump = [y[0][L] for L in frame]
    with Cadical153(bootstrap_with=cls) as s:
        if not s.solve(assumptions=assump):
            return None
        m = set(l for l in s.get_model() if l > 0)
        groups = [tuple(L for L in range(nL) if y[k][L] in m) for k in range(g)]
        assert check(lines, lop, groups), "witness failed verification"
        return groups


if __name__ == "__main__":
    q, g = int(sys.argv[1]), int(sys.argv[2])
    G = solve(q, g)
    print(f"q={q} g={g}: {'UNSAT' if G is None else 'SAT (verified) ' + str(G)}", flush=True)
