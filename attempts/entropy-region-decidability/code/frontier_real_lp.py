"""Real (LP) lower bound on rho = h(N)/(-J) over the tight chamber, for a list of copy schemes.

min 4 + sum rk_s c_s  over real c >= 0 such that r + sum c_s v_s has a copy extension for every
scheme in the list.  Sanity check of the scheme encoding: ZY single steps must give 6, and
Chang's four-step program (frontier_chang.CHANG4) must give 124/19 = 6.526...
Optional integer mode (third arg 'int') turns c into integers (the MILP of the 12-08 attempt).
Usage: python3 frontier_real_lp.py {zy|chang|chang+zy|all} [int]
"""
import sys
import json
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix
from integer_frontier_core import R, V, RANKS
from integer_frontier_cuts import scheme_rows
from exact_frontier_lb import ZY, CUTS_1208
from frontier_chang import CHANG4


def relabel(sc, m):
    f = lambda v: m.get(v, v)
    return [(tuple(f(a) for a in A), tuple(f(b) for b in B)) for A, B in sc]


SYM_MAPS = [{}, {0: 1, 1: 0}, {2: 3, 3: 2}, {0: 1, 1: 0, 2: 3, 3: 2}]


def bound(schemes, integer=False, m_fixed=1):
    nvar = 10
    blocks = []
    for sc in schemes:
        n, eqs, ineqs = scheme_rows(sc)
        blocks.append((nvar, n, eqs, ineqs))
        nvar += (1 << n) - 1
    rows, lo, hi = [], [], []
    for off, n, eqs, ineqs in blocks:
        for S in range(1, 16):
            d = {off + S - 1: 1.0}
            for s in range(10):
                if V[s][S]:
                    d[s] = -float(V[s][S])
            rows.append((d, m_fixed * R[S], m_fixed * R[S]))
        for e in eqs:
            rows.append(({off + S - 1: c for S, c in e.items()}, 0, 0))
        for e in ineqs:
            rows.append(({off + S - 1: float(c) for S, c in e.items()}, 0, np.inf))
    M = lil_matrix((len(rows), nvar))
    for i, (d, _, _) in enumerate(rows):
        for k, v in d.items():
            M[i, k] += v
    c = np.zeros(nvar)
    c[:10] = RANKS
    integ = np.zeros(nvar)
    if integer:
        integ[:10] = 1
    lb = np.full(nvar, -np.inf); lb[:10] = 0
    res = milp(c, constraints=LinearConstraint(csr_matrix(M), [r[1] for r in rows], [r[2] for r in rows]),
               integrality=integ, bounds=Bounds(lb, np.full(nvar, np.inf)), options={"time_limit": 600})
    return 4 * m_fixed + res.fun, res.x[:10]


if __name__ == "__main__":
    which = sys.argv[1]
    integer = len(sys.argv) > 2 and sys.argv[2] == "int"
    S = {"zy": ZY, "chang": [relabel(CHANG4, m) for m in SYM_MAPS]}
    S["chang+zy"] = S["zy"] + S["chang"]
    S["all"] = S["chang+zy"] + CUTS_1208
    val, c = bound(S[which], integer)
    print(which, "int" if integer else "real", "rho >=", val, " minimiser c =", np.round(c, 4).tolist())
