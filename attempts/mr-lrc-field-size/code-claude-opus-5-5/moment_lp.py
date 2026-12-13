"""Standard-equation (moment) LP for sets with matching collinear triples.

Let A in PG(2,q), |A| = N = 3g, have matching collinear triples, d = q+3-N (tangents
per point of A).  For an external point Q let (x,y,tau) = numbers of 3-,2-,1-secants
through Q.  Then 3x+2y+tau = N, x+y+tau <= q+1, and the first/second moments over the
external points are determined by (q,N) (formulas below; derivation in the attempt
file).  If no nonnegative real distribution on the allowed lattice points has these
moments, no such A exists.  `check_witness` verifies the formulas on SAT witnesses.

Usage: python moment_lp.py qmin qmax
"""
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog


def moments(q, N):
    g, d = N // 3, q + 3 - N
    t2 = N * (N - 3) // 2
    T = N * d  # number of tangent lines
    E = q * q + q + 1 - N
    S = {}
    S["1"] = E
    S["x"] = g * (q - 2)
    S["y"] = t2 * (q - 1)
    S["t"] = T * q
    S["xx"] = g * (g - 1) + S["x"]
    S["yy"] = t2 * (t2 - 1) - N * (N - 3) * (N - 4) + S["y"]
    S["tt"] = T * (T - 1) - N * d * (d - 1) + S["t"]
    S["xy"] = g * t2 - N * (N - 3)
    S["xt"] = g * T - N * d
    S["yt"] = t2 * T - N * (N - 3) * d
    return S


def feats(x, y, t):
    return {"1": 1, "x": x, "y": y, "t": t, "xx": x * x, "yy": y * y, "tt": t * t,
            "xy": x * y, "xt": x * t, "yt": y * t}


def lp_feasible(q, N):
    g = N // 3
    S = moments(q, N)
    pts = [(x, y, N - 3 * x - 2 * y) for x in range(g + 1) for y in range((N - 3 * x) // 2 + 1)
           if x + y + (N - 3 * x - 2 * y) <= q + 1]
    keys = list(S)
    Aeq = np.array([[feats(*p)[k] for p in pts] for k in keys], dtype=float)
    beq = np.array([S[k] for k in keys], dtype=float)
    scale = np.maximum(1.0, np.abs(beq))
    res = linprog(np.zeros(len(pts)), A_eq=Aeq / scale[:, None], b_eq=beq / scale,
                  bounds=[(0, None)] * len(pts), method="highs")
    return res.status == 0


def check_witness(q, A, lines):
    """Compare the formulas with direct counts for a concrete set A."""
    Aset = set(A)
    N = len(A)
    S = {k: 0 for k in moments(q, N)}
    npts = len(lines)  # PG(2,q) is self-dual: as many points as lines
    lines_of = [[] for _ in range(npts)]
    for L, P in enumerate(lines):
        for i in P:
            lines_of[i].append(L)
    for Q in range(npts):
        if Q in Aset:
            continue
        c = [len(lines[L] & Aset) for L in lines_of[Q]]
        x, y, t = c.count(3), c.count(2), c.count(1)
        assert 3 * x + 2 * y + t == N
        for k, v in feats(x, y, t).items():
            S[k] += v
    return S == moments(q, N)


if __name__ == "__main__":
    qmin, qmax = int(sys.argv[1]), int(sys.argv[2])
    for q in range(qmin, qmax + 1):
        # only prime powers matter, but the LP is defined for any q
        feas = [N for N in range(6, q + 4, 3) if lp_feasible(q, N)]
        bad = [N for N in range(6, q + 4, 3) if N not in feas]
        print(f"q={q}: LP-infeasible N = {bad}; largest LP-feasible N = {max(feas) if feas else None}")
