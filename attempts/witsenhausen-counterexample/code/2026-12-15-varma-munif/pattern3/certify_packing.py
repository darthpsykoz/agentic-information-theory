"""Packing certificate: how much of N(0, sigma^2) is a mixture of translates of the pattern nu = sum_i q_i delta_{i*Delta}.

Usage:  python3 certify_packing.py SIGMA DELTA NCELLS OUT Q0 Q1 ... Q_{m-1}
   e.g. python3 certify_packing.py 5 8153/2000 1024 packing_B.json 67/250 58/125 67/250

The residue s = x mod Delta is cut into NCELLS cells.  For s in a cell, the chain of points s + r*Delta carries the
Gaussian density phi_sigma(s + r*Delta).  We look for masses mu_n >= 0 (pattern translated to start at s + n*Delta),
constant on the cell, with
        sum_i q_i mu_{r-i}  <=  min over the cell of phi_sigma(s + r*Delta)        for every r,
and maximise sum_n mu_n (a small linear programme, solved in floating point).  The solution is scaled down slightly and
stored as integers (units 1e-18); verify_pattern3.py checks every inequality in ball arithmetic, so the LP solver
does not need to be trusted.  Covered mass = (Delta/NCELLS) * sum over cells and n of mu_n.
"""
import json, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

UNIT = 10**18

if __name__ == "__main__":
    sig_s, D_s, nc, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]; q_s = sys.argv[5:]
    sig, D, q = float(Fraction(sig_s)), float(Fraction(D_s)), np.array([float(Fraction(s)) for s in q_s]); m = len(q)
    assert abs(q.sum() - 1) < 1e-12
    N = int(np.ceil(8*sig/D)) + 1; n = np.arange(-N, N + 1); nv = len(n); r = np.arange(-N, N + m)      # points touched
    phi = lambda x: np.exp(-0.5*(x/sig)**2)/(sig*np.sqrt(2*np.pi))
    cells = []; total = 0.0
    for c in range(nc):
        sa, sb = c*D/nc, (c + 1)*D/nc
        rhs = np.minimum(phi(sa + r*D), phi(sb + r*D))
        w = phi((sa + sb)/2 + n*D)                        # scaling: mu_n = w_n * z_n keeps the LP well conditioned
        A = lil_matrix((len(r), nv))
        for a in range(nv):
            for i in range(m):
                A[a + i, a] = q[i]*w[a]/rhs[a + i]         # rows normalised so that every right-hand side is 1
        res = linprog(-w/w.max(), A_ub=A.tocsr(), b_ub=np.ones(len(r)), bounds=(0, None), method="highs")
        assert res.status == 0, res.message
        mu = np.maximum(res.x, 0.0)*w
        load = np.zeros(len(r))
        for i in range(m):
            load[i:i + nv] += q[i]*mu
        mu = mu/max(1.0, np.max(load/rhs))*(1 - 1e-9)     # exact feasibility in floating point, then a safety margin
        mu_int = [int(np.floor(v*UNIT)) for v in mu]
        cells.append(mu_int); total += (D/nc)*sum(mu_int)/UNIT
    json.dump({"sigma": sig_s, "Delta": D_s, "q": q_s, "ncells": nc, "N": N, "unit": UNIT, "mu": cells}, open(out, "w"))
    print("pattern q=%s Delta=%s: %d cells, covered mass (floating point) %.7f" % (q_s, D_s, nc, total))
