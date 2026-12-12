"""Exact rational verification of a lower bound from the symmetry-reduced Shannon LP.

LP (orbit_selector_lp.py):  min c.x  s.t.  A_ub x <= b_ub,  A_eq x = b_eq,  x >= 0.
Weak duality certificate: u <= 0 (one per <= row), w free (one per = row) with
    reduced cost  c - A_ub^T u - A_eq^T w >= 0   (componentwise, exactly)
gives  c.x >= u.b_ub + w.b_eq  for every feasible x.  We rationalise HiGHS's dual values
(limit_denominator), clip u to <= 0, and check the reduced costs EXACTLY in Fractions.
If the check passes, the printed bound is a rigorous lower bound on the orbit LP, hence on the
full Shannon LP (any feasible point symmetrises to an orbit-feasible point whose max singleton
is no larger), hence on every perfect scheme realising the structure.

usage: python3 exact_certificate.py m s1,s2,.. objective [denominator_limit]
"""
import sys
from fractions import Fraction as F
import numpy as np
import orbit_selector_lp as L


def certify(m, shifts, obj, den=10**6):
    val, _, _ = L.solve(m, shifts, obj)
    d = L.LAST; res = d["res"]
    u = [min(F(0), F(float(x)).limit_denominator(den)) for x in res.ineqlin.marginals]
    w = [F(float(x)).limit_denominator(den) for x in res.eqlin.marginals]
    Aub = d["A_ub"].tocsc(); Aeq = d["A_eq"].tocsc()
    nvar = Aub.shape[1]
    red = [F(0)] * nvar
    c = d["c"]
    for j in range(nvar):
        s = F(int(round(c[j] * 1))) if float(c[j]).is_integer() else F(c[j]).limit_denominator(den)
        for k in range(Aub.indptr[j], Aub.indptr[j + 1]):
            s -= F(int(Aub.data[k])) * u[Aub.indices[k]]
        for k in range(Aeq.indptr[j], Aeq.indptr[j + 1]):
            s -= F(int(Aeq.data[k])) * w[Aeq.indices[k]]
        red[j] = s
    worst = min(red)
    bub = [F(x).limit_denominator(den) for x in d["b_ub"]]
    beq = [F(int(x)) for x in d["b_eq"]]
    bound = sum(ui * bi for ui, bi in zip(u, bub) if ui and bi) + sum(wi * bi for wi, bi in zip(w, beq) if wi and bi)
    # Repair (rigorous): t >= bound + sum_j red_j x_j.  For red_j < 0 use the valid upper bound
    # x_j = H(A_j) <= a_j t + h_j beta + s_j (subadditivity; a_j = #participants of A_j whose
    # singleton is bounded by t, h_j = #helpers capped by beta, s_j = [secret in A_j], H(S)=1).
    reps, nd, n = d["reps"], d["ndata"], d["n"]
    beta = F(obj[5:]) if obj.startswith("data:") else None
    tidx = nvar - 1
    coef_t = F(1); const = bound
    for j in range(nvar):
        if red[j] >= 0: continue
        if j == tidx: coef_t -= red[j]; continue
        msk = int(reps[j]); s_j = msk & 1
        parts = [p for p in range(1, n) if msk >> p & 1]
        if beta is None: a_j, h_j = len(parts), 0
        else: a_j = sum(1 for p in parts if p <= nd); h_j = len(parts) - a_j
        coef_t -= red[j] * a_j
        const += red[j] * ((h_j * beta if h_j else 0) + s_j)
    repaired = const / coef_t
    cap_used = any(ui != 0 and bi != 0 for ui, bi in zip(u, bub))
    if beta is not None:
        print("   helper-cap rows used by certificate:", cap_used,
              "(False => bound holds with NO constraint on helper shares)")
    return val, worst, bound, repaired


if __name__ == "__main__":
    m = int(sys.argv[1]); shifts = [int(t) for t in sys.argv[2].split(",")]
    obj = sys.argv[3] if len(sys.argv) > 3 else "max"
    den = int(sys.argv[4]) if len(sys.argv) > 4 else 10**4
    val, worst, bound, repaired = certify(m, shifts, obj, den)
    if worst >= 0:
        print("m=%d shifts=%s obj=%s: LP value %.9f | exact dual certificate, rigorous bound %s = %.9f"
              % (m, shifts, obj, val, bound, float(bound)))
    else:
        print("m=%d shifts=%s obj=%s: LP value %.9f | rounded dual slightly infeasible (min reduced cost %.2e);"
              " repaired rigorous bound %.9f" % (m, shifts, obj, val, float(worst), float(repaired)))
