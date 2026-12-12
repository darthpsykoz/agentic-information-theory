"""Scaled top-merge certificate (Theorem A) and concavity-deficit gap bound (Theorem B)
for the EBSC/BEC/BSC/BSC chains E and E' of 2026-12-08-claude-opus-5-5-open-bms-instance.md.
See 2026-12-12-claude-opus-5-5-scaled-top-merge.md.

Theorem A: h_C(lam) = h_S(lam) whenever f = lam2*J2 - lam1*J1 is concave on the input simplex.
For BMS receivers this is lam2*phi2(w) >= lam1*phi1(w) on [0,1), phi_mu(w) = E[d^2/(1-d^2 w)].
For EBSC(e,r) over BEC(e): lam2/lam1 >= kappa = 1 + e*c_r/(1-e), c_r = (1-2r)^2 (exact).
Theorem B: h_C(lam) - h_S(lam) <= delta(f) := max_q (cav f - f)(q).
delta is computed here on a uniform grid of N points (grid concave envelope), so it is a
numerical estimate, not a certified bound; two grid sizes are compared.

Run: python3 scaled_top_merge.py   (numpy only; about 1 minute)."""
from fractions import Fraction as Fr
import numpy as np


def h(x):
    x = np.asarray(x, float)
    out = np.zeros_like(x)
    m = (x > 0) & (x < 1)
    out[m] = -x[m] * np.log2(x[m]) - (1 - x[m]) * np.log2(1 - x[m])
    return out


def gbsc(P, d):  # MI profile of BSC(d) at input law (1-P, P)
    return h(P * (1 - d) + (1 - P) * d) - h(np.array([d]))[0]


def cav(P, f):  # upper concave envelope on the grid (monotone chain)
    hull = []
    for i in range(len(P)):
        while len(hull) >= 2:
            i0, i1 = hull[-2], hull[-1]
            if (f[i1] - f[i0]) * (P[i] - P[i0]) <= (f[i] - f[i0]) * (P[i1] - P[i0]):
                hull.pop()
            else:
                break
        hull.append(i)
    return np.interp(P, P[hull], f[hull])


def delta(P, f):
    return float((cav(P, f) - f).max())


chains = {"E": (Fr(7, 20), Fr(1, 3), Fr(1, 10), Fr(21, 200)),
          "E'": (Fr(16, 25), Fr(12, 25), Fr(1, 5), Fr(119, 500))}
dirs = [(1, Fr(102, 100), 1.1, 1.2), (1, Fr(105, 100), 1.5, 2), (1, Fr(11, 10), 1.3, 1.6),
        (1, Fr(12, 10), 2, 3), (1, Fr(15, 10), 2, 2.5), (1, 2, 3, 4)]
# previous best bounds from chainE_gap_lp.log (min of codex top/bottom osc and codex Claim 4)
prev = {"E": [6e-5, 2e-5, 3e-5, 2e-5, 4e-5, 4e-5],
        "E'": [1.51e-3, 1.55e-3, 1.63e-3, 1.77e-3, 2.22e-3, 2.96e-3]}

for N in (20001, 80001):
    P = np.linspace(0, 1, N)
    print(f"=== grid N = {N}")
    for name, (e, r, p3, p4) in chains.items():
        cr = (1 - 2 * r) ** 2
        kappa = 1 + e * cr / (1 - e)
        ef, rf = float(e), float(r)
        J1 = (1 - ef) * h(P) + ef * gbsc(P, rf)
        J2 = (1 - ef) * h(P)
        print(f"chain {name}: kappa = {kappa} = {float(kappa):.6f}; delta at lam2=lam1: "
              f"{delta(P, J2 - J1):.4e} (exact e(1-h(r)) = {ef * (1 - h(np.array([rf]))[0]):.4e})")
        for lam, pb in zip(dirs, prev[name]):
            l2 = Fr(lam[1])
            lamf = tuple(float(x) for x in lam)
            if l2 / Fr(lam[0]) >= kappa:
                print(f"  lam={lamf}: lam2/lam1 >= kappa -> CERTIFIED h_C = h_S (previous bound {pb:.1e})")
            else:
                d = delta(P, float(l2) * J2 - lam[0] * J1)
                mono = (float(kappa) * lam[0] - float(l2)) * float(1 - e)
                print(f"  lam={lamf}: in wedge; delta bound {d:.3e}, monotonicity bound {mono:.3e}, "
                      f"previous {pb:.1e}")
        ss = np.linspace(0, float(kappa) - 1, 41)
        ds = [delta(P, (1 + s) * J2 - J1) for s in ss]
        print("  delta(lam=(1,1+s,.,.)) for s/(kappa-1) = 0, .25, .5, .75, .95, 1:",
              " ".join(f"{ds[k]:.2e}" for k in (0, 10, 20, 30, 38, 40)))
