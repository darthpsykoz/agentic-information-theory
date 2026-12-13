"""Certificate: for every unit-noise amplitude A in [A_START, A_END], the capacity C(A)
strictly exceeds I(P) for every input P supported on {+-a, +-A} with 0 <= a <= A.
Hence (Smith: the optimizer is unique, symmetric and contains +-A) K(A) >= 5 there.

Per amplitude cell [Alo, Ahi] (centre Ac, half-width W):
  * LOWER: I(Q) for a five-point input Q on {0, +-rho*Alo, +-Alo}; Q is feasible at
    every A >= Alo, so C(A) >= I(Q) (ball arithmetic, lower end).
  * UPPER: cover a in [0, Ahi] by boxes [aj - w, aj + w].  For each box pick the
    symmetric mixture q_j = output of {+-aj (mass al), +-Ac (mass 1-al)} and bound
        I(P) <= sup_{x in supp P} D(N(x,1)||q_j)
    (golden formula).  For supp P in {+-a, +-A}, a in box, A in cell, the sup is at most
    max(fbox(aj, w), fbox(Ac, W)) with fbox(x0,w) = f(x0) + |f'(x0)| w + w^2/2 (f''<=1).
  * the cell is certified if every box bound is < LOWER.
Floats only choose seeds (al, box layout, Q); every inequality is checked on arb balls.
Usage: python certify_dual.py A_START A_END [W0]
"""
import json, sys, time
import numpy as np
from scipy.optimize import brentq
from flint import arb
from dualcore import box_upper, mutual_info_lower
import refgrid as fl

GRID = json.load(open(__file__.rsplit('/', 1)[0] + '/refgrid.json' if '/' in __file__ else 'refgrid.json'))
GA = np.array([g[0] for g in GRID])


def ref_input(Alo):
    """Five-point input feasible at Alo (endpoint exactly Alo); dyadic-rounded params."""
    j = np.interp(Alo, GA, np.arange(len(GA)))
    lo = int(np.floor(j)); hi = min(lo + 1, len(GA) - 1); s = j - lo
    rho, w0, wr = [(1 - s) * GRID[lo][k] + s * GRID[hi][k] for k in (1, 2, 3)]
    rd = lambda v: float(np.round(v * 2**40)) / 2**40
    w0, wr = rd(w0), rd(wr)
    wA = arb(1) - arb(w0) - arb(wr)
    return [(0, arb(w0)), (arb(rd(rho)) * arb(Alo), arb(wr)), (arb(Alo), wA)]


def alpha_star(a, Ac):
    """Float: inner mass balancing D at a and at Ac (0 if binary +-Ac already wins)."""
    def G(al):
        g = [(a, al), (Ac, 1 - al)]
        return fl.f(g, a) - fl.f(g, Ac)
    if a >= Ac - 1e-9:
        return 0.5
    if G(1e-12) <= 0:
        return 0.0
    return brentq(G, 1e-12, 1 - 1e-9, xtol=1e-14)


def mixture(a, al, Ac):
    a = float(np.round(a * 2**40)) / 2**40
    al = float(np.round(al * 2**40)) / 2**40
    if al <= 0:
        return [(arb(Ac), arb(1))]
    if a == 0:
        return [(0, arb(al)), (arb(Ac), arb(1) - arb(al))]
    return [(arb(a), arb(al)), (arb(Ac), arb(1) - arb(al))]


def certify_cell(Alo, Ahi, lower, wmin=2e-5):
    Ac = (Alo + Ahi) / 2; W = (Ahi - Alo) / 2
    Ac_b = arb(Ac); W_b = max(arb(Ahi) - Ac_b, Ac_b - arb(Alo))
    # initial boxes
    n0 = 64
    stack = [(Ahi * (k + 0.5) / n0, Ahi / (2 * n0)) for k in range(n0)]
    nbox = 0; worst = -1e9
    while stack:
        aj, w = stack.pop()
        al = alpha_star(min(aj, Ac), Ac)
        q = mixture(min(aj, Ac), al, Ac)
        # box must be covered around the centre actually used
        ajr = float(np.round(min(aj, Ac) * 2**40)) / 2**40
        # inflate: absorbs float rounding in box centres/half-widths, so the
        # arb boxes cover [0, Ahi] without gaps
        wr = (w + abs(aj - ajr)) * (1 + 1e-9) + 1e-12
        u = max(box_upper(q, arb(ajr), arb(wr)), box_upper(q, Ac_b, W_b))
        nbox += 1
        if u < lower:
            worst = max(worst, float(arb(u).mid()) - float(arb(lower).mid()))
            continue
        if w < wmin:
            return False, nbox, worst
        stack += [(aj - w / 2, w / 2), (aj + w / 2, w / 2)]
    return True, nbox, worst


if __name__ == "__main__":
    A0, A1 = float(sys.argv[1]), float(sys.argv[2])
    W = float(sys.argv[3]) if len(sys.argv) > 3 else 1e-3
    A = A0; t0 = time.time(); ncell = 0
    while A < A1:
        Ahi = min(A + W, A1)
        lower = mutual_info_lower(ref_input(A))
        ok, nb, worst = certify_cell(A, Ahi, lower)
        if ok:
            ncell += 1
            print(f"OK [{A:.10f},{Ahi:.10f}] boxes={nb} margin={-worst:.3e} t={time.time()-t0:.0f}", flush=True)
            A = Ahi; W *= 1.25
        else:
            W /= 2
            if W < 1e-7:
                raise SystemExit(f"FAIL near A={A}")
    print(f"CERTIFIED [{A0},{A1}] cells={ncell} time={time.time()-t0:.0f}s")
