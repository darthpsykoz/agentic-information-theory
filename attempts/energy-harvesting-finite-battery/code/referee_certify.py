"""Rigorous two-sided bounds on C(q) for the unit-battery binary EH channel (referee, 2026-12-14).

Independent of the audited attempt's verify_q_half.py / q_half_certificate.json: candidate
flows come from referee_solver.py (float64), all inequalities are then checked with Arb ball
arithmetic (python-flint, outward rounding handled by Arb) on EXACT rational data.

Route (single boosted program with N prefix slots, m = N + 1, r = 1 - q, eps = r^m):

  UPPER.  For any positive law u on {1..N, *} and beta = e^{-x} in (0,1), if the longest path
          (Bellman recursion over prefix schedules) of the scores
              (r^i - r^j) [ln((r^i - r^j)/u_j) + j ln beta]            (edge i -> j <= N)
              r^i [ln(r^i/(u_*(1 - beta))) + m ln beta]                 (stop at *)
          from vertex 0 is < 0, then b_N < x, hence C < x (b_N >= C).
  LOWER.  For an explicit prefix flow, if F(x) = I(S;Z) - x E l(Z) - s ln(1 - e^{-x}) > 0 then
          b_N > x (geometric extra wait attains F).  The attempt's Claim 2 (re-derived in the
          referee report) gives C >= b_N - delta_N with
              delta_N = eps/(1-eps) [ln 2 + q (1 - ln eps + ln(1/q))]   (nats).

  Also a stand-alone physical lower bound (reset program, forced attempt at L, restart on
  failure) that does not use Claim 2, and a dual upper bound on the reset program itself
  (used to test the printed lower-bound column of Shemuel-Sabag-Permuter, Table I).

Usage: python referee_certify.py [q_num/q_den] [N]
"""

import math
import sys
import warnings
from fractions import Fraction

import numpy as np
from flint import arb, ctx, fmpq

from referee_solver import BoostedProgram, ResetProgram

warnings.filterwarnings("ignore")
ctx.prec = 256
LN2 = arb.const_log2()


def Q(x):
    f = Fraction(x)
    return fmpq(f.numerator, f.denominator)


def A(x):
    return arb(Q(x)) if not isinstance(x, (arb, fmpq)) else arb(x)


def exact_transitions(prog, flow, drop=1e-15):
    """Exact rational row-stochastic transitions from a float flow (tiny edges dropped)."""
    flow = np.maximum(flow, 0.0)
    trans = {}
    for i in range(prog.sink):
        sel = np.nonzero(prog.I == i)[0]
        tot = flow[sel].sum()
        if tot <= 0:
            continue
        keep = [e for e in sel if flow[e] / tot > drop]
        main = max(keep, key=lambda e: flow[e])
        row = {int(e): Q(flow[e] / tot) for e in keep if e != main}
        row[int(main)] = fmpq(1) - sum(row.values(), fmpq(0))
        assert all(v > 0 for v in row.values())
        trans[i] = row
    return trans


def flow_quantities(prog, trans, qq):
    """Arb evaluation of output law p (by J index), conditional-entropy term, from exact data."""
    r = fmpq(1) - qq
    rho = [fmpq(0)] * (prog.sink + 1)
    rho[0] = fmpq(1)
    p = [arb(0)] * prog.n_out
    negHcond = arb(0)
    for i in range(prog.sink):
        if rho[i] == 0 or i not in trans:
            continue
        for e, P in trans[i].items():
            j = int(prog.J[e])
            fl = rho[i] * P
            rho[min(j, prog.sink)] += fl
            if j <= prog.sink and not (isinstance(prog, BoostedProgram) and j == prog.N + 1):
                w = r ** i - r ** j
            else:
                w = r ** i  # boosted terminal edge
            wa = arb(w)
            p[j] += arb(fl) * wa
            negHcond += arb(fl) * wa * wa.log()
    return p, negHcond


def boosted_primal(prog, trans, qq, x):
    p, negHcond = flow_quantities(prog, trans, qq)
    IZ = negHcond - sum((pj * pj.log() for pj in p if pj > 0), arb(0))
    El = sum((arb(j) * p[j] for j in range(len(p))), arb(0))
    s = p[-1]
    x = arb(x)
    return IZ - x * El - s * (-(-x).expm1()).log()


def boosted_dual(prog, u, qq, beta):
    """Longest-path value for the reference law u (dict j -> fmpq, j = N+1 is '*')."""
    r = fmpq(1) - qq
    N, m = prog.N, prog.m
    lb = arb(beta).log()
    val = [None] * (N + 1)
    for i in range(N, -1, -1):
        wi = arb(r ** i)
        best = wi * ((wi / (arb(u[N + 1]) * (1 - arb(beta)))).log() + m * lb)
        for j in range(i + 1, N + 1):
            w = arb(r ** i - r ** j)
            best = best.max(w * ((w / arb(u[j])).log() + j * lb) + val[j])
        val[i] = best
    return val[0]


def reset_rate(prog, trans, qq):
    """Rate (nats) of the reset strategy defined by exact transitions."""
    r = fmpq(1) - qq
    L = prog.L
    p, negHcond = flow_quantities(prog, trans, qq)
    info = negHcond - sum((pj * pj.log() for pj in p if pj > 0), arb(0))
    cost = sum((arb(j) * p[j] for j in range(len(p))), arb(0)) + arb(L * r ** L)
    return info / cost


def reset_dual(prog, u, ufail, qq, x):
    """Upper bound on max_S [D(W_S||u) - x E_S duration]; < 0 certifies reset optimum < x."""
    r = fmpq(1) - qq
    L = prog.L
    x = arb(x)
    rL = arb(r ** L)
    val = [None] * (L + 1)
    val[L] = rL * ((rL / arb(ufail)).log() - x * L)  # failure symbol, same for all schedules
    for i in range(L - 1, -1, -1):
        best = None
        for j in range(i + 1, L + 1):
            w = arb(r ** i - r ** j)
            sc = w * ((w / arb(u[j])).log() - x * j) + val[j]
            best = sc if best is None else best.max(sc)
        val[i] = best
    return val[0]


def normalise(vals):
    tot = sum(vals.values(), fmpq(0))
    return {k: v / tot for k, v in vals.items()}


def fmt(a, digits, up):
    """Outward-rounded decimal string of a real ball."""
    scale = 10 ** digits
    if up:
        v = (a * scale).upper().ceil().unique_fmpz()
    else:
        v = (a * scale).lower().floor().unique_fmpz()
    v = int(v)
    s = str(abs(v)).rjust(digits + 1, "0")
    return ("-" if v < 0 else "") + s[:-digits] + "." + s[-digits:]


def certify_capacity(qq, N, margin_nats=(1e-16, 1e-15, 1e-14, 1e-13, 1e-12, 1e-11, 1e-10)):
    q = float(qq)
    prog = BoostedProgram(q, N)
    flow, xf = prog.solve(outer=7)
    trans = exact_transitions(prog, flow)
    # output law of the float solution as the dual reference
    pf = prog.A @ flow
    u = normalise({j: Q(max(pf[j], 1e-300)) for j in range(1, N + 2)})
    eps = arb(fmpq(1) - qq) ** (N + 1)
    qa = arb(qq)
    delta = eps / (1 - eps) * (LN2 + qa * (1 - eps.log() + (1 / qa).log()))
    lower = upper = None
    for mg in margin_nats:
        if upper is None:
            beta = Q(math.exp(-(xf + mg)))
            if boosted_dual(prog, u, qq, beta) < 0:
                upper = -arb(beta).log()
        if lower is None:
            xlo = Q(xf - mg)
            if boosted_primal(prog, trans, qq, xlo) > 0:
                lower = arb(xlo) - delta
    return xf, lower, upper, delta


def certify_reset_value(qq, L, side):
    """side='lower': rigorous lower bound on the reset optimum (a physical achievable rate);
    side='upper': rigorous upper bound on the reset optimum (dual)."""
    q = float(qq)
    prog = ResetProgram(q, L)
    flow, xf = prog.solve(outer=7)
    if side == "lower":
        return reset_rate(prog, exact_transitions(prog, flow), qq)
    pf = prog.A @ flow
    raw = {j: Q(max(pf[j], 1e-300)) for j in range(1, L + 1)}
    raw[0] = Q(float((1 - q) ** L))  # failure symbol weight
    u = normalise(raw)
    for mg in (1e-12, 1e-10, 1e-8, 1e-6, 1e-4):
        x = Q(xf + mg)
        if reset_dual(prog, u, u[0], qq, x) < 0:
            return arb(x)
    return None


if __name__ == "__main__":
    qq = fmpq(*map(int, sys.argv[1].split("/"))) if len(sys.argv) > 1 else fmpq(1, 2)
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    xf, lo, hi, delta = certify_capacity(qq, N)
    print(f"q = {qq}, N = {N}: float b_N = {xf / math.log(2):.16f} bits; delta_N = {delta.upper()}")
    print("C(q) > ", fmt(lo / LN2, 15, up=False) if lo is not None else "not certified")
    print("C(q) < ", fmt(hi / LN2, 15, up=True) if hi is not None else "not certified")
    if lo is not None and hi is not None:
        print("certified width (bits) <", fmt((hi - lo) / LN2, 18, up=True))
