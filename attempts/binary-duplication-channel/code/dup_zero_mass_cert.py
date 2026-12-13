#!/usr/bin/env python3
"""Certify that the capacity-achieving run-length law has EXACTLY zero mass at a run length r0,
for every p in a closed interval [A, B], for the geometric binary duplication channel
W_p(s|r) = C(s-1,r-1) q^r p^(s-r), q = 1-p.  All quantities in nats.

Certificate for one cell [a, b] (consecutive grid points, exact rationals):
  * trial P0 := exact-rational normalisation of a float optimum at b (as in dup_certify.certify);
    V_p := P0 W_p, mu0 := E_{P0} R.
  * U_a >= c(a) >= c(p)          (dual bound at a; c is nonincreasing in p)
    L_b <= F(P0,b) <= F(P0,p)    (fixed-prior rates are nonincreasing in p; data processing)
    => delta := mu0 (U_a - L_b) >= D(V_p || Q*_p)  for every p in [a,b]   (chain rule + KKT)
  * M >= sup_s W_p(s|r0)/V_p(s)  uniformly on the cell (monotonicity in p of each ratio term)
  * Dsup >= D(W_p(.|r0) || V_p) on the cell (arb evaluation on p-balls covering [a,b])
  * Lemma: D(W||Q*) <= D(W||V) + 2 sqrt(M delta) when W <= M V and M delta <= 1.
  * If Dsup + 2 sqrt(M delta) < r0 * L_b <= r0 c(p), the KKT equality D(W_r0||Q*) = c r0, which
    holds at every positive-mass input, fails, so P*_p(r0) = 0 for every optimizer at every p.

Usage: python3 dup_zero_mass_cert.py r0 A B STEP_DENOM    (grid A..B in steps 1/STEP_DENOM)
       e.g. python3 dup_zero_mass_cert.py 2 9/10 19/20 1000
"""
import sys, os, math, json, time
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from flint import arb, fmpq, ctx
from dup_certify import ipm, certify

ctx.prec = 128
LN2 = arb(2).log()


def rationalise(P_float):
    keep = [(i + 1, Fraction(float(x))) for i, x in enumerate(P_float) if x > 1e-30]
    tot = sum(f for _, f in keep)
    return {r: f / tot for r, f in keep}


def A(fr):
    return arb(fmpq(fr.numerator, fr.denominator))


def ratio_bound(P0, r0, a, b, S):
    """M >= sup_{s>=r0, p in [a,b]} W_p(s|r0) / sum_r P0(r) W_p(s|r).
    W_p(s|r)/W_p(s|r0) = [C(s-1,r-1)/C(s-1,r0-1)] (q/p)^(r-r0); (q/p) decreases in p, so each
    term is minimised at p=b for r>r0 and at p=a for r<r0.  For s > S the denominator is bounded
    below by its smallest-index r>r0 term, which is increasing in s (checked: r>r0)."""
    qa, qb = 1 - a, 1 - b
    xa, xb = A(qa / a), A(qb / b)           # q/p at the endpoints
    rs = sorted(P0)
    best = arb(0)
    for s in range(r0, S + 1):
        den = arb(0)
        for r in rs:
            if r > s:
                break
            c = arb(math.comb(s - 1, r - 1)) / math.comb(s - 1, r0 - 1)
            x = xb if r >= r0 else xa
            den += A(P0[r]) * c * x ** (r - r0)
        m = 1 / den
        if m.upper() > best.upper():
            best = arb(m.upper())
    # tail s > S: the denominator is >= any single term r1 > r0 of the support, and
    # C(s-1,r1-1)/C(s-1,r0-1) increases in s; take the best such r1 <= 40
    tail = None
    for r1 in [r for r in rs if r0 < r <= 40]:
        assert S + 1 >= r1
        c = arb(math.comb(S, r1 - 1)) / math.comb(S, r0 - 1)
        t = 1 / (A(P0[r1]) * c * xb ** (r1 - r0))
        if tail is None or t.upper() < tail.upper():
            tail = t
    if tail.upper() > best.upper():
        best = arb(tail.upper())
    return best


def row_div_sup(P0, r0, a, b, nsub, S, Rtrunc):
    """Upper bound on D(W_p(.|r0) || V_p) for all p in [a,b], using V_p >= sum_{r<=Rtrunc} P0 W_p
    and arb balls covering [a,b] by nsub sub-intervals.  Tail s > S handled by the ratio to the
    largest kept support point K: ln(W_r0/V) <= ln(W_r0(s)/(P0(K)W_K(s))), decreasing in s."""
    rs = [r for r in sorted(P0) if r <= Rtrunc]
    K = max(rs)
    worst = None
    for j in range(nsub):
        lo = a + (b - a) * Fraction(j, nsub)
        hi = a + (b - a) * Fraction(j + 1, nsub)
        p = A((lo + hi) / 2)
        p = arb(p.mid(), float((hi - lo) / 2) * (1 + 1e-9))
        p = p.union(A(lo)).union(A(hi))
        q = 1 - p
        # V(s) for s <= S
        V = [arb(0)] * (S + 1)
        for r in rs:
            w = q ** r
            Pr = A(P0[r])
            for s in range(r, S + 1):
                V[s] += Pr * w
                w = w * p * s / (s - r + 1)
        w = q ** r0
        D = arb(0)
        for s in range(r0, S + 1):
            D += w * (w.log() - V[s].log())
            w = w * p * s / (s - r0 + 1)
        # tail mass of W_r0 beyond S is maximised at p = hi (stochastic order); bound it
        ph = A(hi)
        qh = 1 - ph
        # P(S > S) for NegBin(r0, q): P(Bin(S, q) <= r0-1) = sum_{j<r0} C(S,j) q^j p^(S-j)
        tailm = sum(arb(math.comb(S, jj)) * qh ** jj * ph ** (S - jj) for jj in range(r0))
        # log-ratio bound at s = S+1 (decreasing in s for s >= K since K > r0)
        s1 = S + 1
        lr = (arb(math.comb(s1 - 1, r0 - 1)) / math.comb(s1 - 1, K - 1)).log() \
            - A(P0[K]).log() + (K - r0) * (p / q).log()
        lrmax = arb(lr.upper())
        if lrmax > 0:
            D += tailm * lrmax
        if worst is None or D.upper() > worst.upper():
            worst = arb(D.upper())
    return worst


def main():
    r0 = int(sys.argv[1])
    Afr, Bfr = Fraction(sys.argv[2]), Fraction(sys.argv[3])
    den = int(sys.argv[4])
    nsub = int(sys.argv[5]) if len(sys.argv) > 5 else 20
    out = sys.argv[6] if len(sys.argv) > 6 else None
    grid = [Fraction(k, den) for k in range(int(Afr * den), int(Bfr * den) + 1)]
    pts = {}
    t0 = time.time()
    for g in grid:
        pf = float(g)
        Cg = 0.69 * (0.29 + 0.71 * (1 - pf) ** 1.6)
        Rmax = int(min(170, max(45, math.ceil(34 / Cg))))
        P, C, viol = ipm(pf, Rmax)
        cert = certify(g, P)
        P0 = rationalise(P)
        mu0 = sum(Fraction(r) * f for r, f in P0.items())
        pts[g] = dict(P0=P0, mu0=mu0, L=cert['L'] * LN2, U=cert['U'] * LN2)
    t1 = time.time()
    ok_all = True
    rows = []
    for a, b in zip(grid[:-1], grid[1:]):
        Pb = pts[b]
        P0, mu0 = Pb['P0'], Pb['mu0']
        Lb = arb(Pb['L'].lower())
        Ua = arb(pts[a]['U'].upper())
        delta = A(mu0) * (Ua - Lb)
        S = int(40 / float(1 - b)) + 60
        M = ratio_bound(P0, r0, a, b, S)
        Dsup = row_div_sup(P0, r0, a, b, nsub, S, Rtrunc=60)
        Md = M * delta
        assert Md.upper() < 1
        lhs = Dsup + 2 * Md.sqrt()
        margin = r0 * Lb - lhs
        ok = margin.lower() > 0
        ok_all &= ok
        rows.append(dict(a=str(a), b=str(b), mu0=float(mu0), Ua_minus_Lb=float((Ua - Lb).upper()),
                         M=float(M.upper()), Dsup=float(Dsup.upper()), r0Lb=float((r0 * Lb).lower()),
                         margin=float(margin.lower()), ok=ok))
        print(rows[-1], flush=True)
    t2 = time.time()
    print('ALL_OK' if ok_all else 'FAIL', 'r0=%d [%s,%s] step 1/%d cells=%d  t_grid=%.0fs t_cells=%.0fs'
          % (r0, Afr, Bfr, den, len(rows), t1 - t0, t2 - t1), flush=True)
    if out:
        with open(out, 'w') as f:
            json.dump(dict(r0=r0, A=str(Afr), B=str(Bfr), den=den, nsub=nsub, ok=ok_all, cells=rows), f, indent=1)


if __name__ == '__main__':
    main()
