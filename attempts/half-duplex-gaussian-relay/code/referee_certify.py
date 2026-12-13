"""Referee re-certification (2026-12-13) of Claim 6 of
2026-12-12-claude-opus-5-5-finite-snr-switching-gain.md.

Written independently of certify_gap.py; only the constellation file is shared.
Real model, nats internally.  python-flint (Arb) ball arithmetic, prec 128 bits.

(1) C_rand lower bound (DF, relay input V=(S,X_r), source N(0,1/g) in L slots, silent in T):
      C_rand >= min{ g c(a/g),  g c(d/g) + I(V;Y) },   I(V;Y) >= I(V;Q(Y))
    with a quantiser Q whose cell edges are OFFSET from the attempt's (edges at
    -span + w/2 + j w), different span and width, and with cell probabilities computed
    as Phi differences on whichever side gives no cancellation.
(2) C_det at d=0 is the exact two-sided value max_g min{g c(a/g), (1-g) c(r/(1-g))}
    (certified by an Arb sign change of F-G on a rational bracket).
(3) C_det at d>0: cut-set bound with known schedule (referee's own derivation; same as the
    attempt's Claim 3 unrelaxed form)
      F(g) = g c((a+d)/g) + (1-g) c(d/(1-g)),   G(g) = g c(d/g) + (1-g) c((sqrt d+sqrt r)^2/(1-g))
    bounded rigorously on a rational partition of [0,1] using monotonicity of u c(z/u) in u.

Usage: python referee_certify.py constellation.npz a d r g width
"""
import sys
from fractions import Fraction
import numpy as np
from flint import arb, fmpq, ctx

ctx.prec = 128
LN2 = arb(2).log()


def c(z):
    return (1 + z).log() / 2


def Phi(z):          # P(N <= z)
    return (-z / arb(2).sqrt()).erfc() / 2


def Qt(z):           # P(N > z)
    return (z / arb(2).sqrt()).erfc() / 2


def negxlogx(v):
    assert v > 0, v  # certified positive ball, else log undefined
    return -v * v.log()


def fq(x):
    f = Fraction(x)  # exact dyadic value of the float
    return fmpq(f.numerator, f.denominator)


def lower_rand(xs, ws, a, d, r, g, width):
    gq = fmpq(*g)
    W = [Fraction(float(w)) for w in ws]
    S = sum(W)
    one_minus_g = 1 - Fraction(*g)
    pk = [fmpq((w / S * one_minus_g).numerator, (w / S * one_minus_g).denominator) for w in W]
    xk = [fq(float(x)) for x in xs]
    assert sum(pk, fmpq(0)) + gq == 1
    power = sum((p * x * x for p, x in zip(pk, xk)), fmpq(0))
    assert power <= fmpq(*r), float(power)
    ga = arb(gq)
    vL = 1 + arb(fmpq(*d)) / ga
    sL = vL.sqrt()
    comps = [(ga, arb(0), sL)] + [(arb(p), arb(x), arb(1)) for p, x in zip(pk, xk)]
    span = max(abs(float(x)) for x in xs) + 15.0
    span = max(span, 16 * float(sL.mid()))
    wq = Fraction(width).limit_denominator(1000)
    start = Fraction(-span).limit_denominator(1000) + wq / 2
    m = int((2 * span) / float(wq)) + 1
    edges = [start + j * wq for j in range(m + 1)]
    E = [arb(fmpq(e.numerator, e.denominator)) for e in edges]
    ncell = len(E) + 1
    P = [arb(0)] * ncell
    Hc = arb(0)
    for (pv, mu, s) in comps:
        z = [(e - mu) / s for e in E]
        muf = float(mu.mid())
        probs = [Phi(z[0])]
        for j in range(len(E) - 1):
            if float(edges[j]) >= muf:
                probs.append(Qt(z[j]) - Qt(z[j + 1]))
            else:
                probs.append(Phi(z[j + 1]) - Phi(z[j]))
        probs.append(Qt(z[-1]))
        Hc += pv * sum((negxlogx(q) for q in probs), arb(0))
        for j in range(ncell):
            P[j] += pv * probs[j]
    HQ = sum((negxlogx(q) for q in P), arb(0))
    IVQ = HQ - Hc
    A = ga * c(arb(fmpq(*a)) / ga)
    Dst = ga * c(arb(fmpq(*d)) / ga) + IVQ
    return A, Dst, float(power), ncell


def ed(u, z):
    if u == 0:
        return arb(0)
    u = arb(u)
    return u * c(arb(z) / u)


def det_exact_d0(a, r):
    a, r = fmpq(*a), fmpq(*r)
    F = lambda g: ed(g, a)
    G = lambda g: ed(1 - g, r)
    lo, hi = fmpq(1, 10**9), fmpq(10**9 - 1, 10**9)
    for _ in range(140):
        mid = (lo + hi) / 2
        if F(mid) < G(mid):
            lo = mid
        elif F(mid) > G(mid):
            hi = mid
        else:
            break
    assert F(lo) < G(lo) and F(hi) > G(hi)
    lower = max(F(lo).lower(), G(hi).lower())          # C_det >= min(F,G) at lo or hi
    upper = min(F(hi).upper(), G(lo).upper())          # monotone bracket argument
    return lower, upper, float(lo)


def det_upper(a, d, r, N=8000):
    a, d, r = fmpq(*a), fmpq(*d), fmpq(*r)
    rr = (arb(d).sqrt() + arb(r).sqrt()) ** 2
    best = None
    for i in range(N):
        gl, gh = fmpq(i, N), fmpq(i + 1, N)
        Fc = ed(gh, a + d) + ed(1 - gl, d)
        Gc = ed(gh, d) + (arb(0) if gl == 1 else (1 - arb(gl)) * c(rr / (1 - arb(gl))))
        m = min(Fc.upper(), Gc.upper())
        best = m if best is None else max(best, m)
    return best


def frac(s):
    f = Fraction(s)
    return (f.numerator, f.denominator)


if __name__ == "__main__":
    f = np.load(sys.argv[1])
    a, d, r, g = (frac(s) for s in sys.argv[2:6])
    width = float(sys.argv[6])
    A, Dst, pw, nc = lower_rand(f["x"], f["p"], a, d, r, g, width)
    print(f"a={sys.argv[2]} d={sys.argv[3]} r={sys.argv[4]} g={sys.argv[5]} width={width} cells={nc} power={pw:.6f}")
    print("  relay cut  (bits):", (A / LN2).str(12))
    print("  dest  cut  (bits):", (Dst / LN2).str(12))
    lbr = A if A.upper() < Dst.lower() else (Dst if Dst.upper() < A.lower() else None)
    lb = min(A.lower(), Dst.lower())
    if d == (0, 1):
        lo, up, gst = det_exact_d0(a, r)
        print(f"  C_det in [{(arb(lo)/LN2).str(12)}, {(arb(up)/LN2).str(12)}] bits, crossing g ~ {gst:.9f}")
        ub = up
    else:
        ub = det_upper(a, d, r)
        print(f"  C_det <= {(arb(ub)/LN2).str(12)} bits (cut-set, 8000 rational cells)")
    gap = (arb(lb) - arb(ub)) / LN2
    print(f"  CERTIFIED  C_rand - C_det >= {gap.lower()}  bits")
