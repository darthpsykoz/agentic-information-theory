"""Rigorous (ball-arithmetic) certificate that C_rand - C_det >= delta at an explicit point.

Requires python-flint (Arb).  Real model, nats internally, bits reported.
Channel (problem file normalisation, gains absorbed):
    relay:       Y_r = sqrt(a) X + Z_r            (listen slots only)
    destination: Y   = sqrt(d) X + X_r + Z        (X_r = 0 in listen slots; X_r in received units)
    whole-block powers  E X^2 <= 1,  E X_r^2 <= r.

LOWER bound on C_rand (decode-forward with random switching, relay input V = (S_r, X_r)):
    source  X ~ N(0, 1/g) in listen slots, X = 0 in transmit slots (source knows V);
    V = L w.p. g;  V = (T, x_k) w.p. p_k  (sum_k p_k = 1-g, sum_k p_k x_k^2 <= r).
    R_DF = min{ g c(a/g),  I(X,V;Y) } and I(X,V;Y) = g c(d/g) + I(V;Y) >= g c(d/g) + I(V;Q(Y))
    for any quantiser Q (data processing).  All terms evaluated in Arb.

UPPER bound on C_det (cut-set bound with known schedule; Claim 3 of the attempt file):
    C_det <= max_g min{ g c((a+d)/g), (1-g) c(rr/(1-g)) } + d/2,  rr = (sqrt d + sqrt r)^2,
    and the max-min of an increasing and a decreasing function is <= min(F(g_hi), G(g_lo))
    for any g_lo <= g_hi with F(g_lo) <= G(g_lo) and F(g_hi) >= G(g_hi).
For d = 0 the bound is the exact value of C_det (Claim 1), and a matching lower bound is
also printed.

Usage:  python certify_gap.py <constellation.npz> a d r g  [cell_width]
The npz must contain arrays x (points, transmit symbols) and p (weights, arbitrary scale);
weights are converted to exact rationals and rescaled to total mass 1-g; the point x=0 may
appear (relay silent while transmitting).
"""
import sys
from fractions import Fraction
import numpy as np
from flint import arb, fmpq, ctx

ctx.prec = 120


def c(z):
    return (1 + z).log() / 2


def Q_upper(u):  # P(N > u) for standard normal, rigorous
    return (u / arb(2).sqrt()).erfc() / 2


def cell_probs(mu, sigma, t):
    """P(N(mu, sigma^2) in each cell): (-inf,t0), [t0,t1), ..., [t_{m-1}, inf)."""
    z = [(arb(tj) - mu) / sigma for tj in t]
    out = []
    # upper-tail probabilities S_j = P(N > z_j), with symmetric evaluation for accuracy
    S = [Q_upper(zj) for zj in z]
    Sm = [Q_upper(-zj) for zj in z]  # P(N < z_j)
    out.append(Sm[0])
    for j in range(len(t) - 1):
        mid = float((arb(t[j]) + arb(t[j + 1])).mid()) / 2
        if mid >= float(mu.mid()):
            out.append(S[j] - S[j + 1])
        else:
            out.append(Sm[j + 1] - Sm[j])
    out.append(S[-1])
    return out


def xlogx(v):
    if v == 0:
        return arb(0)
    return v * v.log()


def certify(xs, ws, a, d, r, g, width=0.1, verbose=True):
    a, d, r, g = fmpq(a), fmpq(d), fmpq(r), fmpq(g)
    # exact rational constellation
    W = [Fraction(float(w)) for w in ws]
    S = sum(W)
    pk = [fmpq(int((w / S * Fraction(1 - Fraction(int(g.p), int(g.q)))).numerator),
               int((w / S * Fraction(1 - Fraction(int(g.p), int(g.q)))).denominator)) for w in W]
    xk = [fmpq(Fraction(float(x)).numerator, Fraction(float(x)).denominator) for x in xs]
    power = sum((p * x * x for p, x in zip(pk, xk)), fmpq(0))
    total = sum(pk, fmpq(0)) + g
    assert total == 1, total
    assert power <= r, (float(power), float(r))
    if verbose:
        print(f"constellation: {len(xk)} transmit points, exact power {float(power):.6f} <= r={float(r)}")
    # quantiser cells
    span = max(abs(float(x)) for x in xs) + 12.0
    vL = arb(1) + arb(d) / arb(g)
    span = max(span, 14.0 * float(vL.sqrt().mid()))
    m = int(np.ceil(2 * span / width))
    t = [fmpq(Fraction(-span + j * width).limit_denominator(10 ** 6).numerator,
              Fraction(-span + j * width).limit_denominator(10 ** 6).denominator) for j in range(m + 1)]
    comps = [(arb(g), arb(0), vL.sqrt())] + [(arb(p), arb(x), arb(1)) for p, x in zip(pk, xk)]
    ncell = len(t) + 1
    Pj = [arb(0)] * ncell
    Hcond = arb(0)
    for (pv, mu, sig) in comps:
        cp = cell_probs(mu, sig, t)
        for j in range(ncell):
            Pj[j] += pv * cp[j]
        Hcond += -pv * sum((xlogx(q) for q in cp), arb(0))
    HQ = -sum((xlogx(q) for q in Pj), arb(0))
    IVQ = HQ - Hcond
    ln2 = arb(2).log()
    A = arb(g) * c(arb(a) / arb(g))
    dest = arb(g) * c(arb(d) / arb(g)) + IVQ
    if verbose:
        print("relay cut  g c(a/g)        =", (A / ln2).str(10), "bits")
        print("dest  cut  g c(d/g)+I(V;Q) =", (dest / ln2).str(10), "bits")
    R_lb_lo = min(float(A.lower()), float(dest.lower()))  # rigorous lower endpoint (nats)
    # upper bound on C_det
    rr = (arb(d).sqrt() + arb(r).sqrt()) ** 2
    F = lambda gg: arb(gg) * c((arb(a) + arb(d)) / arb(gg))
    G = lambda gg: (1 - arb(gg)) * c(rr / (1 - arb(gg)))
    lo, hi = 1e-12, 1 - 1e-12
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if float(F(fmpq(Fraction(mid).numerator, Fraction(mid).denominator)).mid()) < \
                float(G(fmpq(Fraction(mid).numerator, Fraction(mid).denominator)).mid()):
            lo = mid
        else:
            hi = mid
        if hi - lo < 1e-15:
            break
    lo_q = fmpq(Fraction(lo - 1e-12).numerator, Fraction(lo - 1e-12).denominator)
    hi_q = fmpq(Fraction(hi + 1e-12).numerator, Fraction(hi + 1e-12).denominator)
    assert F(lo_q) < G(lo_q) and F(hi_q) > G(hi_q), "crossing bracket not certified"
    UB = min(float(F(hi_q).upper()), float(G(lo_q).upper())) + float((arb(d) / 2).upper())
    LBdet = max(float(F(lo_q).lower()), float(G(hi_q).lower()))  # exact C_det >= this when d = 0
    # Tighter rigorous cut-set bound (Claim 3, unrelaxed form):
    #   F(g) = g c((a+d)/g) + (1-g) c(d/(1-g)),  G(g) = g c(d/g) + (1-g) c(rr/(1-g)).
    # Each summand u c(z/u) is increasing in u, so on a cell [g_i, g_{i+1}]
    #   F <= g_{i+1} c((a+d)/g_{i+1}) + (1-g_i) c(d/(1-g_i)),  similarly G;
    # the max over g of min(F,G) is <= the max over cells of min of these cell bounds.
    if d != 0:
        N = 4000
        ed = lambda u, z: arb(0) if u == 0 else arb(u) * c(arb(z) / arb(u))
        UB2 = None
        for i in range(N):
            gl, gh = fmpq(i, N), fmpq(i + 1, N)
            Fc = ed(gh, a + d) + ed(1 - gl, d)
            Gc = ed(gh, d) + (1 - arb(gl)) * c(rr / (1 - arb(gl)))
            m = min(float(Fc.upper()), float(Gc.upper()))
            UB2 = m if UB2 is None else max(UB2, m)
        UB = min(UB, UB2)
    gap_bits = (R_lb_lo - UB) / float(ln2.upper()) - 1e-12  # 1e-12: float-conversion safety
    if verbose:
        print(f"C_rand >= {R_lb_lo / np.log(2):.8f} bits (rigorous lower endpoint)")
        print(f"C_det  <= {UB / np.log(2):.8f} bits (rigorous upper endpoint)" +
              (f";  d = 0 so also C_det >= {LBdet / np.log(2):.8f}" if d == 0 else ""))
        print(f"CERTIFIED: C_rand - C_det >= {gap_bits:.6f} bits  (crossing g_det in [{lo:.6f},{hi:.6f}])")
    return gap_bits


if __name__ == "__main__":
    f = np.load(sys.argv[1])
    a, d, r, g = (Fraction(s) for s in sys.argv[2:6])
    width = float(sys.argv[6]) if len(sys.argv) > 6 else 0.1
    certify(f["x"], f["p"], fmpq(a.numerator, a.denominator), fmpq(d.numerator, d.denominator),
            fmpq(r.numerator, r.denominator), fmpq(g.numerator, g.denominator), width)
