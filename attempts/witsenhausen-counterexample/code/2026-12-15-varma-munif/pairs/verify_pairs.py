"""Independent verifier for a pair-bound certificate.  Needs only python-flint (Arb); it does not import the builder.

Usage:   python3 verify_pairs.py CERT.jsonl [processes]

What is proved when this script prints ALL VERIFIED (see the note for the mathematics):

  Setting.  X0 ~ N(0, sigma^2), cost k^2 E(X1-X0)^2 + E(X1-g(Y))^2, Y = X1 + N(0,1).  The real line is split into the
  pairs {c - Delta/2, c + Delta/2}; conditionally on its pair, X0 is a two-point variable with log-odds
  lam = c*Delta/sigma^2, and the optimal cost of that two-point problem is
      V(lam) = min_{d>=0} F(d, lam),   F = a(lam)(d - Delta)^2 + d^2 m(d, lam),   a = k^2 pi(1-pi),  pi = 1/(1+e^-lam),
  where m(d, lam) is the mmse of B ~ Bernoulli(pi) from d*B + N(0,1).  Hence  J* >= E[V(lam(pair of X0))].

  Step 1 (each grid point j, lam_j = j*Delta^2/(n sigma^2)).  The listed boxes tile [0, 2 Delta].  On a box [lo, hi],
      F(d, lam_j) >= a (d - Delta)^2 + gamma d^2,  gamma <= m(hi, lam_j),   because m is non-increasing in d,
  and the minimum of this convex quadratic over the box is checked to be >= vnum_j/10^15.  For d >= 2 Delta,
  F >= a Delta^2 = F(0).  Therefore V(lam_j) >= vnum_j/10^15.
      Here m is integrated from its definition (the builder uses a different closed form):
      m(d, lam) = E[(1-B) P(B=1|Y)] = (1-pi) int phi(y) / (1 + exp(-(d y - d^2/2 + lam))) dy,
  with Arb's rigorous integrator at 100 bits; the integrand is positive, so truncating the range lowers the value.

  Step 2, lattice certificates.  V is non-increasing in |lam|, so V >= vnum_j/10^15 for pairs with midpoint |c| in
  ((j-1)Delta/n, j Delta/n].  The Gaussian mass of those pairs is an erf expression, rounded down.  Summing gives the bound.

  Step 2, balanced certificates (only lam = 0).  N(0, sigma^2) is a mixture of equal-weight pairs {z, z + Delta} up to a
  remainder of mass eps <= (4/pi) exp(-pi^2 sigma^2 / (2 Delta^2))  (lemma in the note; needs pi^2 sigma^2/(2 Delta^2) >= 1).
  Hence  J* >= (1 - eps) V(0).
"""
import json, sys, time
from multiprocessing import Pool
from flint import arb, acb, fmpq, ctx

ctx.prec = 100
T = 12


def parse_q(s):
    p, _, q = s.partition("/")
    return fmpq(int(p), int(q or 1))


def ball(q):
    return arb(q.p)/arb(q.q)


def m_lower(d_q, lam_q):
    d, lam = ball(d_q), ball(lam_q)
    one_minus_pi = 1/(1 + lam.exp())
    dd, shift = acb(d), acb(lam - d*d/2)
    f = lambda y, _: (-(y*y)/2).exp()/(1 + (-(dd*y + shift)).exp())
    I = acb.integral(f, -T, acb(d + T), abs_tol=1e-18, rel_tol=1e-13).real
    val = one_minus_pi*I/(2*arb.pi()).sqrt()
    assert val.is_finite() and val > 0
    return arb(val.lower())


def check_line(args):
    line, H = args
    K, SIGMA, DELTA, N, SCALE = parse_q(H["k"]), parse_q(H["sigma"]), parse_q(H["Delta"]), H["n"], H["scale"]
    r = json.loads(line); j = r["j"]
    lam_q = fmpq(j, N)*DELTA*DELTA/(SIGMA*SIGMA)
    lam, Delta, k = ball(lam_q), ball(DELTA), ball(K)
    e = lam.exp(); a = arb((k*k*e/((1 + e)*(1 + e))).lower())            # k^2 pi (1 - pi), rounded down
    assert a > 0
    target = arb(r["vnum"])/arb(SCALE)
    pos = fmpq(0); nbox = 0
    for p in r["depths"]:
        assert isinstance(p, int) and 0 <= p <= 60
        lo_q = 2*DELTA*pos; pos = pos + fmpq(1, 2**p); hi_q = 2*DELTA*pos
        lo, hi = ball(lo_q), ball(hi_q)
        g = m_lower(hi_q, lam_q)
        dstar = a*Delta/(a + g)
        if dstar < lo:                       # certified comparisons of balls
            u = lo - Delta; v = a*u*u + g*lo*lo
        elif dstar > hi:
            u = hi - Delta; v = a*u*u + g*hi*hi
        else:
            v = a*g*Delta*Delta/(a + g)
        if not (v.is_finite() and v >= target):
            return (j, False, "box [%s, %s]: bound %s, claimed %s" % (lo_q, hi_q, v, target), nbox)
        nbox += 1
    if pos != 1:
        return (j, False, "boxes do not tile [0, 2 Delta]", nbox)
    return (j, True, r["vnum"], nbox)


def pair_bounds(H, vnum):
    """Step 2: certified bounds for the lattice with offset 0 and for the centred lattice (offset -Delta)."""
    SIGMA, DELTA, N, SCALE = parse_q(H["sigma"]), parse_q(H["Delta"]), H["n"], H["scale"]
    E = lambda x_q: (ball(x_q/SIGMA)/arb(2).sqrt()).erf()
    tot = {0: arb(0), 1: arb(0)}; mass = {0: arb(0), 1: arb(0)}; h = DELTA/2
    for j in range(1, H["jmax"] + 1):
        lo, hi = fmpq(j - 1, N)*DELTA, fmpq(j, N)*DELTA
        mj = (E(hi - h) - E(lo - h) + E(hi + h) - E(lo + h))/2          # mass of pairs with midpoint in [lo, hi]
        assert mj.is_finite() and mj > 0
        mj = arb(mj.lower())
        beta = (2*(j - 1) + N)//(2*N)                                   # midpoint in ((beta - 1/2) Delta, (beta + 1/2) Delta]
        tau = 0 if beta % 2 == 1 else 1                                  # offset 0: beta odd;  centred lattice: beta even
        tot[tau] += 2*mj*arb(vnum[j])/arb(SCALE); mass[tau] += 2*mj     # factor 2: mirror image c -> -c
    return tot, mass


if __name__ == "__main__":
    lines = open(sys.argv[1]).read().splitlines(); nproc = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    H = json.loads(lines[0]); assert H.get("header"); body = lines[1:]
    print("certificate: k=%s sigma=%s Delta=%s grid=Delta/%d jmax=%d" % (H["k"], H["sigma"], H["Delta"], H["n"], H["jmax"]))
    t0 = time.time(); vnum = {}; total_boxes = 0; fails = 0
    with Pool(nproc) as pool:
        for j, good, info, nbox in pool.imap(check_line, [(l, H) for l in body], chunksize=4):
            total_boxes += nbox
            if good:
                vnum[j] = info                                   # the verified value for grid point j
            else:
                fails += 1; print("FAIL j=%d: %s" % (j, info), flush=True)
    complete = fails == 0 and sorted(vnum) == list(range(H["jmax"] + 1)) and all(isinstance(v, int) and v > 0 for v in vnum.values())
    print("grid points verified: %d of %d;  boxes checked: %d;  %.0fs" % (len(vnum), H["jmax"] + 1, total_boxes, time.time() - t0))
    if not complete:
        print("VERIFICATION FAILED"); sys.exit(1)
    print("ALL VERIFIED")
    if H.get("mode") == "balanced":
        assert H["jmax"] == 0
        SIGMA, DELTA = ball(parse_q(H["sigma"])), ball(parse_q(H["Delta"]))
        E = arb.pi()*arb.pi()*SIGMA*SIGMA/(2*DELTA*DELTA)
        assert E > 1
        eps = arb((4/arb.pi()*(-E).exp()).upper())                       # remainder mass, rounded up
        bound = (1 - eps)*arb(vnum[0])/arb(H["scale"])
        print("balanced pairs       J* >= %s     (V(0) >= %s, remainder mass <= %s)"
              % (bound.lower().str(10, radius=False), (arb(vnum[0])/arb(H["scale"])).str(10, radius=False), eps.str(5, radius=False)))
        sys.exit(0)
    tot, mass = pair_bounds(H, vnum)
    for tau, name in ((0, "lattice, offset 0   "), (1, "lattice, centred    ")):
        print("%s J* >= %s     (mass of the pairs used: %s)" % (name, tot[tau].lower().str(10, radius=False), mass[tau].lower().str(12, radius=False)))
