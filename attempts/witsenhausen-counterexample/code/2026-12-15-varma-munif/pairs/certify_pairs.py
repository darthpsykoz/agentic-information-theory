"""Build a certificate for the lattice pair bound of Witsenhausen's counterexample (sigma = 5).

Usage:   python3 certify_pairs.py K DELTA OUT              lattice pairs:  all grid points c_j = j*Delta/200
         python3 certify_pairs.py K DELTA OUT balanced     balanced pairs: the single value lam = 0, tighter tolerance
   e.g.  python3 certify_pairs.py 1/5 67/20 cert_pairs_k0.2.jsonl

Pairs {c - Delta/2, c + Delta/2} with Gaussian weights have log-odds lam = c*Delta/sigma^2.  With
    m(d, lam) = mmse of B ~ Bernoulli(1/(1+e^-lam)) observed as d*B + N(0,1)
              = (1/4) exp(-d^2/8) sech(lam/2) E[ sech((d Z + lam)/2) ],   Z ~ N(0,1),
    F(d, lam) = a(lam) (d - Delta)^2 + d^2 m(d, lam),      a(lam) = k^2 / (4 cosh^2(lam/2)),
the optimal cost of the pair is V(lam) = min_{d >= 0} F(d, lam) = min_{0 <= d <= 2 Delta} F(d, lam).

For every grid value c_j = j*Delta/n this script finds a partition of [0, 2 Delta] into dyadic boxes such that,
on each box [lo, hi],   min_{[lo,hi]} { a (d-Delta)^2 + gamma d^2 } >= V_j,   gamma = lower bound of m(hi, lam_j),
which proves V(lam_j) >= V_j because m is non-increasing in d.  All arithmetic is Arb ball arithmetic (python-flint).
The search is branch and bound; its correctness does not matter, because verify_pairs.py re-checks every box
of the final partition with separate code and a different formula for m.

Output: a header line, then one line per j:  {"j": j, "depths": [...], "vnum": N}   meaning  V(lam_j) >= N/10^15;
the boxes, listed left to right, have widths 2*Delta/2^depth.
"""
import heapq, json, sys, time
from multiprocessing import Pool
from flint import arb, acb, fmpq, ctx

ctx.prec = 80
SIGMA = fmpq(5)
N_PER_DELTA = 200        # grid step Delta/200 in the pair midpoint
SCALE = 10**15
MARGIN = 10**6           # 1e-9 is subtracted from every certified value, so that a verifier using another
                         # integral representation and other tolerances can confirm it
TOL = 1e-4               # relative accuracy aimed at by the branch and bound
T_CUT = 12               # the integrand is positive: truncating the integral to [-T, T] keeps a lower bound
INT_TOL = 1e-13


def parse_q(s):
    p, _, q = s.partition("/")
    return fmpq(int(p), int(q or 1))


def to_arb(q):
    return arb(q.p)/arb(q.q)


def mB_ball(d, lam, tol=INT_TOL):
    """ball enclosing the truncated-integral version of m(d, lam); its lower end is a rigorous lower bound"""
    dd, ll = acb(d), acb(lam)
    f = lambda t, _: (-(t*t)/2).exp()/((dd*t + ll)/2).cosh()
    h = acb.integral(f, -T_CUT, T_CUT, abs_tol=tol, rel_tol=tol).real/(2*arb.pi()).sqrt()
    return (-(d*d)/8).exp()/(lam/2).cosh()*h/4


def box_lower(lo_q, hi_q, gam, a, Delta):
    """lower bound of min over [lo, hi] of the convex quadratic a (d-Delta)^2 + gam d^2"""
    lo, hi = to_arb(lo_q), to_arb(hi_q)
    dstar = a*Delta/(a + gam)
    if dstar < lo:                       # certified: minimiser left of the box
        e = lo - Delta; v = a*e*e + gam*lo*lo
    elif dstar > hi:                     # certified: minimiser right of the box
        e = hi - Delta; v = a*e*e + gam*hi*hi
    else:                                # otherwise the unconstrained minimum is a valid lower bound
        v = a*gam*Delta*Delta/(a + gam)
    assert v.is_finite()                 # (never use ** on balls: x**2 is NaN in python-flint when x contains 0)
    return v.lower()


def certify_V(lam_q, k_q, Delta_q, tol=TOL, n0=32, max_depth=22):
    lam, Delta, k = to_arb(lam_q), to_arb(Delta_q), to_arb(k_q)
    c = (lam/2).cosh(); a = arb((k*k/(4*c*c)).lower())
    p0 = n0.bit_length() - 1
    node = lambda j, p: 2*Delta_q*fmpq(j, 1 << p)
    gam = {}
    def G(j, p):
        key = fmpq(j, 1 << p)
        if key not in gam:
            gam[key] = arb(mB_ball(to_arb(node(j, p)), lam).lower())
        return gam[key]
    heap = []; guide = [float("inf")]
    def push(j, p):                      # box [node(j-1, p), node(j, p)]
        g = G(j, p); hi = to_arb(node(j, p))
        heapq.heappush(heap, (float(box_lower(node(j-1, p), node(j, p), g, a, Delta)), j, p))
        e = hi - Delta; guide[0] = min(guide[0], float((a*e*e + g*hi*hi).upper()))      # value at a node: guide only
    for j in range(1, n0 + 1):
        push(j, p0)
    while True:
        lb, j, p = heap[0]
        if lb >= guide[0]*(1 - tol) or p >= max_depth:
            break
        heapq.heappop(heap); push(2*j - 1, p + 1); push(2*j, p + 1)
    boxes = sorted((fmpq(j, 1 << p), j, p) for _, j, p in heap)
    vmin = None
    for _, j, p in boxes:
        lb = box_lower(node(j-1, p), node(j, p), G(j, p), a, Delta)
        vmin = lb if vmin is None or lb < vmin else vmin
    return vmin, [p for _, _, p in boxes], guide[0]


def floor_int(x):
    y = arb(x.lower()).floor().unique_fmpz()
    assert y is not None
    return int(y)


def work(args):
    j, k_s, D_s, tol = args; k_q, D_q = parse_q(k_s), parse_q(D_s)
    lam_q = fmpq(j, N_PER_DELTA)*D_q*D_q/(SIGMA*SIGMA)
    v, depths, guide = certify_V(lam_q, k_q, D_q, tol=tol)
    return {"j": j, "depths": depths, "vnum": floor_int(v*SCALE) - MARGIN, "guide": guide}


if __name__ == "__main__":
    k_s, D_s, out = sys.argv[1:4]; D_q = parse_q(D_s)
    balanced = len(sys.argv) > 4 and sys.argv[4] == "balanced"
    if balanced:
        jmax, tol = 0, 2e-6                                   # only lam = 0 is needed
    else:
        jmax, tol = N_PER_DELTA*(int(32*D_q.q//D_q.p) + 2), TOL   # midpoints up to at least 32 + Delta (6.4 sigma)
    t0 = time.time()
    with Pool(2) as pool, open(out, "w") as f:
        f.write(json.dumps({"header": True, "mode": "balanced" if balanced else "lattice", "k": k_s, "sigma": "5", "Delta": D_s,
                            "n": N_PER_DELTA, "jmax": jmax, "scale": SCALE, "margin": MARGIN, "tol": tol}) + "\n")
        for r in pool.imap(work, [(j, k_s, D_s, tol) for j in range(jmax + 1)], chunksize=4):
            f.write(json.dumps(r) + "\n")
            if r["j"] % 400 == 0:
                print("j=%d  V>=%.8f  (value found %.8f)  boxes=%d  t=%.0fs" % (r["j"], r["vnum"]/SCALE, r["guide"], len(r["depths"]), time.time()-t0), flush=True)
    print("done: k=%s Delta=%s jmax=%d, %.0fs" % (k_s, D_s, jmax, time.time()-t0))
