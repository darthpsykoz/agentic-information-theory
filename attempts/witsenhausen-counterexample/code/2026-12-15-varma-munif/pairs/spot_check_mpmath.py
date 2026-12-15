"""Third check of a pair-bound certificate, without Arb's integrator: mpmath interval arithmetic and a composite
midpoint rule with an explicit error bound.

Usage:   python3 spot_check_mpmath.py CERT.jsonl [seed] [number of sampled grid points]

    m(d, lam) = (1/4) exp(-d^2/8) sech(lam/2) h(d, lam),      h(d, lam) = int phi(t) sech((d t + lam)/2) dt.
With f(t) = phi(t) sech((d t + lam)/2) one has  |f''| <= M2 := 0.39895 + 0.12099 d + 0.099738 d^2
(sup phi = sup|phi''| < 0.39895, sup|phi'| < 0.24198, |sech'| <= 1/2, |sech''| <= 1), hence on [-T, T] with n panels
    |midpoint sum - integral| <= 2T (2T/n)^2 M2 / 24,
and the tails beyond T = 9 contribute at most 1e-18.  This gives a rigorous enclosure of m, about 1e-5 wide (relative).

For each sampled grid point two boxes are tested: a random one and the binding one (smallest bound).  We check that
the Arb value of m lies inside the mpmath enclosure, and we recompute the box bound from the lower end of the
mpmath enclosure.  Because that enclosure is wider than Arb's, the recomputed bound can fall short of the certified
value by a few 1e-7 at binding boxes; anything larger would indicate an error.
"""
import json, random, sys, time
from fractions import Fraction
from mpmath import iv
from flint import arb, fmpq
import certify_pairs as cp

iv.prec = 64


def I(q):
    return iv.mpf(q.numerator)/iv.mpf(q.denominator)


def m_enclosure(d_q, lam_q, T=9, n=24000):
    d, lam = I(d_q), I(lam_q); S = iv.mpf(0); Tn = iv.mpf(T)/n
    for i in range(n):
        t = (2*i + 1 - n)*Tn                       # midpoints of the n panels of [-T, T]
        u = (d*t + lam)/2
        S += iv.exp(-t*t/2)*2/(iv.exp(u) + iv.exp(-u))
    S = S*(2*Tn)/iv.sqrt(2*iv.pi)
    M2 = iv.mpf("0.39895") + iv.mpf("0.12099")*d + iv.mpf("0.099738")*d*d
    E = 2*T*(2*Tn)*(2*Tn)*M2/24
    h = iv.mpf([(S - E).a, (S + E + iv.mpf("1e-18")).b])
    c = iv.exp(lam/2)
    return iv.exp(-d*d/8)*2/(c + 1/c)*h/4


def box_bound(lo_q, hi_q, gam, lam_q, K, DELTA):
    lo, hi, D, lam = I(lo_q), I(hi_q), I(DELTA), I(lam_q)
    e = iv.exp(lam); a = iv.mpf((I(K)*I(K)*e/((1 + e)*(1 + e))).a); g = iv.mpf(gam)
    dstar = a*D/(a + g)
    if dstar.b < lo.a:
        v = a*(lo - D)*(lo - D) + g*lo*lo
    elif dstar.a > hi.b:
        v = a*(hi - D)*(hi - D) + g*hi*hi
    else:
        v = a*g*D*D/(a + g)
    return v.a


def fq(x):
    return fmpq(x.numerator, x.denominator)


def binding_box(r, lam_q, K, DELTA):
    """index of the box with the smallest bound (located with Arb; only used to choose which box to test)"""
    lam = cp.to_arb(fq(lam_q)); D = cp.to_arb(fq(DELTA)); k = cp.to_arb(fq(K))
    c = (lam/2).cosh(); a = arb((k*k/(4*c*c)).lower()); pos = Fraction(0); best = None
    for i, p in enumerate(r["depths"]):
        lo_q = 2*DELTA*pos; pos += Fraction(1, 2**p); hi_q = 2*DELTA*pos
        g = arb(cp.mB_ball(cp.to_arb(fq(hi_q)), lam).lower())
        v = float(cp.box_lower(fq(lo_q), fq(hi_q), g, a, D))
        if best is None or v < best[0]:
            best = (v, i)
    return best[1]


if __name__ == "__main__":
    lines = open(sys.argv[1]).read().splitlines(); H = json.loads(lines[0]); recs = [json.loads(l) for l in lines[1:]]
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1); nsamp = int(sys.argv[3]) if len(sys.argv) > 3 else 60
    K, SIGMA, DELTA, N, SCALE = Fraction(H["k"]), Fraction(H["sigma"]), Fraction(H["Delta"]), H["n"], H["scale"]
    bad = 0; worst = {"random": -1.0, "binding": -1.0}; t0 = time.time()
    for s in range(nsamp):
        r = random.choice(recs if s % 2 else recs[:2*N]); j = r["j"]         # half of the samples in the central range
        lam_q = Fraction(j, N)*DELTA*DELTA/(SIGMA*SIGMA)
        for kind, i in (("random", random.randrange(len(r["depths"]))), ("binding", binding_box(r, lam_q, K, DELTA))):
            pos = sum(Fraction(1, 2**p) for p in r["depths"][:i])
            lo_q, hi_q = 2*DELTA*pos, 2*DELTA*(pos + Fraction(1, 2**r["depths"][i]))
            enc = m_enclosure(hi_q, lam_q)
            ab = cp.mB_ball(cp.to_arb(fq(hi_q)), cp.to_arb(fq(lam_q)))
            inside = (float(enc.a) <= float(ab.lower())) and (float(ab.upper()) <= float(enc.b))
            gap = r["vnum"]/SCALE - float(box_bound(lo_q, hi_q, enc.a, lam_q, K, DELTA))
            bad += (not inside); worst[kind] = max(worst[kind], gap)
            print("j=%4d %-7s box=[%.5f, %.5f]  mpmath [%.10e, %.10e]  inside=%s  certified-minus-mpmath-bound=%+.2e"
                  % (j, kind, float(lo_q), float(hi_q), float(enc.a), float(enc.b), inside, gap), flush=True)
    print("k=%s Delta=%s: sampled grid points %d (2 boxes each); Arb values outside the mpmath enclosure: %d" % (H["k"], H["Delta"], nsamp, bad))
    print("largest (certified V_j - box bound from the mpmath enclosure): random boxes %+.2e, binding boxes %+.2e   [%.0fs]"
          % (worst["random"], worst["binding"], time.time() - t0))
