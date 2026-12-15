"""Exhaustive certified evaluation of the three-point cost on a grid of gaps (builder).

Usage:  python3 certify_pattern3.py K Q DELTA HINV I0 J0 OUT [processes]
   e.g. python3 certify_pattern3.py 1/5 67/250 8153/2000 64 376 376 cert_pattern3.json

Pattern  nu = q delta_0 + (1-2q) delta_Delta + q delta_{2 Delta}.  For outputs 0, d1, d1+d2  (gaps d1, d2 >= 0):
    F(d1, d2) = T + M,
    T = k^2 Var_p(D - x) = k^2 [ q(1-q)(u^2 + w^2) + 2 q^2 u w ],   u = d1 - Delta,  w = d2 - Delta,
    M = mmse of the output law = int phi(y) [E1 E2 d1^2 + E2 E3 d2^2 + E1 E3 (d1+d2)^2] / (E1+E2+E3) dy,
        E_i = p_i exp(D_i y - D_i^2/2)                 (positive integrand: truncating the range gives a lower bound).
J*(nu) = min over d1, d2 >= 0 of F  (monotone outputs suffice; note in the paper), and F(d1, d2) = F(d2, d1).

This script evaluates a rigorous lower bound of F at every grid point (i h, j h), i <= j <= nmax, h = 1/HINV, whose
transport term T is below U, where U is a rigorous upper bound of F at the reference grid point (I0 h, J0 h).
All other grid points, and all grid points beyond nmax, have F >= T >= U.  Output: the smallest lower bound L,
so that  min over the whole grid of F >= L.   The independent verifier recomputes everything with another formula.
"""
import json, sys, time
from multiprocessing import Pool
from flint import arb, acb, fmpq, ctx

ctx.prec = 80
TCUT = 12
SCALE = 10**15


def parse_q(s):
    p, _, q = s.partition("/")
    return fmpq(int(p), int(q or 1))


def to_arb(q):
    return arb(q.p)/arb(q.q)


def T_exact(k, q, Delta, d1, d2):
    u, w = d1 - Delta, d2 - Delta
    return k*k*(q*(1 - q)*(u*u + w*w) + 2*q*q*u*w)


def M_ball(q, d1, d2):
    """ball enclosing the truncated integral of the mmse (q, d1, d2: fmpq)"""
    p1, p2, p3 = acb(to_arb(q)), acb(to_arb(1 - 2*q)), acb(to_arb(q))
    a1, a2, s12 = acb(to_arb(d1)), acb(to_arb(d2)), acb(to_arb(d1 + d2))
    c2, c3 = a1*a1/2, s12*s12/2
    g1, g2, g3 = a1*a1, a2*a2, s12*s12
    def f(y, _):
        E2 = p2*(a1*y - c2).exp(); E3 = p3*(s12*y - c3).exp()
        return (-(y*y)/2).exp()*(p1*E2*g1 + E2*E3*g2 + p1*E3*g3)/(p1 + E2 + E3)
    hi = to_arb(d1 + d2) + TCUT
    I = acb.integral(f, -TCUT, acb(hi), abs_tol=1e-13, rel_tol=1e-13).real/(2*arb.pi()).sqrt()
    assert I.is_finite()
    return I


def floor_int(x):
    y = arb(x.lower()).floor().unique_fmpz(); assert y is not None
    return int(y)


def ceil_int(x):
    y = arb(x.upper()).ceil().unique_fmpz(); assert y is not None
    return int(y)


def row(args):
    i, k_s, q_s, D_s, hinv, nmax, U_num = args
    k, q, Delta = parse_q(k_s), parse_q(q_s), parse_q(D_s); h = fmpq(1, hinv); U = fmpq(U_num, SCALE)
    best = None; cnt = 0; d1 = i*h
    for j in range(i, nmax + 1):
        d2 = j*h; T = T_exact(k, q, Delta, d1, d2)
        if T >= U:
            continue
        lb = floor_int((to_arb(T) + arb(M_ball(q, d1, d2).lower()))*SCALE); cnt += 1
        if best is None or lb < best[0]:
            best = (lb, i, j)
    return best, cnt


if __name__ == "__main__":
    k_s, q_s, D_s, hinv, i0, j0, out = sys.argv[1:8]; hinv, i0, j0 = int(hinv), int(i0), int(j0)
    nproc = int(sys.argv[8]) if len(sys.argv) > 8 else 2
    k, q, Delta = parse_q(k_s), parse_q(q_s), parse_q(D_s); h = fmpq(1, hinv)
    # rigorous upper bound U of F at the reference grid point (tail of the mmse integral: at most span^2/4 * 2(1-Phi(12)) < 1e-25)
    d1, d2 = i0*h, j0*h
    U_num = ceil_int((to_arb(T_exact(k, q, Delta, d1, d2)) + M_ball(q, d1, d2) + arb("1e-25"))*SCALE)
    U = fmpq(U_num, SCALE)
    # range: beyond nmax the transport term alone is >= U   (T >= k^2 q(1-q) (d_j - 2 Delta)^2 for monotone outputs)
    nmax = int((2*Delta*hinv).p // (2*Delta*hinv).q) + 1
    while not (k*k*q*(1 - q)*(nmax*h - 2*Delta)*(nmax*h - 2*Delta) >= U):
        nmax += 1
    print("pattern q=%s Delta=%s k=%s h=1/%d: U=%.9f, nmax=%d (gaps up to %.4f)" % (q_s, D_s, k_s, hinv, U_num/SCALE, nmax, nmax/hinv), flush=True)
    t0 = time.time(); best = None; total = 0
    with Pool(nproc) as pool:
        for n, (b, cnt) in enumerate(pool.imap_unordered(row, [(i, k_s, q_s, D_s, hinv, nmax, U_num) for i in range(nmax + 1)], chunksize=2)):
            total += cnt
            if b is not None and (best is None or b[0] < best[0]):
                best = b
            if n % 100 == 0:
                print("rows %d/%d, points %d, current minimum %.9f at (%d, %d), %.0fs" % (n + 1, nmax + 1, total, best[0]/SCALE if best else 0, best[1] if best else -1, best[2] if best else -1, time.time() - t0), flush=True)
    res = {"k": k_s, "q": q_s, "Delta": D_s, "hinv": hinv, "ref": [i0, j0], "U_num": U_num, "nmax": nmax, "L_num": best[0],
           "argmin": [best[1], best[2]], "points_evaluated": total, "scale": SCALE}
    json.dump(res, open(out, "w"), indent=1)
    print("done: grid minimum >= %.9f at (%d, %d) = (%.5f, %.5f); %d points; %.0fs" % (best[0]/SCALE, best[1], best[2], best[1]/hinv, best[2]/hinv, total, time.time() - t0))
