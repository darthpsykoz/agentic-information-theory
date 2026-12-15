"""Rigorous table of the three-point error on a grid of signed gaps.

Usage:  python3 table3.py FORM OUT.npy [processes]        FORM = pair | atom  (two different integral representations)

Pattern weights (q, 1-2q, q), q = 127/500.  For integers i, j with |i|, |j| <= G = 320 and h = 1/32,
    M(i, j) = mmse of the law  q delta_0 + (1-2q) delta_{g1} + q delta_{g1+g2},   g1 = i h,  g2 = j h,
observed in N(0,1) noise.  The table stores floor(10^15 * lower bound of M); the integrand is positive, so truncating the
integration range gives a lower bound.  Symmetries used:  M(i, j) = M(j, i) = M(-i, -j)  (reflection; symmetric weights),
so only i >= |j| is computed.
  pair form:  M = int phi(y) [E1 E2 g1^2 + E2 E3 g2^2 + E1 E3 (g1+g2)^2] / (E1+E2+E3) dy,  E_i = p_i exp(D_i y - D_i^2/2)
  atom form:  M = sum_i p_i int phi(y - D_i) (D_i - g(y))^2 dy,   g = conditional mean
"""
import sys, time
import numpy as np
from multiprocessing import Pool
from flint import arb, acb, fmpq, ctx

QW = fmpq(127, 500); HINV = 32; G = 320; TC = 12; SCALE = 10**15


def B(q):
    return arb(q.p)/arb(q.q)


def M_pair(g1, g2):
    p1, p2, p3 = acb(B(QW)), acb(B(1 - 2*QW)), acb(B(QW))
    a1, a2, s12 = acb(B(g1)), acb(B(g2)), acb(B(g1 + g2))
    c2, c3 = a1*a1/2, s12*s12/2; q1, q2, q3 = a1*a1, a2*a2, s12*s12
    def f(y, _):
        E2 = p2*(a1*y - c2).exp(); E3 = p3*(s12*y - c3).exp()
        return (-(y*y)/2).exp()*(p1*E2*q1 + E2*E3*q2 + p1*E3*q3)/(p1 + E2 + E3)
    lo = min(fmpq(0), g1, g1 + g2); hi = max(fmpq(0), g1, g1 + g2)
    return acb.integral(f, acb(B(lo) - TC), acb(B(hi) + TC), abs_tol=1e-13, rel_tol=1e-13).real/(2*arb.pi()).sqrt()


def M_atom(g1, g2):
    p = [acb(B(QW)), acb(B(1 - 2*QW)), acb(B(QW))]; D = [acb(0), acb(B(g1)), acb(B(g1 + g2))]
    def f(y, _):
        e = [p[i]*(-(y - D[i])*(y - D[i])/2).exp() for i in range(3)]
        den = e[0] + e[1] + e[2]; g = (e[1]*D[1] + e[2]*D[2])/den
        return e[0]*g*g + e[1]*(D[1] - g)*(D[1] - g) + e[2]*(D[2] - g)*(D[2] - g)
    lo = min(fmpq(0), g1, g1 + g2); hi = max(fmpq(0), g1, g1 + g2)
    return acb.integral(f, acb(B(lo) - TC), acb(B(hi) + TC), abs_tol=1e-14, rel_tol=1e-14).real/(2*arb.pi()).sqrt()


def row(args):
    i, form = args
    ctx.prec = 80 if form == "pair" else 100
    fn = M_pair if form == "pair" else M_atom
    out = np.empty(2*i + 1, np.int64); maxrad = 0.0
    for j in range(-i, i + 1):
        b = fn(fmpq(i, HINV), fmpq(j, HINV)); assert b.is_finite()
        v = arb(b.lower()*SCALE).floor().unique_fmpz(); assert v is not None and v >= 0
        out[j + i] = int(v); maxrad = max(maxrad, float(b.rad()))
    return i, out, maxrad


if __name__ == "__main__":
    form, outf = sys.argv[1], sys.argv[2]; nproc = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    T = np.zeros((2*G + 1, 2*G + 1), np.int64); t0 = time.time(); maxrad = 0.0
    with Pool(nproc) as pool:
        for n, (i, vals, mr) in enumerate(pool.imap_unordered(row, [(i, form) for i in range(G, -1, -1)], chunksize=1)):
            maxrad = max(maxrad, mr)
            for j in range(-i, i + 1):
                v = vals[j + i]
                T[i + G, j + G] = v; T[j + G, i + G] = v; T[-i + G, -j + G] = v; T[-j + G, -i + G] = v
            if n % 40 == 0:
                print("rows %d/%d  %.0fs" % (n + 1, G + 1, time.time() - t0), flush=True)
    np.save(outf, T)
    print("done (%s form): %d canonical entries, largest ball radius %.1e, %.0fs" % (form, (G + 1)**2, maxrad, time.time() - t0))
