"""Cross-check of the three-point cost with a different library (mpmath, 30 digits, adaptive quadrature; not rigorous).

Usage:  python3 spot_check_pattern3.py CERT.json [seed] [samples]
Compares F at the grid minimum, at its runner-up region and at random grid points with the Arb values of the verifier."""
import json, random, sys
from fractions import Fraction
import mpmath as mp
from flint import fmpq
import verify_pattern3 as V

mp.mp.dps = 30


def F_mp(k, q, Delta, d1, d2):
    p = [q, 1 - 2*q, q]; D = [mp.mpf(0), d1, d1 + d2]
    def integrand(y):
        e = [p[i]*mp.exp(-(y - D[i])**2/2) for i in range(3)]; den = sum(e); g = sum(e[i]*D[i] for i in range(3))/den
        return (sum(e[i]*D[i]**2 for i in range(3)) - den*g*g)/mp.sqrt(2*mp.pi)          # f_Y * Var(X|Y): a third form
    pts = [-14] + sorted(set([float(x) for x in D] + [float(D[2])/2])) + [float(D[2]) + 14]
    M = mp.quad(integrand, pts)
    u, w = d1 - Delta, d2 - Delta
    return k*k*(q*(1 - q)*(u*u + w*w) + 2*q*q*u*w) + M


if __name__ == "__main__":
    C = json.load(open(sys.argv[1])); random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1); ns = int(sys.argv[3]) if len(sys.argv) > 3 else 30
    kq, qq, Dq = V.Q(C["k"]), V.Q(C["q"]), V.Q(C["Delta"]); hinv = C["hinv"]
    k, q, Delta = [mp.mpf(int(x.p))/mp.mpf(int(x.q)) for x in (kq, qq, Dq)]
    pts = [tuple(C["argmin"]), (10, 426)] + [(i, random.randint(i, C["nmax"])) for i in [random.randint(0, 520) for _ in range(ns)]]
    worst = 0
    for i, j in pts:
        d1q, d2q = fmpq(i, hinv), fmpq(j, hinv)
        arbv = V.B(V.T_exact(kq, qq, Dq, d1q, d2q)) + V.mmse_ball([qq, 1 - 2*qq, qq], [fmpq(0), d1q, d1q + d2q])
        mpv = F_mp(k, q, Delta, mp.mpf(i)/hinv, mp.mpf(j)/hinv)
        diff = abs(mpv - mp.mpf(arbv.mid().str(30, radius=False))); worst = max(worst, diff)
        print("grid point (%4d, %4d): Arb %s   mpmath %s   |diff| %s" % (i, j, arbv.str(15, radius=False), mp.nstr(mpv, 15), mp.nstr(diff, 3)))
    print("points compared: %d;  largest difference: %s" % (len(pts), mp.nstr(worst, 3)))
