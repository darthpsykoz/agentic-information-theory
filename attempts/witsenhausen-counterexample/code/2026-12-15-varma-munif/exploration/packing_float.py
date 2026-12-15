"""Floating-point exploration (not certified): how much of N(0, sigma^2) can be written as a mixture of translates
of a fixed lattice pattern nu = sum_i q_i delta_{i*Delta}?  A linear programme per residue class s in [0, Delta)."""
import sys, numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import lil_matrix
from numpy.polynomial.legendre import leggauss
from lb_float import V_finite
sig, k = 5.0, 0.2
phi = lambda x: np.exp(-0.5*(x/sig)**2)/(sig*np.sqrt(2*np.pi))

def coverage(q, D, ns=8):
    q = np.asarray(q, float); m = len(q); N = int(np.ceil(9*sig/D)); n = np.arange(-N, N+1); nv = len(n)
    gx, gw = leggauss(ns); tot = 0.0
    for s, w in zip(0.5*D*(gx+1), 0.5*D*gw):
        wn = phi(s + n*D); A = lil_matrix((nv, nv))
        for i in range(m):
            for r in range(i, nv):
                A[r, r-i] = q[i]              # pattern starting at index r-i puts q_i on point r
        res = linprog(-np.ones(nv), A_ub=A.tocsr(), b_ub=wn, bounds=(0, None), method="highs")
        tot += w*(-res.fun)
    return tot

if __name__ == "__main__":
    print("balanced pair, Delta=3.34625: coverage %.7f (theory %.7f)" % (coverage([0.5, 0.5], 3.34625), 1-4/np.pi*np.exp(-np.pi**2*25/(2*3.34625**2))))
    def J3(q, D): return V_finite(np.array([0.0, D, 2*D]), np.array([q, 1-2*q, q]), k, D)
    for q, D in [(0.2864, 4.123), (0.35, 2.2), (0.30, 2.4), (0.25, 4.0)]:
        c = coverage([q, 1-2*q, q], D); j = J3(q, D)
        print("3-point q=%.4f Delta=%.3f: J*(nu)=%.5f  coverage=%.5f  bound=%.5f" % (q, D, j, c, j*c), flush=True)
    r = minimize(lambda z: -J3(z[0], z[1]), [0.33, 2.3], method="Nelder-Mead", options={"xatol": 1e-3, "fatol": 1e-6, "maxfev": 100})
    q, D = r.x; c = coverage([q, 1-2*q, q], D)
    print("refined small-span 3-point: q=%.4f Delta=%.4f  J*(nu)=%.5f  coverage=%.6f  bound=%.5f" % (q, D, -r.fun, c, -r.fun*c), flush=True)
    r = minimize(lambda z: -J3(z[0], z[1])*coverage([z[0], 1-2*z[0], z[0]], z[1]), [0.2864, 4.123], method="Nelder-Mead", options={"xatol": 2e-3, "fatol": 1e-6, "maxfev": 80})
    q, D = r.x; print("refined large-span 3-point incl. coverage: q=%.4f Delta=%.4f  bound=%.5f" % (q, D, -r.fun), flush=True)
