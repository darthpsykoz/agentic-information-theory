"""Lattice-mixture lower bounds for Witsenhausen's counterexample (companion script to the draft note).

Usage:   python3 lattice_bounds.py                 # reproduces the checks and the m = 2..5 rows of Table 1
         python3 lattice_bounds.py K SIGMA M L     # bound for m = M points, block width L (centred blocks)

Problem: X0 ~ N(0, sigma^2), X1 = f(X0), Y = X1 + N(0,1), cost k^2 E(X1-X0)^2 + E(X1-g(Y))^2.
Bound:   J* >= sum_b int_0^Delta rho(b,s) V_m(b,s) ds, where V_m is the optimal cost for the m-point prior
         {theta + b L + s + i Delta, i = 0..m-1} with weights proportional to the Gaussian density  (Proposition 3).

Everything here is double-precision numerics: values are not certified.
The search over gap patterns is exhaustive over 3^(m-1) start patterns followed by local refinement; it agreed with
exhaustive grid scans for m <= 5 but is not a proof of global optimality.
"""
import itertools
import sys
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.optimize import minimize

SQ2PI = np.sqrt(2*np.pi)


def phi_s(x, sig):
    return np.exp(-0.5*(x/sig)**2)/(sig*SQ2PI)


def mmse_batch(A, p, dy=0.04, pad=8.5):
    """MMSE of X ~ sum_i p_i delta_{A_i} from Y = X + N(0,1); A has shape (B, m)."""
    A = np.atleast_2d(np.asarray(A, float)); B, m = A.shape
    p = np.broadcast_to(np.asarray(p, float), (B, m))
    Ac = A - (p*A).sum(1, keepdims=True)
    ys = np.arange(Ac.min()-pad, Ac.max()+pad+dy, dy)
    out = np.empty(B)
    chunk = max(1, int(6e6 // (m*len(ys))))
    for i in range(0, B, chunk):
        a = Ac[i:i+chunk, :, None]; w = p[i:i+chunk, :, None]
        ph = w*np.exp(-0.5*(ys[None, None, :]-a)**2)/SQ2PI
        P = ph.sum(1); M1 = (ph*a).sum(1); M2 = (ph*a*a).sum(1)
        out[i:i+chunk] = (M2 - M1**2/np.maximum(P, 1e-300)).sum(1)*dy
    return out


def F_gaps(G, x, p, k):
    """Cost (2) of the note for output gaps G (shape (B, m-1)); the best common shift is taken analytically."""
    G = np.atleast_2d(np.asarray(G, float)); B = G.shape[0]
    D = np.concatenate([np.zeros((B, 1)), np.cumsum(G, 1)], 1)
    err = D - x[None, :]
    tr = (p*(err - (p*err).sum(1, keepdims=True))**2).sum(1)
    return k*k*tr + mmse_batch(D, p)


def refine(g0, x, p, k):
    f = lambda g: float(F_gaps(g[None, :], x, p, k)[0])
    r = minimize(f, g0, method="L-BFGS-B", bounds=[(0, 25.0)]*len(g0), options={"ftol": 1e-13, "gtol": 1e-9})
    return r.fun


def V_finite(x, p, k, Delta, ntop=20):
    """Numerical minimum of the m-point problem: every gap starts merged / natural / separated."""
    m = len(x)
    opts = np.array([0.03*Delta, Delta, 6.5])
    pats = opts[np.array(list(itertools.product([0, 1, 2], repeat=m-1)))]
    Fp = F_gaps(pats, x, p, k)
    return min(refine(pats[i], x, p, k) for i in np.argsort(Fp)[:ntop])


def lattice_bound(m, L, theta, k, sig, ns=8):
    """B_m(Delta, theta) with Delta = L/m; constellations of weight < 5e-8 are bounded below by zero."""
    Delta = L/m; gx, gw = leggauss(ns); s_nodes = 0.5*Delta*(gx+1); s_w = 0.5*Delta*gw; tot = 0.0
    for b in range(int(np.floor((-8*sig-theta)/L)), int(np.ceil((8*sig-theta)/L))+1):
        for s, w in zip(s_nodes, s_w):
            x = theta + b*L + s + Delta*np.arange(m); dens = phi_s(x, sig); wt = w*dens.sum()
            if wt < 5e-8:
                continue
            tot += wt*V_finite(x, dens/dens.sum(), k, Delta)
    return tot


def witsenhausen_bound(k, sig):
    """Witsenhausen's 1968 bound (pairs {-x, x}), for comparison."""
    d = np.arange(0, 16*sig, 0.002)[:, None]
    h = mmse_batch(np.concatenate([np.zeros_like(d), d], 1), [0.5, 0.5], dy=0.02)
    gx, gw = leggauss(8); edges = np.linspace(0, 12*sig, 1201)
    xi = (0.5*(edges[:-1]+edges[1:])[:, None] + 0.5*np.diff(edges)[:, None]*gx[None, :]).ravel()
    wxi = (0.5*np.diff(edges)[:, None]*gw[None, :]).ravel()
    V = np.array([np.min(k*k*0.25*(d[:, 0]-2*t)**2 + h) for t in xi])
    return float(np.sum(wxi*2*phi_s(xi, sig)*V))


if __name__ == "__main__":
    if len(sys.argv) == 5:
        k, sig, m, L = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
        print("k=%g sigma=%g m=%d block=%g (centred): B = %.6f" % (k, sig, m, L, lattice_bound(m, L, -L/2, k, sig)))
    else:
        k, sig = 0.2, 5.0
        two_point = k*k*2*sig**2*(1-np.sqrt(2/np.pi)) + mmse_batch([[-sig, sig]], [0.5, 0.5])[0]
        print("check: Witsenhausen's two-point policy costs %.6f (published 0.404253)" % two_point)
        print("check: Witsenhausen's lower bound = %.6f (leaderboard 0.020894)" % witsenhausen_bound(k, sig))
        for m, L, theta in [(2, 6.7, 0.0), (3, 6.8, -3.4), (4, 16.8, -8.4), (5, 13.2, -6.6)]:
            print("m=%d  block=%.1f  spacing=%.3f  offset=%.2f  B = %.5f" % (m, L, L/m, theta, lattice_bound(m, L, theta, k, sig)))
