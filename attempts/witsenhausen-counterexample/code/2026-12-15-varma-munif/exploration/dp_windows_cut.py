"""Floating-point exploration (not certified): an r-point window (pattern nu, weights q, spacing Delta) is told to the
SECOND controller only.  Per chain x_j = s + j*Delta the genie-aided cost of outputs a_j = x_j + e_j is
     sum_j w_j k^2 e_j^2 + sum_j mu_j M_q(gaps of a over the window starting at j),
with mu_j the packing masses (linear programme) and M_q the mmse of the pattern's outputs.  Interactions have range r-1,
so the global minimum over e_j in a grid [-R, R] (step h) is found by dynamic programming with r-1 state variables.
Restricting e_j to [-R, R] and using a coarse grid makes the value slightly optimistic."""
import sys, time, numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import os
CUT = float(os.environ.get("NOISE_CUT", "0"))          # > 0: the second controller is told when |N| > CUT

def mmse_batch(A, p, dy=0.06):
    """sum over y of f_Y * Var(X | Y); with CUT > 0 the noise kernel is truncated to |N| <= CUT (large noise bounded below by 0)"""
    A = np.atleast_2d(np.asarray(A, float)); Bn, m = A.shape; p = np.broadcast_to(np.asarray(p, float), (Bn, m))
    Ac = A - (p*A).sum(1, keepdims=True); dy = 0.02 if CUT > 0 else dy
    ys = np.arange(Ac.min() - 8.5, Ac.max() + 8.5 + dy, dy); out = np.empty(Bn)
    chunk = max(1, int(4e6 // (m*len(ys))))
    for i in range(0, Bn, chunk):
        a = Ac[i:i+chunk, :, None]; w = p[i:i+chunk, :, None]; d = ys[None, None, :] - a
        ph = w*np.exp(-0.5*d*d)/np.sqrt(2*np.pi)
        if CUT > 0:
            ph = ph*(np.abs(d) <= CUT)
        Pn = ph.sum(1); M1 = (ph*a).sum(1); M2 = (ph*a*a).sum(1)
        out[i:i+chunk] = (M2 - M1**2/np.maximum(Pn, 1e-300)).sum(1)*dy
    return out
sig, k = 5.0, 0.2
phi = lambda x: np.exp(-0.5*(x/sig)**2)/(sig*np.sqrt(2*np.pi))

def packing(s, D, q, N):
    r = len(q); n = np.arange(-N, N+1); nv = len(n); pts = np.arange(-N, N+r); rhs = phi(s + pts*D); w = phi(s + n*D)
    A = lil_matrix((len(pts), nv))
    for a in range(nv):
        for i in range(r):
            A[a+i, a] = q[i]*w[a]/rhs[a+i]
    res = linprog(-w/w.max(), A_ub=A.tocsr(), b_ub=np.ones(len(pts)), bounds=(0, None), method="highs")
    return np.maximum(res.x, 0)*w, s + pts*D

def mmse_table(q, D, h, K):
    r = len(q); g = D + (np.arange(2*K-1) - (K-1))*h                     # every possible gap D + (e' - e)
    if r == 2:
        return mmse_batch(np.stack([np.zeros(len(g)), g], 1), q, dy=0.06).astype(np.float32)
    rest = np.meshgrid(*([g]*(r-2)), indexing="ij"); Gr = np.stack([x.ravel() for x in rest], 1)   # gaps 2..r-1
    out = np.empty((2*K-1, len(Gr)), np.float32)
    for a, g1 in enumerate(g):                                           # slice over the first gap to limit memory
        for i in range(0, len(Gr), 200000):
            Gc = Gr[i:i+200000]
            atoms = np.concatenate([np.zeros((len(Gc), 1)), np.full((len(Gc), 1), g1), g1 + np.cumsum(Gc, 1)], 1)
            out[a, i:i+200000] = mmse_batch(atoms, q, dy=0.06)
    return out.reshape((2*K-1,)*(r-1))

def chain_value(s, D, q, h, R, Mtab):
    r = len(q); N = int(np.ceil(40/D)); mu, x = packing(s, D, q, N); w = phi(x); P = len(x)
    e = np.arange(-R, R + h/2, h); K = len(e); tr = k*k*e*e
    dif = np.arange(K)[None, :] - np.arange(K)[:, None] + (K-1)           # dif[i, j]: index of gap D + e_j - e_i
    C = np.zeros((K,)*(r-1))
    for ax in range(r-1):                                                 # transport of the last r-1 points
        shape = [1]*(r-1); shape[ax] = K; C = C + (w[P-(r-1)+ax]*tr).reshape(shape)
    for j in range(P-r, -1, -1):
        new = np.empty((K,)*(r-1))
        for i in range(K):                                                # slice over e_j to limit memory
            idx = [dif[i, :].reshape((K,) + (1,)*(r-2))]                  # gap(e_j, e_{j+1})
            for t in range(r-2):                                          # gap(e_{j+1+t}, e_{j+2+t})
                shape = [1]*(r-1); shape[t] = K; shape[t+1] = K
                idx.append(dif.reshape(shape))
            new[i] = (mu[j]*Mtab[tuple(idx)] + C).min(axis=-1)
        C = new + (w[j]*tr).reshape((K,) + (1,)*(r-2))
    return C.min()

def bound(q, D, h, R, nodes=3):
    q = np.asarray(q, float); K = int(round(2*R/h)) + 1; Mtab = mmse_table(q, D, h, K)
    gx, gw = leggauss(nodes)
    return sum(wq*chain_value(sq, D, q, h, R, Mtab) for sq, wq in zip(0.5*D*(gx+1), 0.5*D*gw))

if __name__ == "__main__":
    D, h, R = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]); q = [float(v) for v in sys.argv[4:]]
    t0 = time.time(); b = bound(q, D, h, R)
    print("weights %s Delta=%.3f h=%.3f R=%.1f: window to the decoder only: bound %.5f   (%.0fs)" % (np.round(q, 3), D, h, R, b, time.time()-t0), flush=True)
