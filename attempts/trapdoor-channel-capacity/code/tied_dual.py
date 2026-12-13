"""Window-K dual bound with the test distribution restricted to order kq <= K
(ell depends only on the last kq outputs of the window).  Measures how much of the gap
rho_K - C is due to the ball relaxation versus the output-memory truncation.
Usage: python3 tied_dual.py kq K out.npz [maxiter]
"""
import sys, time
import numpy as np
from scipy.optimize import minimize
from smooth_dual import make_obj
from window_dual import mismatch

def run(kq, K, out, maxiter=5000, taus=(3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6, 3e-7, 1e-7, 3e-8)):
    n = 1 << K
    idx = np.arange(n) & ((1 << kq) - 1)
    V_of, obj = make_obj(K, mismatch(K))
    def obj2(z2, tau):
        th = z2[:1 << kq][idx]
        f, g = obj(np.concatenate([th, z2[1 << kq:]]), tau)
        gth = np.bincount(idx, weights=g[:n], minlength=1 << kq)
        return f, np.concatenate([gth, g[n:]])
    z = np.zeros((1 << kq) + n)
    t0 = time.time()
    for tau in taus:
        res = minimize(obj2, z, args=(tau,), jac=True, method='L-BFGS-B',
                       options=dict(maxiter=maxiter, maxcor=30, ftol=1e-15, gtol=1e-12))
        z = res.x
        V, _ = V_of(np.concatenate([z[:1 << kq][idx], z[1 << kq:]]))
    print(f"kq={kq} K={K} rho={V.max():.10f} t={time.time()-t0:.0f}s", flush=True)
    np.savez(out, kq=kq, K=K, z=z, rho=V.max())

if __name__ == '__main__':
    run(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]) if len(sys.argv) > 4 else 5000)
