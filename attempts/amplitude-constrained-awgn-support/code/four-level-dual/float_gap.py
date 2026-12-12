"""Float exploration (not part of any certificate): capacity gap between the best
symmetric four-point input with endpoints +-A and the best symmetric 5/6-point input."""
import numpy as np
from scipy.optimize import minimize
y = np.linspace(-30, 30, 24001); dy = y[1] - y[0]
hZ = 0.5 * np.log(2 * np.pi * np.e)
def phi(z): return np.exp(-z * z / 2) / np.sqrt(2 * np.pi)
def I_sym(pts, ms):
    p = np.zeros_like(y)
    for r, m in zip(pts, ms):
        p += m * (phi(y - r) + phi(y + r)) / 2
    return -np.sum(p * np.log(p)) * dy - hZ
def unpack(v, A, nin, zero):
    rad = list(A / (1 + np.exp(-v[:nin])))
    w = np.exp(np.concatenate([v[nin:], [0.0]])); w /= w.sum()
    pts = ([0.0] if zero else []) + sorted(rad) + [A]
    return pts, w
def best(A, nin, zero, x0=None):
    ngr = nin + 1 + (1 if zero else 0)
    f = lambda v: -I_sym(*unpack(v, A, nin, zero))
    if x0 is None:
        x0 = np.concatenate([np.linspace(-1, 1, nin), np.zeros(ngr - 1)])
    r = minimize(f, x0, method='Nelder-Mead', options=dict(xatol=1e-11, fatol=1e-15, maxiter=40000, maxfev=80000))
    r = minimize(f, r.x, method='BFGS', options=dict(gtol=1e-12))
    return -r.fun, unpack(r.x, A, nin, zero), r.x
if __name__ == "__main__":
    import sys
    As = [float(s) for s in sys.argv[1:]] or [4.03, 4.05, 4.1, 4.2, 4.3, 4.5, 4.75, 5.0, 5.25, 5.5, 5.87]
    for A in As:
        J4, s4, _ = best(A, 1, False)
        C5, s5, _ = best(A, 1, True)
        C6, s6, _ = best(A, 2, False)
        C = max(C5, C6)
        print(f"A={A} J4={J4:.12f} C5={C5:.12f} C6={C6:.12f} gap={C-J4:.4e} "
              f"s4={np.round(s4[0],5)} {np.round(s4[1],5)} s5={np.round(s5[0],5)} {np.round(s5[1],5)}", flush=True)
