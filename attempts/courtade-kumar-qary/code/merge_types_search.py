"""Search for violations of the pairwise merging inequality for sets (PMS) with an
atomless third coordinate.

A subset A of [k1] x [k2] x Omega3 with Omega3 atomless is described, up to measure
preserving maps, by the law w of its sections A_{x3} (subsets of [k1]x[k2]).
We compare
   L(w) = E Phi(c + (T x T x T) 1_A)          (product resampling noise, retention r)
   R(w) = E Phi(c + (R_{12} x T) 1_A)          (coordinates 1,2 merged into one block)
PMS asserts L <= R.  Phi(u)=u ln u.
Usage: python3 merge_types_search.py k1 k2 restarts seed
"""
import numpy as np, itertools, sys
from scipy.optimize import minimize

def Phi(u):
    u = np.asarray(u, float); out = np.zeros_like(u); m = u > 0
    out[m] = u[m]*np.log(u[m]); return out

def build(k1, k2):
    cells = k1*k2
    types = np.array([[(t >> j) & 1 for j in range(cells)] for t in range(2**cells)], float)
    return types.reshape(-1, k1, k2)

def objective(w, S, r, c):
    a = 1-r
    m = np.tensordot(w, S, axes=1)                  # section mass function on [k1]x[k2]
    # noise on coordinate 3: section t becomes r S_t + a m
    G = r*S + a*m[None]
    # product noise on coords 1,2
    G1 = r*G + a*G.mean(axis=1, keepdims=True)
    G12 = r*G1 + a*G1.mean(axis=2, keepdims=True)
    L = np.dot(w, Phi(c+G12).mean(axis=(1, 2)))
    # merged block noise on (1,2)
    H = r*G + a*G.mean(axis=(1, 2), keepdims=True)
    R = np.dot(w, Phi(c+H).mean(axis=(1, 2)))
    return L-R

if __name__ == "__main__":
    k1, k2, restarts, seed = (int(v) for v in sys.argv[1:5])
    rng = np.random.default_rng(seed)
    S = build(k1, k2)
    best = (-1, None)
    for rr in [0.02, 0.05, 0.1, 0.2, 0.4, 0.6, 0.8, 0.95]:
        for c in [0.0, 0.01, 0.1, 1.0]:
            bl = -1; bw = None
            for _ in range(restarts):
                z0 = rng.normal(size=len(S))*2
                f = lambda z: -objective(np.exp(z-z.max())/np.exp(z-z.max()).sum(), S, rr, c)
                res = minimize(f, z0, method="L-BFGS-B")
                if -res.fun > bl:
                    bl = -res.fun; bw = np.exp(res.x-res.x.max()); bw /= bw.sum()
            print(f"r={rr} c={c} max(L-R)={bl:.3e}", flush=True)
            if bl > best[0]: best = (bl, (rr, c, np.round(bw, 4)))
    print("overall", best)
