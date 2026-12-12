"""Search for small-height almost-entropic integer Ingleton violators via CONVEX COMBINATIONS of laws.

B = {c in R^10_{>=0} : r + sum_s c_s v_s in cl(Gamma*_4)} contains conv{u(p)} + R^10_{>=0}, where
u(p) = c(p) / (-J(p)) over joint laws p with J(p) < 0 (coordinates are balanced, so they are
those of the tightened vector, which is almost entropic by Matus-Csirmaz Thm 1; for tight laws
no tightening is needed).  The 2026-12-08 attempt used single laws only.

Loop (column generation):
  * library L of normalized law points u_k (plus their chamber-symmetry images);
  * MILP over integer d with weight sum rk_s d_s <= W:  min t  s.t.  sum_k lam_k u_k <= d + t*1,
    sum lam = 1, lam >= 0   -> best candidate d(W) and its slack t;
  * pricing at the LP dual weights w of the master for that d: minimise w.u(p) over laws by
    multistart L-BFGS (analytic gradient); add improving laws to L.
A final t < 0 means d is (numerically) in B; frontier_ub_certify.py checks it in high precision.

Usage: python3 frontier_ub_colgen.py W ROUNDS STARTS ALPH SEED  (ALPH = alphabet size per variable)
"""
import sys
import json
import time
import numpy as np
from itertools import product
from scipy.optimize import minimize, milp, linprog, LinearConstraint, Bounds
from integer_frontier_core import RANKS, I_, J_, K_, L_
from frontier_sym import SIJ, SKL

LOG2E = 1 / np.log(2)


def mi_row(A, B, C=0):
    r = np.zeros(16)
    for S, s in ((A | C, 1), (B | C, 1), (A | B | C, -1), (C, -1)):
        if S:
            r[S] += s
    return r


CMAT = np.array([mi_row(I_, J_), mi_row(K_, L_, I_ | J_), mi_row(K_, L_, I_), mi_row(K_, L_, J_),
                 mi_row(I_, J_, L_), mi_row(I_, J_, K_), mi_row(J_, L_, K_), mi_row(I_, L_, K_),
                 mi_row(J_, K_, L_), mi_row(I_, K_, L_)])
JROW = mi_row(K_, L_, I_) + mi_row(K_, L_, J_) + mi_row(I_, J_) - mi_row(K_, L_)  # J = JROW.h


class Laws:
    def __init__(self, A):
        self.A = A
        self.atoms = list(product(range(A), repeat=4))
        n = len(self.atoms)
        self.blocks = []  # per mask S: (cell index array for each atom, number of cells)
        for S in range(16):
            keys = {}
            idx = np.array([keys.setdefault(tuple(a[t] for t in range(4) if S >> t & 1), len(keys))
                            for a in self.atoms])
            self.blocks.append((idx, len(keys)))

    def ent(self, p):
        H = np.zeros(16)
        logs = []
        for S, (idx, nc) in enumerate(self.blocks):
            q = np.bincount(idx, weights=p, minlength=nc)
            lq = np.log2(np.maximum(q, 1e-300))
            H[S] = -(q * lq).sum()
            logs.append(lq[idx])
        return H, logs

    def u(self, p):
        H, _ = self.ent(p)
        y = -JROW @ H
        return CMAT @ H, y

    def score(self, z):
        """Ingleton score J/H(N) (smooth); used to find violating starting laws."""
        p = np.exp(z - z.max())
        p /= p.sum()
        H, logs = self.ent(p)
        j = JROW @ H
        f = j / H[15]
        gh = JROW / H[15]
        gh = gh.copy(); gh[15] -= j / H[15] ** 2
        gp = np.zeros_like(p)
        for S in range(1, 16):
            gp += gh[S] * (-(logs[S] + LOG2E))
        return f, p * (gp - p @ gp)

    def obj(self, z, w):
        p = np.exp(z - z.max())
        p /= p.sum()
        H, logs = self.ent(p)
        y = -JROW @ H
        c = CMAT @ H
        if y < 1e-4:
            return 1e3 - y, -np.zeros_like(z) + 0.0
        f = (w @ c) / y
        gh = (CMAT.T @ w) / y + (w @ c) * JROW / y ** 2   # d f / d h  (y = -JROW.h)
        gp = np.zeros_like(p)
        for S in range(1, 16):
            gp += gh[S] * (-(logs[S] + LOG2E))
        gz = p * (gp - p @ gp)
        return f, gz


VIOL = []


def violating_starts(laws, k, rng):
    while len(VIOL) < k:
        res = minimize(laws.score, rng.normal(scale=rng.choice([1.0, 3.0, 6.0]), size=len(laws.atoms)),
                       jac=True, method="L-BFGS-B", options={"maxiter": 3000})
        if res.fun < -0.02:
            VIOL.append(res.x)
    return VIOL


def price(laws, w, starts, rng, seeds=()):
    best = []
    base = violating_starts(laws, 12, rng)
    inits = [s for s in seeds] + [base[rng.integers(len(base))] +
                                  rng.normal(scale=rng.choice([0.0, 0.3, 1.0]), size=len(laws.atoms))
                                  for _ in range(starts)]
    for z0 in inits:
        res = minimize(laws.obj, z0, args=(w,), jac=True, method="L-BFGS-B",
                       options={"maxiter": 2000})
        p = np.exp(res.x - res.x.max()); p /= p.sum()
        c, y = laws.u(p)
        if y > 1e-4:
            best.append((float(w @ (c / y)), c / y, res.x))
    best.sort(key=lambda t: t[0])
    return best


def sym_closure(u):
    u = np.asarray(u)
    a = u[SIJ]
    return [u, a, u[SKL], a[SKL]]


def master_milp(lib, W):
    """vars: lam (K), d (10 int), t.  min t."""
    K = len(lib)
    U = np.array(lib).T  # 10 x K
    nv = K + 11
    c = np.zeros(nv); c[-1] = 1
    rows, lo, hi = [], [], []
    for s in range(10):  # sum lam u_s - d_s - t <= 0
        r = np.zeros(nv); r[:K] = U[s]; r[K + s] = -1; r[-1] = -1
        rows.append(r); lo.append(-np.inf); hi.append(0)
    r = np.zeros(nv); r[:K] = 1; rows.append(r); lo.append(1); hi.append(1)
    r = np.zeros(nv); r[K:K + 10] = RANKS; rows.append(r); lo.append(0); hi.append(W)
    integ = np.zeros(nv); integ[K:K + 10] = 1
    lb = np.zeros(nv); lb[-1] = -np.inf
    ub = np.full(nv, np.inf)
    res = milp(c, constraints=LinearConstraint(np.array(rows), lo, hi), integrality=integ,
               bounds=Bounds(lb, ub), options={"time_limit": 60})
    d = np.round(res.x[K:K + 10]).astype(int)
    return res.fun, d


def master_lp(lib, d):
    """min t s.t. sum lam u <= d + t, sum lam = 1. Returns t, lam, dual weights w (>=0, sum 1)."""
    K = len(lib)
    U = np.array(lib).T
    c = np.zeros(K + 1); c[-1] = 1
    Aub = np.hstack([U, -np.ones((10, 1))])
    Aeq = np.zeros((1, K + 1)); Aeq[0, :K] = 1
    res = linprog(c, A_ub=Aub, b_ub=np.asarray(d, float), A_eq=Aeq, b_eq=[1],
                  bounds=[(0, None)] * K + [(None, None)], method="highs")
    w = -res.ineqlin.marginals
    return res.fun, res.x[:K], w


if __name__ == "__main__":
    W, rounds, starts, A, seed = (int(x) for x in sys.argv[1:6])
    rng = np.random.default_rng(seed)
    laws = Laws(A)
    lib, zs = [], []
    t0 = time.time()
    # seed library: random directions
    for _ in range(12):
        w = rng.dirichlet(np.ones(10)) * np.array(RANKS)
        for f, u, z in price(laws, w / w.sum(), starts, rng)[:3]:
            for v in sym_closure(u):
                lib.append(v)
            zs.append(z)
    print(f"seed library {len(lib)}  ({time.time()-t0:.0f}s)", flush=True)
    for rd in range(rounds):
        tval, d = master_milp(lib, W)
        tl, lam, w = master_lp(lib, d)
        print(f"round {rd}: W={W} best d={d.tolist()} t={tval:.4f} (lp {tl:.4f})  lib={len(lib)}"
              f"  ({time.time()-t0:.0f}s)", flush=True)
        if tl < -1e-3:
            break
        ws = w / max(w.sum(), 1e-12)
        top = [zs[k // 4] for k in np.argsort(-lam)[:3] if k // 4 < len(zs)]
        cand = price(laws, ws, starts, rng, seeds=top)
        for f, u, z in cand[:4]:
            for v in sym_closure(u):
                lib.append(v)
            zs.append(z)
    out = {"W": W, "d": d.tolist(), "t": float(tl),
           "lib": [list(map(float, v)) for v in lib], "lam": list(map(float, lam))}
    json.dump(out, open(f"ub_colgen_W{W}_A{A}_s{seed}.json", "w"))
