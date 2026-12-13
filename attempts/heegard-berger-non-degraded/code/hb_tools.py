"""Shared numerics for the fair BSC(p)/BEC(e) Heegard-Berger example.
Decoder 1 sees Y1 = BSC(p)(X), decoder 2 sees Y2 = BEC(e)(X), X ~ Bern(1/2),
Hamming distortion at both decoders (numbering as in problems/heegard-berger-non-degraded.md).

hb_value(...)      : Heegard-Berger inner bound via its Lagrangian dual
                     (nested lower convex envelopes over posteriors; floating point, grid).
minimax_value(...) : two-decoder Unal-Wagner minimax converse, brute-force convex program
                     over decoding-map kernels at the coupling alpha=0 (see minimax_bruteforce.py).
wz1, wz2           : individual Wyner-Ziv functions.
All floating point; nothing here is a certificate.
"""
import itertools
import numpy as np
import cvxpy as cp
from scipy.optimize import minimize

LN2 = np.log(2.0)

def h(x):
    x = np.clip(np.asarray(x, dtype=float), 0.0, 1.0)
    with np.errstate(divide="ignore", invalid="ignore"):
        v = -x * np.log2(x) - (1 - x) * np.log2(1 - x)
    return np.nan_to_num(v)

def star(a, b):
    return a + b - 2 * a * b

def wz1(p, D):
    """Wyner-Ziv for doubly symmetric binary source, BSC(p) side info."""
    if D >= p: return 0.0
    xs = np.linspace(0, D, 20001)[:-1] if D > 0 else np.array([0.0])
    best = h(star(p, D)) - h(D)
    w = (p - D) / (p - xs)
    vals = w * (h(star(p, xs)) - h(xs))
    return float(min(best, vals.min()))

def wz2(e, D):
    if D >= e / 2: return 0.0
    return float(e * (1 - h(D / e)))

# ---------------------------------------------------------------- HB dual
def lower_hull_eval(x, y):
    """Lower convex envelope of points (x,y) (x sorted ascending), evaluated at x.
    Uses Andrew's monotone chain on the lower side, vectorised via scipy's qhull."""
    from scipy.spatial import ConvexHull
    pts = np.column_stack([x, y])
    # add a far-above point so that qhull returns the lower chain cleanly
    big = y.max() + 10.0 * (abs(y).max() + 1.0)
    pts2 = np.vstack([pts, [x[0], big], [x[-1], big]])
    hull = ConvexHull(pts2)
    v = [i for i in hull.vertices if i < len(x)]
    v = np.array(sorted(set(v)))
    return np.interp(x, x[v], y[v])

class HB:
    def __init__(self, p, e, N=4001):
        self.p, self.e = p, e
        th = np.linspace(0, np.pi / 2, N)
        r = np.sin(th) ** 2
        r = np.unique(np.concatenate([r, [p, 1 - p, 0.5]]))
        self.r = r
        self.H1 = h(r) + h(p) - h(star(r, p))      # H(X|Y1) at prior r
        self.H2 = e * h(r)                          # H(X|Y2) at prior r
        self.e1 = np.minimum(np.minimum(r, 1 - r), p)
        self.e2 = e * np.minimum(r, 1 - r)
        self.H1c = 1.0 + h(p) - 1.0                 # h(p)
        self.H2c = e

    def dual(self, lam, mu1, mu2, D1, D2):
        G1 = lower_hull_eval(self.r, -self.H1 + mu1 * self.e1)
        G2 = lower_hull_eval(self.r, -self.H2 + mu2 * self.e2)
        Phi = (1 - lam) * self.H1 + lam * self.H2 + G1 + G2
        return lam * self.H1c + (1 - lam) * self.H2c - mu1 * D1 - mu2 * D2 + Phi.min()

    def value(self, D1, D2, x0=None):
        f = lambda v: -self.dual(min(max(v[0], 0), 1), abs(v[1]), abs(v[2]), D1, D2)
        best = None
        starts = [x0] if x0 is not None else []
        starts += [(0.0, 1.0, 2.0), (1.0, 2.0, 1.0), (0.5, 3.0, 3.0)]
        for s in starts:
            res = minimize(f, s, method="Nelder-Mead",
                           options=dict(xatol=1e-6, fatol=1e-9, maxiter=1500))
            if best is None or res.fun < best.fun:
                best = res
        v = best.x
        return -best.fun, (min(max(v[0], 0), 1), abs(v[1]), abs(v[2]))

# ---------------------------------------------------------------- minimax
AMAPS = list(itertools.product(range(2), repeat=2))
BMAPS = list(itertools.product(range(2), repeat=3))

class Minimax:
    def __init__(self, p, e, alpha=0.0):
        beta = (p - (1 - e) * alpha) / e
        P = np.zeros((2, 2, 3))
        for x in range(2):
            for y1 in range(2):
                fl = (y1 != x)
                P[x, y1, x] += 0.5 * (1 - e) * (alpha if fl else 1 - alpha)
                P[x, y1, 2] += 0.5 * e * (beta if fl else 1 - beta)
        nA, nB = len(AMAPS), len(BMAPS)
        W = cp.Variable((2, nA * nB), nonneg=True)
        self.D1 = cp.Parameter(nonneg=True); self.D2 = cp.Parameter(nonneg=True)
        cons = [cp.sum(W, axis=1) == 1]
        WA = [sum(W[:, ia * nB + ib] for ib in range(nB)) for ia in range(nA)]
        WB = [sum(W[:, ia * nB + ib] for ia in range(nA)) for ib in range(nB)]
        Pz = P.reshape(2, 6); pz = Pz.sum(0)
        Pxy1 = P.sum(2); py1 = Pxy1.sum(0); Pxy2 = P.sum(1); py2 = Pxy2.sum(0)
        ts = []
        for z in range(6):
            if pz[z] < 1e-15: continue
            pxz = Pz[:, z] / pz[z]
            for k in range(nA * nB):
                Pw = pxz[0] * W[0, k] + pxz[1] * W[1, k]
                for x in range(2):
                    c = Pz[x, z]
                    if c > 1e-15:
                        ts.append(cp.rel_entr(c * W[x, k], c * Pw))
        IX = cp.sum(cp.hstack(ts))
        def IZ(Wm, side):
            out = []
            for y1 in range(2):
                for y2 in range(3):
                    z = y1 * 3 + y2
                    if pz[z] < 1e-15: continue
                    pxz = Pz[:, z] / pz[z]
                    pxs = Pxy1[:, y1] / py1[y1] if side == 1 else Pxy2[:, y2] / py2[y2]
                    for w in Wm:
                        out.append(cp.rel_entr(pz[z] * (pxz[0] * w[0] + pxz[1] * w[1]),
                                               pz[z] * (pxs[0] * w[0] + pxs[1] * w[1])))
            return cp.sum(cp.hstack(out))
        self.L1 = (IX + IZ(WA, 1)) / LN2
        self.L2 = (IX + IZ(WB, 2)) / LN2
        d1 = 0; d2 = 0
        for ia, am in enumerate(AMAPS):
            for x in range(2):
                d1 = d1 + sum(Pxy1[x, y] for y in range(2) if am[y] != x) * WA[ia][x]
        for ib, bm in enumerate(BMAPS):
            for x in range(2):
                d2 = d2 + sum(Pxy2[x, y] for y in range(3) if bm[y] != x) * WB[ib][x]
        t = cp.Variable()
        cons += [t >= self.L1, t >= self.L2, d1 <= self.D1, d2 <= self.D2]
        self.prob = cp.Problem(cp.Minimize(t), cons)
        self.W = W

    def value(self, D1, D2):
        self.D1.value = D1; self.D2.value = D2
        self.prob.solve(solver=cp.CLARABEL)
        return self.prob.value
