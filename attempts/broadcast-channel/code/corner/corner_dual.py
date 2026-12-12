#!/usr/bin/env python3
"""Exact-envelope (grid) evaluation of the Marton corner and the UV corner
for ternary-input DMBCs with kappa(1) = kappa(2).

Marton corner at input law p in P1* (see attempt 2026-12-12, Claim 2):
    m*(p) = min_{lam in [0,1]} [ lam*f12(p) + Cav(G - lam*f12)(p) ],
    G     = f2K - Vex f2K,   f2K = I(X;Y2) - I(X;K),   f12 = I(X;Y2) - I(X;Y1).
UV corner at p:
    uv(p) = min( g(p), f12(p) - Vex f12(p) ),   g(p) = I(X;Y2|K).
Vex/Cav = lower convex / upper concave envelope on the input simplex,
computed exactly for the finite grid via the 3-D convex hull of lifted grid
points (lower facets -> triangulation -> piecewise-linear interpolation).

Grid effects: Vex_grid >= Vex, so the UV value printed is a LOWER estimate
of the UV corner at p; G_grid <= G, so the Marton value is an approximation
(not a bound) whose error shrinks with the grid (see refinement table).

Usage: python3 corner_dual.py N [instance]   (instance: case0 | bsc<d>)
"""
import sys
import numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import minimize_scalar
import matplotlib
matplotlib.use("Agg")
import matplotlib.tri as mtri  # noqa: E402

LOG2 = np.log(2.0)


def xlogx(a):
    a = np.asarray(a, float)
    out = np.zeros_like(a)
    m = a > 0
    out[m] = a[m] * np.log(a[m])
    return out


def MI_grid(P, Wm):
    """I(X;Y) in bits for every row of P (n x 3) through channel Wm (3 x m)."""
    PY = P @ Wm
    HY = -xlogx(PY).sum(1)
    HYX = P @ (-xlogx(Wm).sum(1))
    return (HY - HYX) / LOG2


def instance(name):
    if name == "case0":
        from corner_scan import random_channel
        rng0 = np.random.default_rng(7)
        random_channel(rng0, 2, 2)
        W2 = random_channel(rng0, 3, 3)
        e = rng0.uniform(0.0, 0.1, size=2)
        W1K = np.array([[1 - e[0], e[0]], [e[1], 1 - e[1]]])
        t = rng0.uniform(0.2, 0.8)
        W2[0] = t * W2[1] + (1 - t) * W2[2]
        return W1K, W2
    if name.startswith("bsc"):
        d = float(name[3:])
        return (np.array([[1 - d, d], [d, 1 - d]]),
                np.array([[.5, .5], [1, 0], [0, 1.]]))
    raise ValueError(name)


class Env:
    def __init__(self, N, W1K, W2):
        idx = [(i, j) for i in range(N + 1) for j in range(N + 1 - i)]
        P = np.array([(i, j, N - i - j) for i, j in idx], float) / N
        self.P, self.N = P, N
        self.x, self.y = P[:, 1] + 0.5 * P[:, 0], P[:, 0] * np.sqrt(3) / 2
        self.W1K, self.W2 = W1K, W2
        self.W1 = np.vstack([W1K[0], W1K[1], W1K[1]])
        self.WK = np.array([[1., 0], [0, 1], [0, 1]])
        self.IY1 = MI_grid(P, self.W1)
        self.IY2 = MI_grid(P, W2)
        self.IK = MI_grid(P, self.WK)
        self.f12 = self.IY2 - self.IY1
        self.f2K = self.IY2 - self.IK
        self.vex_f2K = self.vex(self.f2K)
        self.G = self.f2K - self.vex_f2K
        self.vex_f12 = self.vex(self.f12)

    def _interp(self, vals, which):
        """Lower convex envelope of the lifted grid points, as a
        LinearTriInterpolator (exact PL envelope of the finite data)."""
        pts = np.column_stack([self.x, self.y, vals])
        hull = ConvexHull(pts, qhull_options="Qt")
        low = hull.simplices[hull.equations[:, 2] < -1e-12]
        tri = mtri.Triangulation(self.x, self.y, triangles=low)
        return mtri.LinearTriInterpolator(tri, vals)

    def vex(self, vals):
        it = self._interp(vals, "low")
        out = np.asarray(it(self.x, self.y).filled(np.nan))
        return np.minimum(out, vals)

    def at(self, vals_env_interp, p):
        for eps in (0.0, 1e-12, 1e-10, 1e-8):
            pp = (1 - eps) * p + eps / 3
            X, Y = pp[1] + 0.5 * pp[0], pp[0] * np.sqrt(3) / 2
            v = vals_env_interp(X, Y)
            if not np.ma.is_masked(v):
                return float(v)
        raise RuntimeError("point outside triangulation")


def point_quantities(p, W1K, W2):
    W1 = np.vstack([W1K[0], W1K[1], W1K[1]])
    WK = np.array([[1., 0], [0, 1], [0, 1]])
    P = p[None, :]
    return (MI_grid(P, W1)[0], MI_grid(P, W2)[0], MI_grid(P, WK)[0])


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 120
    name = sys.argv[2] if len(sys.argv) > 2 else "case0"
    W1K, W2 = instance(name)
    E = Env(N, W1K, W2)
    # capacity-achieving law of receiver 1 on K
    r = minimize_scalar(lambda q: -MI_grid(np.array([[q, 1 - q, 0]]),
                                           np.vstack([W1K, W1K[1]]))[0],
                        bounds=(0, 1), method="bounded",
                        options={"xatol": 1e-13})
    q, C1 = r.x, -r.fun
    lams = np.linspace(0, 1, 101)
    # Cav(G - lam f12) interpolators, one per lambda
    cav = []
    for lam in lams:
        phi = E.G - lam * E.f12
        cav.append(E._interp(-phi, "low"))  # Cav(phi) = -Vex(-phi)
    vex12 = E._interp(E.f12, "low")
    print(f"instance={name} N={N} C1={C1:.7f} q*={q:.7f}")
    best_uv, best_m, best_new = (-1, None), (-1, None), (-1, None)
    for s in np.linspace(0, 1, 201):
        p = np.array([q, (1 - q) * s, (1 - q) * (1 - s)])
        iy1, iy2, ik = point_quantities(p, W1K, W2)
        f12 = iy2 - iy1
        g = iy2 - MI_grid(np.array([[q, 1 - q]]),
                          np.vstack([W2[0], s * W2[1] + (1 - s) * W2[2]]))[0]
        D = f12 - E.at(vex12, p)
        uv = min(g, D)
        vals = [lam * f12 - E.at(c, p) for lam, c in zip(lams, cav)]
        k = int(np.argmin(vals))
        m = vals[k]
        cavG = -E.at(cav[0], p)
        new = min(uv, cavG)
        if new > best_new[0]:
            best_new = (new, s, g, D, cavG)
        if uv > best_uv[0]:
            best_uv = (uv, s, g, D)
        if m > best_m[0]:
            best_m = (m, s, lams[k])
    print(f"UV corner   ~ {best_uv[0]:.7f} at s={best_uv[1]:.3f} "
          f"(g={best_uv[2]:.7f}, D={best_uv[3]:.7f})")
    print(f"Marton corner ~ {best_m[0]:.7f} at s={best_m[1]:.3f} (argmin lambda={best_m[2]:.2f})")
    print(f"New corner bound min(g,D,CavG_K) ~ {best_new[0]:.7f} at "
          f"s={best_new[1]:.3f} (g={best_new[2]:.7f}, D={best_new[3]:.7f}, "
          f"CavG_K={best_new[4]:.7f})")
    print(f"difference UV - Marton = {best_uv[0] - best_m[0]:+.7f}")


if __name__ == "__main__":
    main()
