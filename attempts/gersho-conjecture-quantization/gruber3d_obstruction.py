"""Reproducible checks for 2026-12-12-claude-opus-5-5-gruber-3d-obstruction.md.

Run:  python3 gruber3d_obstruction.py          (numpy + scipy; ~1 minute)

Part A  exact second moments of convex polytopes (tetrahedral decomposition,
        exact up to float rounding) and the normalized second moment G.
Part B  exact comparison G(regular dodecahedron) < G(BCC) in Q(sqrt5)
        (rational arithmetic, no floating point).
Part C  mean face count of Voronoi cells of random *periodic* point sets
        (flat 3-torus) via the periodic Delaunay triangulation; shows the
        mean exceeds 14.
Part D  heuristic local search for low-G convex polytopes with at most m
        faces (m = 12, 13, 14): an upper estimate of g_m.
"""
import itertools
from fractions import Fraction as F

import numpy as np
from scipy.optimize import minimize
from scipy.spatial import ConvexHull, Delaunay, HalfspaceIntersection

PHI = (1 + 5 ** 0.5) / 2


# ---------------------------------------------------------------- Part A
def second_moment(V):
    """Return (G, number of facets, volume) of conv(V)."""
    V = np.asarray(V, float)
    h = ConvexHull(V)
    o = V.mean(0)
    vol, m1, m2 = 0.0, np.zeros(3), 0.0
    for s in h.simplices:
        a, b, c = V[s] - o
        v = abs(np.dot(a, np.cross(b, c))) / 6
        P = [np.zeros(3), a, b, c]
        S = sum(P)
        vol += v
        m1 += v * S / 4
        # int_T |x|^2 dx = vol/20 * (sum |v_i|^2 + |sum v_i|^2)
        m2 += v / 20 * (sum(p @ p for p in P) + S @ S)
    cen = m1 / vol
    m2c = m2 - vol * cen @ cen
    # merge coplanar triangles to count true facets
    eq = np.round(h.equations, 9)
    nf = len({tuple(e) for e in eq})
    return m2c / (3 * vol ** (5 / 3)), nf, vol


def solids():
    cube = list(itertools.product([-1, 1], repeat=3))
    dodec = cube + [p for s in (-1, 1) for t in (-1, 1) for p in
                    [(0, s / PHI, t * PHI), (s / PHI, t * PHI, 0), (t * PHI, 0, s / PHI)]]
    ico = [p for s in (-1, 1) for t in (-1, 1) for p in
           [(0, s, t * PHI), (s, t * PHI, 0), (t * PHI, 0, s)]]
    to = set()
    for perm in itertools.permutations([0, 1, 2]):
        for s in itertools.product([-1, 1], repeat=2):
            v = [0, 0, 0]
            v[perm[1]] = s[0]
            v[perm[2]] = 2 * s[1]
            to.add(tuple(v))
    rd = cube + [tuple(2 * s * (i == k) for i in range(3)) for k in range(3) for s in (-1, 1)]
    return [("cube", cube), ("rhombic dodecahedron (FCC)", rd),
            ("truncated octahedron (BCC)", sorted(to)),
            ("regular dodecahedron", dodec), ("regular icosahedron", ico)]


def part_a():
    print("Part A: normalized second moments")
    for name, V in solids():
        G, nf, _ = second_moment(V)
        print(f"  {name:28s} facets={nf:3d}  G={G:.8f}")
    print(f"  BCC closed form 19/(192*2^(1/3)) = {19 / (192 * 2 ** (1 / 3)):.8f}")
    print(f"  ball 1/(5(4pi/3)^(2/3))          = {1 / (5 * (4 * np.pi / 3) ** (2 / 3)):.8f}")
    gd = (39 * PHI + 28) / (300 * ((15 + 7 * 5 ** 0.5) / 4) ** (2 / 3))
    print(f"  dodecahedron closed form         = {gd:.8f}")


# ---------------------------------------------------------------- Part B
class Q5:
    """a + b*sqrt5 with rational a, b."""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(s, o):
        return Q5(s.a + o.a, s.b + o.b)

    def __sub__(s, o):
        return Q5(s.a - o.a, s.b - o.b)

    def __mul__(s, o):
        return Q5(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)

    def sign(s):
        # sign of a + b sqrt5, exactly
        a, b = s.a, s.b
        if a >= 0 and b >= 0:
            return 1 if (a > 0 or b > 0) else 0
        if a <= 0 and b <= 0:
            return -1 if (a < 0 or b < 0) else 0
        sa = 1 if a > 0 else -1
        return sa if a * a > 5 * b * b else -sa


def part_b():
    # G_dod = M / (3 V^(2/3)),  M = (39 phi + 28)/100 (edge 1),  V = (15+7 sqrt5)/4.
    # G_dod < G_BCC  <=>  M^3 * 2 * 192^3 < 27 * 19^3 * V^2 (cubing positive numbers).
    phi = Q5(F(1, 2), F(1, 2))
    M = (Q5(39) * phi + Q5(28)) * Q5(F(1, 100))
    V = Q5(F(15, 4), F(7, 4))
    lhs = M * M * M * Q5(2 * 192 ** 3)
    rhs = Q5(27 * 19 ** 3) * V * V
    d = rhs - lhs
    print("Part B: 27*19^3*V^2 - 2*192^3*M^3 = %s + %s*sqrt5 ; sign = %s"
          % (d.a, d.b, d.sign()))
    # also the edge-1 mean |x|^2 against the numeric hull value
    V0 = [v for n, v in solids() if n == "regular dodecahedron"][0]
    V0 = np.array(V0) / (2 / PHI)  # edge length of that model is 2/phi
    h = ConvexHull(V0)
    vol = h.volume
    G, _, _ = second_moment(V0)
    print("  check: hull volume %.10f vs (15+7sqrt5)/4 = %.10f" % (vol, (15 + 7 * 5 ** .5) / 4))
    print("  check: 3*G*V^(2/3) = %.10f vs (39phi+28)/100 = %.10f"
          % (3 * G * vol ** (2 / 3), (39 * PHI + 28) / 100))


# ---------------------------------------------------------------- Part C
def periodic_mean_faces(N, rng):
    X = rng.random((N, 3))
    shifts = np.array(list(itertools.product([-1, 0, 1], repeat=3)))
    Y = np.concatenate([X + s for s in shifts])
    centre = int(np.where((shifts == 0).all(1))[0][0])
    tri = Delaunay(Y)
    indptr, ind = tri.vertex_neighbor_vertices
    lo, hi = centre * N, (centre + 1) * N
    deg = [indptr[i + 1] - indptr[i] for i in range(lo, hi)]
    return float(np.mean(deg))


def part_c():
    rng = np.random.default_rng(20261212)
    print("Part C: mean number of Voronoi faces, random periodic sets (seed 20261212)")
    for N in (200, 1000, 3000):
        print(f"  N={N:5d} points per torus: mean faces = {periodic_mean_faces(N, rng):.4f}")
    print("  Poisson-Voronoi value 2 + 48 pi^2/35 = %.4f" % (2 + 48 * np.pi ** 2 / 35))


# ---------------------------------------------------------------- Part D
def G_halfspaces(u):
    """u = (m unit normals as 2m angles, m offsets). Polytope {x: n_i.x <= d_i}."""
    m = len(u) // 3
    th, ph, d = u[:m], u[m:2 * m], np.abs(u[2 * m:]) + 1e-3
    n = np.stack([np.sin(th) * np.cos(ph), np.sin(th) * np.sin(ph), np.cos(th)], 1)
    hs = np.hstack([n, -d[:, None]])
    try:
        H = HalfspaceIntersection(hs, np.zeros(3))
        pts = H.intersections
        if not np.all(np.isfinite(pts)) or np.abs(pts).max() > 50:
            return 1.0
        return second_moment(pts)[0]
    except Exception:
        return 1.0


def dodec_normals():
    # facet normals of the regular dodecahedron = icosahedron vertices
    return [p for s in (-1, 1) for t in (-1, 1) for p in
            [(0, s, t * PHI), (s, t * PHI, 0), (t * PHI, 0, s)]]


def part_d(trials=4, maxfev=8000):
    rng = np.random.default_rng(7)
    print("Part D (heuristic): best G found for convex polytopes with <= m faces", flush=True)
    for m in (12, 13, 14):
        best = 1.0
        starts = []
        base = np.array(dodec_normals(), float)
        extra = rng.normal(size=(m - 12, 3))
        starts.append(np.vstack([base, extra]))       # dodecahedron (+ random extra faces)
        for _ in range(trials):
            starts.append(rng.normal(size=(m, 3)))     # random normals
        for v in starts:
            v = v / np.linalg.norm(v, axis=1)[:, None]
            th = np.arccos(np.clip(v[:, 2], -1, 1))
            ph = np.arctan2(v[:, 1], v[:, 0])
            d0 = np.ones(m)
            d0[12:] = 1.15  # extra faces start slightly outside the dodecahedron
            u0 = np.concatenate([th, ph, d0])
            r = minimize(G_halfspaces, u0, method="Nelder-Mead",
                         options={"maxfev": maxfev, "xatol": 1e-8, "fatol": 1e-12,
                                  "adaptive": True})
            best = min(best, r.fun)
            print(f"    m={m} start -> {r.fun:.7f}", flush=True)
        print(f"  m={m}: G <= {best:.7f}", flush=True)


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
