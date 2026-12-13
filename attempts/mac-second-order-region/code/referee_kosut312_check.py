#!/usr/bin/env python3
"""Referee check (2026-12-13) of Claim 7 of 2026-12-12-claude-opus-5-5-coop-tight-and-adder.md:
the alleged error in Kosut, "A second-order converse bound for the multiple-access channel via
wringing dependence" (arXiv:2007.15664v2 eqs. (305), (310)-(312); same numbering in the accepted
manuscript, IEEE T-IT 68(6), 2022, NSF-PAR copy).

Written independently of the attempt's adder_mac_dispersion.py.

Channel (Kosut Sec. VI-A): inputs X, Y in {0,1}; output Z = e w.p. g, Z = X + Y w.p. 1 - g.
Uniform independent inputs (the unique sum-rate-optimal product input).

Part A (exact, Fractions).  Information densities in bits are integers here:
   i12 = log2 W(z|x,y)/P_Z(z),   i1 = log2 W(z|x,y)/P_{Z|Y}(z|y)    (Kosut's S1 = sum, S2 = user 1).
   Computes, for g in a rational grid,
     V_iid   = Cov[(i12, i1)]                              (Tan-Kosut 2014, Def. 13)
     V_cc    = Cov[i] - Cov E[i|X] - Cov E[i|Y]            (Scarlett-Martinez-Guillen i Fabregas, eq. (13))
     V_joint = E Cov[i | X, Y]                             (SMG eq. (25); not attainable without cooperation)
   and the matrix in Kosut (312): g(1-g) [[5/2, 3/2], [3/2, 1]].
   Every entry is a polynomial of degree <= 2 in g, so agreement of an identity at >= 3 distinct
   g values proves it for all g; we test 41 values.
   Also checks Kosut (305): Var_{W_xy}[i12] = g(1-g)(1 + 3*1(x=y)), not (1 + 4*1(x=y)).

Part B.  Second-order sum-rate coefficient (alpha = 1) in nats, eps = 1e-3:
   sqrt(V_11) * Phi^{-1}(eps) * ln 2, for (312) and for V_iid = V_cc.

Part C (optional; needs the SVG of Kosut's Fig. 3).  Digitises the plotted "Lower bound" curves
   of Fig. 3(a) (weighted sum rate vs alpha, g = 1/4) and Fig. 3(b) (sum rate vs g) from the
   vector graphics and compares them with the lower bound computed from (312) and from V_iid.
   Generate the SVG with
       pdftocairo -svg -f 27 -l 27 2007.15664v2.pdf fig3_v2.svg
   (page 27 of the arXiv v2 PDF) and run
       python3 referee_kosut312_check.py fig3_v2.svg
   Axis limits are read from the printed tick labels: x in [0,1]; y in [-1.8,-0.6] for (a),
   y in [-1.8,0.2] for (b); the plotted quantity is L(alpha,eps) * ln 2 (nats), see (310).

Floating point is used only in Parts B-C (scipy bivariate normal CDF, abs. error ~1e-6), which
are a figure-reading check, not a certificate.
"""
import math
import re
import sys
from fractions import Fraction as F
from itertools import product

import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.stats import multivariate_normal, norm


# ---------------------------------------------------------------- Part A (exact)
def ilog2(r):
    """Exact log2 of a positive Fraction that is an integer power of 2."""
    r = F(r)
    k = 0
    while r >= 2:
        r /= 2
        k += 1
    while r < 1:
        r *= 2
        k -= 1
    assert r == 1, "not a power of two"
    return k


def joint_table(g):
    g = F(g)
    W = lambda z, x, y: g if z == 'e' else ((1 - g) if z == x + y else F(0))
    outs = (0, 1, 2, 'e')
    pZ = {z: sum(F(1, 4) * W(z, x, y) for x in (0, 1) for y in (0, 1)) for z in outs}
    pZy = {(z, y): sum(F(1, 2) * W(z, x, y) for x in (0, 1)) for z in outs for y in (0, 1)}
    rows = []  # (prob, x, y, i12, i1)
    for x, y, z in product((0, 1), (0, 1), outs):
        w = W(z, x, y)
        if w:
            rows.append((F(1, 4) * w, x, y, ilog2(w / pZ[z]), ilog2(w / pZy[(z, y)])))
    return rows


def cov2(pts):
    """pts: list of (weight, (u, v)); weights sum to the total mass used for normalisation."""
    m = sum(p for p, _ in pts)
    mu = [sum(p * v[k] for p, v in pts) / m for k in range(2)]
    return [[sum(p * (v[i] - mu[i]) * (v[j] - mu[j]) for p, v in pts) / m for j in range(2)]
            for i in range(2)]


def matrices(g):
    rows = joint_table(g)
    Viid = cov2([(p, (a, b)) for p, _, _, a, b in rows])

    def cond_means(key):
        grp = {}
        for r in rows:
            grp.setdefault(key(r), []).append(r)
        out = []
        for rs in grp.values():
            m = sum(r[0] for r in rs)
            out.append((m, (sum(r[0] * r[3] for r in rs) / m, sum(r[0] * r[4] for r in rs) / m), rs))
        return out

    CX = cov2([(m, v) for m, v, _ in cond_means(lambda r: r[1])])
    CY = cov2([(m, v) for m, v, _ in cond_means(lambda r: r[2])])
    Vcc = [[Viid[i][j] - CX[i][j] - CY[i][j] for j in range(2)] for i in range(2)]
    Vjoint = [[F(0)] * 2 for _ in range(2)]
    per_xy = {}
    for m, _, rs in cond_means(lambda r: (r[1], r[2])):
        c = cov2([(r[0], (r[3], r[4])) for r in rs])
        per_xy[(rs[0][1], rs[0][2])] = c[0][0]
        for i in range(2):
            for j in range(2):
                Vjoint[i][j] += m * c[i][j]
    return Viid, Vcc, Vjoint, per_xy


def part_a():
    print("Part A: exact matrices, order (sum, user 1), units bit^2")
    grid = [F(k, 40) for k in range(41)]
    for g in grid:
        gb = 1 - g
        Viid, Vcc, Vjoint, per_xy = matrices(g)
        K = [[F(5, 2) * g * gb, F(3, 2) * g * gb], [F(3, 2) * g * gb, g * gb]]
        assert Vjoint == K, g                       # (312) is the conditional (V_joint) matrix
        assert Vcc == Viid, g                       # main effects vanish for this channel
        assert Viid[0][0] - K[0][0] == gb * gb / 4  # missing term in the sum entry
        assert Viid[0][1] == K[0][1] and Viid[1][1] == K[1][1]
        for (x, y), v in per_xy.items():            # Kosut (305) typo
            assert v == g * gb * (1 + 3 * (x == y)), (g, x, y)
    for g in (F(0), F(1, 4), F(1, 2)):
        Viid, _, Vjoint, _ = matrices(g)
        print(f"  g={g}: V_iid=V_cc={[[str(a) for a in r] for r in Viid]}  (312)=V_joint={[[str(a) for a in r] for r in Vjoint]}")
    print("  identities V_cc = V_iid, (312) = V_joint, V_iid - (312) = diag((1-g)^2/4, 0),")
    print("  and Var_{W_xy}(i12) = g(1-g)(1+3*1(x=y)) hold at all 41 grid points (degree <= 2 => all g).\n")


# ---------------------------------------------------------------- Part B
def Lalpha(alpha, V, eps):
    """sup{alpha s1 + (1-alpha) s2 : P(S1 >= s1, S2 >= s2) >= 1 - eps}, (S1,S2) ~ N(0,V)."""
    z = norm.ppf(eps)
    if alpha >= 1:
        return math.sqrt(V[0][0]) * z
    if alpha <= 0:
        return math.sqrt(V[1][1]) * z
    mvn = multivariate_normal(mean=[0, 0], cov=V)
    surv = lambda s1, s2: mvn.cdf([-s1, -s2])  # P(S1>=s1,S2>=s2) by symmetry

    def s2_of(s1):
        lo, hi = -40.0, math.sqrt(V[1][1]) * z + 1e-9
        if surv(s1, lo) < 1 - eps:
            return None
        return brentq(lambda s2: surv(s1, s2) - (1 - eps), lo, hi, xtol=1e-10)

    s1max = math.sqrt(V[0][0]) * z  # s1 must be below this
    def neg(s1):
        s2 = s2_of(s1)
        return 1e9 if s2 is None else -(alpha * s1 + (1 - alpha) * s2)
    res = minimize_scalar(neg, bounds=(s1max - 8 * math.sqrt(V[0][0]), s1max - 1e-9), method='bounded',
                          options={'xatol': 1e-8})
    return -res.fun


def part_b(eps=1e-3):
    print("Part B: alpha = 1 sum-rate coefficient, eps = 1e-3, nats")
    g = 0.25
    gb = 1 - g
    for name, v in (("(312) / V_joint", 2.5 * g * gb), ("V_iid = V_cc   ", 2.5 * g * gb + gb * gb / 4)):
        print(f"  g=1/4, {name}: {math.sqrt(v) * norm.ppf(eps) * math.log(2):.4f}")
    print(f"  g=0 (noiseless adder): (312) gives 0; V_iid gives {0.5 * norm.ppf(eps) * math.log(2):.4f}\n")


# ---------------------------------------------------------------- Part C
def parse_svg(path):
    s = open(path).read()
    paths = []
    for m in re.finditer(r'<path[^>]*>', s):
        t = m.group(0)
        st = re.search(r'stroke="rgb\(([^)]*)\)"', t)
        d = re.search(r' d="([^"]*)"', t)
        if not st or not d:
            continue
        rgb = tuple(float(c.strip().rstrip('%')) for c in st.group(1).split(','))
        tr = re.search(r'transform="matrix\(([^)]*)\)"', t)
        a, b, c, dd, e, f = (map(float, tr.group(1).split(',')) if tr else (1, 0, 0, 1, 0, 0))
        nums = list(map(float, re.findall(r'-?\d+\.?\d*(?:e-?\d+)?', d.group(1))))
        pts = [(a * x + c * y + e, b * x + dd * y + f) for x, y in zip(nums[0::2], nums[1::2])]
        paths.append((rgb, pts))
    return paths


def part_c(svg, eps=1e-3):
    print(f"Part C: digitised Fig. 3 lower-bound curves from {svg}")
    paths = parse_svg(svg)
    gray = [p for rgb, p in paths if all(abs(c - 14.89) < 0.5 for c in rgb)]
    orange = [p for rgb, p in paths if rgb[0] > 90 and 65 < rgb[1] < 72 and len(p) > 50]
    red = [p for rgb, p in paths if 80 < rgb[0] < 90 and 30 < rgb[1] < 35 and len(p) > 50]
    # axes boxes: cluster gray segment points by the curve they surround
    def box_for(curve):
        cx = sum(x for x, _ in curve) / len(curve)
        cy = sum(y for _, y in curve) / len(curve)
        best = None
        for p in gray:
            xs = [x for x, _ in p]; ys = [y for _, y in p]
            if len(p) == 2 and abs(xs[0] - xs[1]) < 1e-6 and abs(ys[0] - ys[1]) > 50:  # vertical axis line
                if min(ys) <= cy <= max(ys):
                    best = (best or []) + [(xs[0], min(ys), max(ys))]
        xl = sorted(b[0] for b in best)
        # nearest vertical lines left and right of the curve centre
        left = max(x for x in xl if x <= cx + 1e-6); right = min(x for x in xl if x >= cx - 1e-6)
        ys = [b for b in best if b[0] in (left, right)]
        return left, right, min(b[1] for b in ys), max(b[2] for b in ys)

    g_grid = np.linspace(0, 1, 2001)
    for curve in orange:
        x0, x1, y0, y1 = box_for(curve)
        has_red = any(box_for(r)[:2] == (x0, x1) and min(y for _, y in r) >= y0 - 1 and max(y for _, y in r) <= y1 + 1
                      for r in red)
        sub = 'a' if has_red else 'b'
        ylo, yhi = (-1.8, -0.6) if sub == 'a' else (-1.8, 0.2)
        # orientation: SVG y grows downward
        data = [((x - x0) / (x1 - x0), yhi - (y - y0) / (y1 - y0) * (yhi - ylo)) for x, y in curve]
        if sub == 'b':
            errs = {}
            for name, extra in (("(312)", 0.0), ("V_iid", 1.0)):
                e = []
                for t, yv in data:
                    v = 2.5 * t * (1 - t) + extra * (1 - t) ** 2 / 4
                    e.append(abs(yv - math.sqrt(v) * norm.ppf(eps) * math.log(2)))
                errs[name] = (max(e), np.median(e))
            print(f"  Fig. 3(b) (sum rate vs g): {len(data)} points; plotted y at g=0: {data[0][1]:+.4f}, "
                  f"min {min(y for _, y in data):+.4f}")
            for k, (mx, md) in errs.items():
                print(f"     vs {k}: max |diff| = {mx:.4f}, median = {md:.4f}")
        else:
            g = 0.25; gb = 1 - g
            K = [[2.5 * g * gb, 1.5 * g * gb], [1.5 * g * gb, g * gb]]
            Vt = [[K[0][0] + gb * gb / 4, K[0][1]], [K[1][0], K[1][1]]]
            idx = np.linspace(0, len(data) - 1, 21).astype(int)
            e1, e2 = [], []
            for i in idx:
                al, yv = data[i]
                al = min(max(al, 0.0), 1.0)
                e1.append(abs(yv - Lalpha(al, K, eps) * math.log(2)))
                e2.append(abs(yv - Lalpha(al, Vt, eps) * math.log(2)))
            print(f"  Fig. 3(a) (weighted sum vs alpha, g=1/4): {len(data)} points; plotted y at alpha=1: "
                  f"{data[-1][1]:+.4f}")
            print(f"     vs (312): max |diff| over 21 alphas = {max(e1):.4f}")
            print(f"     vs V_iid: max |diff| over 21 alphas = {max(e2):.4f}")
    print()


if __name__ == "__main__":
    part_a()
    part_b()
    if len(sys.argv) > 1:
        part_c(sys.argv[1])
