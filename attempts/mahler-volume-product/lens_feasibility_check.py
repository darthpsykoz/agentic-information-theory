#!/usr/bin/env python3
"""Independent Monte Carlo audit of the lens / feasible-basis argument for the
symmetric Mahler inequality (OpenAI preprint, Sept. 22 2026, Sections 3, 5, 6)
and of the root-count refinement in attempts/mahler-volume-product/
2026-12-12-codex-new-r1-d.md (Claim 1).

For a strip body A = {x : |b_i x| <= 1} with pairwise nonproportional rows:
  S = sum over bases I of P{ b_j B_I^{-1} (F(e^{i theta_i}))_{i in I} in closed lens
                             for all j }                      (preprint eq. (22))
The preprint proves 1 <= S = (d!/4^d) int_A |Sigma_X| dX <= (d!/4^d) |A||A°|.
This script estimates S by Monte Carlo and compares with the exact
(d!/4^d)|A||A°| computed by convex hulls.  For m = d+1 rows it also estimates
1 + E N, where N = number of roots 0<|zeta|<1 of sum_j c_j F(a_j zeta) = 0
(c = left null vector of the row matrix, a_j independent uniform unit phases),
counted by the argument principle on |zeta| = 1.

Usage: python3 lens_feasibility_check.py [--n N] [--seed SEED] [--quick]
Default parameters (used for the attempt file): N = 400000 samples per basis,
N_root = 20000 root-count samples, seed = 20261212.
"""
import argparse
import itertools
import math

import numpy as np
from scipy.integrate import cumulative_simpson
from scipy.spatial import ConvexHull, HalfspaceIntersection

CATALAN = 0.915965594177219015054603514932

# ---------------------------------------------------------------- the lens
# lambda(1-eta) = (2/pi) int_0^eta log cot(pi u/4) du  (preprint proof of Lemma 3.2)
# split log cot(pi u/4) = -log(pi u/4) + log((pi u/4)/tan(pi u/4)) (second part smooth)
_ETA = np.linspace(0.0, 2.0, 2_000_001)
_x = np.pi * _ETA / 4
with np.errstate(divide="ignore", invalid="ignore"):
    _smooth = np.where(_x > 0, np.log(_x / np.tan(np.where(_x > 0, _x, 1.0))), 0.0)
_sing = np.where(_ETA > 0, _ETA - _ETA * np.log(np.where(_ETA > 0, np.pi * _ETA / 4, 1.0)), 0.0)
_INT = _sing + cumulative_simpson(_smooth, x=_ETA, initial=0.0)
_LAM_GRID = (2 / np.pi) * _INT  # lambda(1-eta) for eta in [0,2]; even in t


def lam(t):
    """Half-width lambda(t), |t| <= 1 (values outside clipped)."""
    eta = 1.0 - np.minimum(np.abs(t), 1.0)
    return np.interp(eta, _ETA, _LAM_GRID)


def in_closed_lens(v, tol=0.0):
    return (np.abs(v.imag) <= 1.0 + tol) & (np.abs(v.real) <= lam(v.imag) + tol)


def F_boundary(theta):
    """F(e^{i theta}) via the closed form of Lemma 3.1."""
    th = np.mod(theta + np.pi / 2, 2 * np.pi) - np.pi / 2  # in [-pi/2, 3pi/2)
    right = th <= np.pi / 2
    s = np.where(right, th, th - np.pi)
    t = 2 * s / np.pi
    val = lam(t) + 1j * t
    return np.where(right, val, -val)


def F_series(z, terms=200000):
    j = np.arange(terms)
    return 8 / np.pi**2 * np.sum((-1.0) ** j * z ** (2 * j + 1) / (2 * j + 1) ** 2)


# ---------------------------------------------------------------- bodies
def reduce_rows(B):
    """Drop proportional duplicates, keeping the largest row on each line."""
    out = []
    for b in B:
        bn = b / np.linalg.norm(b)
        for k, c in enumerate(out):
            cn = c / np.linalg.norm(c)
            if abs(abs(bn @ cn) - 1) < 1e-12:
                if np.linalg.norm(b) > np.linalg.norm(c):
                    out[k] = b
                break
        else:
            out.append(b)
    return np.array(out, float)


def volume_product(B):
    d = B.shape[1]
    hs = np.vstack([np.hstack([B, -np.ones((len(B), 1))]),
                    np.hstack([-B, -np.ones((len(B), 1))])])
    A = HalfspaceIntersection(hs, np.zeros(d))
    volA = ConvexHull(A.intersections).volume
    volC = ConvexHull(np.vstack([B, -B])).volume
    return volA * volC


def estimate_S(B, n, rng):
    m, d = B.shape
    S, var = 0.0, 0.0
    for I in itertools.combinations(range(m), d):
        BI = B[list(I)]
        if abs(np.linalg.det(BI)) < 1e-12:
            continue
        others = [j for j in range(m) if j not in I]
        t = rng.uniform(-1, 1, size=(n, d))
        eps = rng.choice([-1.0, 1.0], size=(n, d))
        w = eps * lam(t) + 1j * t                  # law of F(e^{i theta}), eq. (11)
        Z = np.linalg.solve(BI, w.T).T            # n x d complex
        ok = np.ones(n, bool)
        for j in others:
            ok &= in_closed_lens(Z @ B[j])
        p = ok.mean()
        S += p
        var += p * (1 - p) / n
    return S, math.sqrt(var)


def estimate_root_excess(B, n, rng, grid=4096):
    """E N for m = d+1 rows: nonzero roots of sum_j c_j F(a_j zeta) in the disk."""
    m, d = B.shape
    assert m == d + 1
    _, _, vt = np.linalg.svd(B.T)
    c = vt[-1]                                     # c @ B = 0
    phi = np.linspace(0, 2 * np.pi, grid, endpoint=False)
    counts = np.empty(n)
    for k in range(n):
        alpha = rng.uniform(0, 2 * np.pi, size=m)
        G = sum(c[j] * F_boundary(alpha[j] + phi) for j in range(m))
        dang = np.angle(np.roll(G, -1) / G)
        wind = int(round(dang.sum() / (2 * np.pi)))
        counts[k] = wind - 1                       # remove the simple zero at 0
    return counts.mean(), counts.std() / math.sqrt(n), counts


def cases():
    e = np.eye
    out = []
    out.append(("d2 square (Hanner)", e(2)))
    out.append(("d2 hexagon e1,e2,e1+e2", np.array([[1, 0], [0, 1], [1, 1.]])))
    out.append(("d3 cube (Hanner)", e(3)))
    out.append(("d3 octahedron (Hanner)", np.array([[1, 1, 1], [1, 1, -1], [1, -1, 1], [-1, 1, 1.]])))
    out.append(("d3 [-1,1]^2 (+)_1 [-1,1] (Hanner)",
                np.array([[1, 0, 1], [1, 0, -1], [0, 1, 1], [0, 1, -1.]])))
    out.append(("d3 cube cap |x1+x2+x3|<=1", np.vstack([e(3), np.ones((1, 3))])))
    out.append(("d4 cross-polytope (Hanner)",
                np.array([[1, s1, s2, s3] for s1 in (1, -1) for s2 in (1, -1) for s3 in (1, -1)], float)))
    out.append(("d4 square (+)_1 square (Hanner)",
                np.array([[1 if a == 0 else 0, 1 if a == 1 else 0, s if b == 0 else 0, s if b == 1 else 0]
                          for a in (0, 1) for b in (0, 1) for s in (1, -1)], float)))
    out.append(("d4 cube cap |sum x|<=1 (codex Claim 3 body)", np.vstack([e(4), np.ones((1, 4))])))
    rng = np.random.default_rng(7)
    for d, m in [(2, 4), (3, 5), (3, 7), (4, 6), (4, 8)]:
        out.append((f"d{d} random Gaussian rows m={m}", rng.standard_normal((m, d))))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=400000)
    ap.add_argument("--nroot", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=20261212)
    ap.add_argument("--quick", action="store_true")
    a = ap.parse_args()
    if a.quick:
        a.n, a.nroot = 40000, 2000
    rng = np.random.default_rng(a.seed)

    print("lens sanity: lambda(0) =", float(lam(np.array(0.0))), " 8G/pi^2 =", 8 * CATALAN / np.pi**2)
    th = np.array([0.3, 1.2, 2.0, 4.0, 5.9])
    err = max(abs(F_boundary(x) - F_series(np.exp(1j * x))) for x in th)
    print(f"lens sanity: max |closed form - series| on 5 boundary points = {err:.2e}")
    print()
    print(f"{'body':48s} {'S (MC)':>16s} {'d!P/4^d':>9s} {'1+E N':>16s}")
    for name, B in cases():
        B = reduce_rows(np.asarray(B, float))
        m, d = B.shape
        S, se = estimate_S(B, a.n, rng)
        ub = math.factorial(d) * volume_product(B) / 4**d
        root = ""
        if m == d + 1:
            EN, se2, _ = estimate_root_excess(B, a.nroot, rng)
            root = f"{1 + EN:.4f}+-{se2:.4f}"
        print(f"{name:48s} {S:.4f}+-{se:.4f}  {ub:9.4f} {root:>16s}")


if __name__ == "__main__":
    main()
