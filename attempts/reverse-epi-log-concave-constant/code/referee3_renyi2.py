"""Referee-3: numerical checks of the Renyi-2 claims (Claim 2) of
2026-12-13-gemini-4-neon-audit-and-extensions.md.

Quantities (natural logs): e^{h_2(Z)} = 1/int f_Z^2, T_Z = 2 int f_Z^2, s_Z = e^{h(Z)-1}.
  R(X,Y) := e^{h_2(X+Y)} / (e^{h_2(X)} + e^{h_2(Y)})       (claim: R <= 1)
  sT(Z)  := s_Z T_Z                                         (claim: <= 1, Lemma 2.1)
Densities are random log-concave f = exp(-V) with V convex piecewise linear (random
kinks, random slopes, optional hard truncation on either side), evaluated on a uniform grid;
sums by FFT convolution.  Also: exact closed forms at exponentials of different scales /
orientations (equality), and a hill-climb that maximises R from random starts.

Usage: python3 referee3_renyi2.py [n_random] [seed]
"""
import sys
import numpy as np
from scipy.signal import fftconvolve

DX = 0.002
X = np.arange(-40, 40, DX)


def density(params):
    """params: (slopes increasing, kinks increasing, left cut, right cut)."""
    slopes, kinks, lo, hi = params
    V = np.full_like(X, slopes[0] * X)
    # convex piecewise linear: V(x) = slopes[0] x + sum_j (slopes[j]-slopes[j-1]) (x-kink_j)_+
    for j in range(1, len(slopes)):
        V = V + (slopes[j] - slopes[j - 1]) * np.clip(X - kinks[j - 1], 0, None)
    V = V - V[(X >= lo) & (X <= hi)].min()
    f = np.where((X >= lo) & (X <= hi), np.exp(-np.clip(V, None, 700)), 0.0)
    m = f.sum() * DX
    if not np.isfinite(m) or m <= 0:
        return None
    f = f / m
    if f[0] > 1e-12 or f[-1] > 1e-12:     # mass escaping the window
        return None
    return f


def rand_params(rng):
    k = rng.integers(1, 5)
    kinks = np.sort(rng.uniform(-3, 3, k))
    slopes = np.sort(rng.uniform(-4, 4, k + 1))
    # guarantee integrability: need a left cut if slopes[0] >= 0 ... handled by window test
    lo = rng.uniform(-6, 0) if rng.random() < 0.4 else -np.inf
    hi = rng.uniform(0, 6) if rng.random() < 0.4 else np.inf
    if slopes[0] >= 0 and lo == -np.inf:
        slopes[0] = -abs(rng.uniform(0.3, 3))
        slopes = np.sort(slopes)
    if slopes[-1] <= 0 and hi == np.inf:
        slopes[-1] = abs(rng.uniform(0.3, 3))
        slopes = np.sort(slopes)
    scale = np.exp(rng.uniform(-0.7, 0.7))
    return (slopes / scale, kinks * scale, lo * scale, hi * scale)


def l2sq(f):
    return np.sum(f * f) * DX


def ent(f):
    m = f > 0
    return -np.sum(f[m] * np.log(f[m])) * DX


def R(f, g):
    s = np.clip(fftconvolve(f, g, mode="same") * DX, 0, None)
    return (1 / l2sq(s)) / (1 / l2sq(f) + 1 / l2sq(g))


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
    # --- exact equality cases (closed form): exponentials with scales c1, c2 ---
    # int f^2 = 1/(2c); same orientation: Hypoexponential, int f_S^2 = 1/(2(c1+c2));
    # opposite: asymmetric Laplace, int f_S^2 = 1/(2(c1+c2)).  Either way 1/int f_S^2 =
    # 2(c1+c2) = 1/int f_X^2 + 1/int f_Y^2.  Grid confirmation:
    for c1, c2, sg in [(1, 1, 1), (1, 1, -1), (1, 3, 1), (1, 3, -1), (0.5, 2.5, -1)]:
        f = np.where(X >= 0, np.exp(-np.clip(X, 0, None) / c1) / c1, 0)
        g = np.where(sg * X >= 0, np.exp(-np.clip(sg * X, 0, None) / c2) / c2, 0)
        print(f"exp pair c=({c1},{c2}) orient {sg:+d}: R = {R(f, g):.5f} (exact 1)")
    # asymmetric Laplace inputs (equality in Lemma 2.1 but not in Claim 2)
    for a, b in [(1, 1), (1, 0.3)]:
        f = np.where(X >= 0, np.exp(-np.clip(X, 0, None) / a), np.exp(np.clip(X, None, 0) / b))
        f = f / (f.sum() * DX)
        print(f"AL({a},{b}) + AL({a},{b}): R = {R(f, f):.5f};  sT = "
              f"{np.exp(ent(f) - 1) * 2 * l2sq(f):.5f} (Lemma 2.1 equality)")
    # --- random pairs ---
    rmax, stmax, used = 0.0, 0.0, 0
    for _ in range(n):
        f, g = density(rand_params(rng)), density(rand_params(rng))
        if f is None or g is None:
            continue
        used += 1
        rmax = max(rmax, R(f, g))
        for h in (f, g):
            stmax = max(stmax, np.exp(ent(h) - 1) * 2 * l2sq(h))
    print(f"{used} random pairs: max R = {rmax:.5f}; max s*T = {stmax:.5f}")
    # --- hill climb on R over 2-piece potentials with truncations ---
    def unpack(v):
        # f: slopes (s0<s1) kink k, cut lo;  g similarly but reflected
        s = np.sort(v[0:2]); t = np.sort(v[4:6])
        return ((s, [v[2]], v[3], np.inf), (t, [v[6]], v[7], np.inf))
    best_overall = 0
    for start in range(12):
        v = np.array([0.5, 1.5, 0.5, -0.5, 0.5, 1.5, 0.5, -0.5]) + rng.normal(0, 0.4, 8)
        def score(v):
            pf, pg = unpack(v)
            f, g = density(pf), density(pg)
            if f is None or g is None:
                return -1
            if start % 2:
                g = g[::-1]
            return R(f, g)
        cur = score(v)
        step = 0.3
        for it in range(150):
            w = v + rng.normal(0, step, 8)
            sw = score(w)
            if sw > cur:
                v, cur = w, sw
            else:
                step *= 0.985
        best_overall = max(best_overall, cur)
        print(f"hill-climb start {start} (orient {'opp' if start % 2 else 'same'}): "
              f"R = {cur:.5f}")
    print(f"hill-climb best R = {best_overall:.5f} (grid error ~1e-3 near jumps)")


if __name__ == "__main__":
    main()
