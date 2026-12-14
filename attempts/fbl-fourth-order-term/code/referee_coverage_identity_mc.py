#!/usr/bin/env python3
"""Referee Monte Carlo check of the exact excess-error identity (4) in
attempts/fbl-fourth-order-term/2026-12-14-codex-scheduled.md, in a small dimension.

For an equal-power code {sqrt(nP) x_i} with ML (= maximum-cosine) decoding,

    eps_ML - F_n(ln M) = (1/M) int_0^M D_n(t) (-dg_n(t)),   D_n(t) = min(t,1) - A_n(t) >= 0,

where A_n(t) is the uniform measure of the union of the M caps of area t/M, and g_n(t) is the
directional output density (relative to uniform) at the boundary of such a cap.

We compute the three quantities by independent routes:
  (i)   eps_ML by direct channel simulation with argmax_j <x_j, Y>;
  (ii)  F_n(ln M) = Pr[v_n(S) > 1/M] by direct channel simulation (cone bound);
  (iii) the right side by numerical Stieltjes integration of D_n against -dg_n, with A_n from
        uniform-direction Monte Carlo and g_n from 1-D quadrature of the radial integral.
Identity check: (i) - (ii) ~= (iii) within Monte Carlo error.  Parameters: n = 4, P = 1,
M = 6 random code (seed 1), 4e6 channel samples, 4e6 uniform samples.
"""
import numpy as np
from scipy import integrate, special

rng = np.random.default_rng(1)
n, P, M = 4, 1.0, 6
R = np.sqrt(n * P)
X = rng.standard_normal((M, n))
X /= np.linalg.norm(X, axis=1, keepdims=True)


def v(s):
    """Pr(U.x >= s) for U uniform on S^{n-1}."""
    s = np.asarray(s, dtype=float)
    out = 0.5 * special.betainc((n - 1) / 2, 0.5, 1 - s * s)
    return np.where(s >= 0, out, 1 - out)


def v_inv(p):
    lo, hi = -1.0, 1.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if v(mid) > p:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


area = 2 * np.pi ** (n / 2) / special.gamma(n / 2)


def psi(s):
    """Directional density of Y = R x + Z relative to uniform, at cosine s with x."""
    f = lambda r: r ** (n - 1) * np.exp(-(r * r - 2 * R * r * s + R * R) / 2)
    val, _ = integrate.quad(f, 0, np.inf)
    return area * val / (2 * np.pi) ** (n / 2)


# sanity: psi integrates to 1 against the cosine density
cosdens = lambda s: (1 - s * s) ** ((n - 3) / 2) * special.gamma(n / 2) / (special.gamma((n - 1) / 2) * np.sqrt(np.pi))
norm_chk, _ = integrate.quad(lambda s: psi(s) * cosdens(s), -1, 1)
print("int psi dsigma =", norm_chk)

N = 4_000_000
# (i) and (ii): channel simulation, codeword index uniform
idx = rng.integers(0, M, N)
Y = R * X[idx] + rng.standard_normal((N, n))
corr = Y @ X.T
eps_ml = np.mean(np.argmax(corr, axis=1) != idx)
S = corr[np.arange(N), idx] / np.linalg.norm(Y, axis=1)
F_cone = np.mean(v(S) > 1.0 / M)
print(f"(i)  eps_ML (simulated)        = {eps_ml:.5f} +/- {np.sqrt(eps_ml*(1-eps_ml)/N):.5f}")
print(f"(ii) F_n(ln M) cone (simulated)= {F_cone:.5f} +/- {np.sqrt(F_cone*(1-F_cone)/N):.5f}")

# (iii) coverage functional
U = rng.standard_normal((N, n))
U /= np.linalg.norm(U, axis=1, keepdims=True)
Tstar = M * v(np.max(U @ X.T, axis=1))           # first cap-area parameter covering U
tgrid = np.concatenate([np.linspace(1e-4, 1, 400), np.linspace(1, M, 400)[1:]])
A = np.searchsorted(np.sort(Tstar), tgrid, side="right") / N
D = np.minimum(tgrid, 1) - A
g = np.array([psi(v_inv(t / M)) for t in tgrid])
# Stieltjes sum of D against -dg (g decreasing); midpoint values of D
dg = -np.diff(g)
rhs = np.sum(0.5 * (D[1:] + D[:-1]) * dg) / M
# add the piece [0, 1e-4]: D = 0 there up to MC error (A(t) <= t)
print(f"min D_n(t) on grid = {D.min():.5f}  (should be >= 0 up to MC error)")
print(f"(iii) (1/M) int D_n (-dg_n)   = {rhs:.5f}")
print(f"(i)-(ii)                       = {eps_ml - F_cone:.5f}")
assert abs((eps_ml - F_cone) - rhs) < 3e-3
print("identity (4) confirmed within Monte Carlo/quadrature error")
