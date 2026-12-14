"""Referee-2 floating-point exploration (NOT a certificate) of how far the target's
method can be pushed, for 2026-12-13-codex-scheduled.md.

S1  Largest composition floor w0 from the constant-composition sphere-packing
    exclusion E_sp(r,w) = min_{x: I(w,x) <= r} w D(x||p) < a - r (Z-type test
    channels are the only admissible ones, so this is the exact limit of Claim 1).
S2  Threshold with optimal piecewise-constant tangents (N = 1, 2, 4, 8 pieces) and
    with the pointwise-optimal tangent ODE F' = -m ln(1-(sigma-F)/m).
S3  Threshold if the floor w0 is raised by a constant-weight straight-line bound
    E(r,w) <= (1-r/R2) T w(1-w) + (r/R2) E_sp(R2,w)  ([sketch] in the referee file).
Run time ~2 min.  Nats throughout.
"""
import numpy as np
from math import log, sqrt, exp
from scipy.optimize import brentq, minimize


def h(u):
    return 0.0 if u <= 0 or u >= 1 else -u * log(u) - (1 - u) * log(1 - u)


def D(x, p):
    return x * log(x / p) + (1 - x) * log((1 - x) / (1 - p))


def params(z):
    p = z * z; T = -2 * log(z); q = z / (1 + z); a = log(2) - log(1 + z)
    S = log(2) - h(q); r = h(0.5 - sqrt(q * (1 - q))); t = log(2) - (1 + z) * h(q) / 2
    return p, T, q, a, S, r, t


def I(w, x):
    return h((1 - x) * w) - w * h(x)


def Esp(R, w, p):
    if I(w, p) <= R:
        return 0.0
    x = brentq(lambda x: I(w, x) - R, p, 1 - 1e-15)
    return w * D(x, p)


def w0_sp(z):
    p, T, q, a, S, r, t = params(z)
    w = 1e-4
    while Esp(r, w, p) < a - r:
        w += 1e-4
    return w - 1e-4


def w0_line(z):
    p, T, q, a, S, r, t = params(z)
    def line(w):
        best = Esp(r, w, p)
        for R2 in np.linspace(r * 1.001, 0.6, 400):
            best = min(best, (1 - r / R2) * T * w * (1 - w) + (r / R2) * Esp(R2, w, p))
        return best
    w = w0_sp(z)
    while line(w) < a - r:
        w += 5e-4
    return w - 5e-4


def AB(lams, T):
    N = len(lams); A = 1 - exp(-sum(lams) / N); B = 0.0
    for k, l in enumerate(lams):
        x0, x1 = k / N, (k + 1) / N; tail = sum(lams[k + 1:]) / N
        B += (l - 1 - log(l)) * exp(-tail - l * x1) * (exp((l - T) * x1) - exp((l - T) * x0)) / (l - T)
    return A, B


def margin_pw(z, lams, w0):
    p, T, q, a, S, r, t = params(z)
    A, B = AB(lams, T); s = q / 2
    w = max(w0, 1 - s * sqrt(A / B))
    deriv = 1 - B - 2 * A * s / (1 - w0) if w == w0 else 1 - B - 2 * sqrt(A * B)
    return T * (A * s * s / (1 - w) - B * (w - s)) - (r - S), deriv


def opt_pw(z, N, w0):
    f = lambda v: (lambda m: -m[0] if m[1] > 0 else 1)(margin_pw(z, list(np.exp(v)), w0))
    res = minimize(f, np.log([1.5] * N), method='Nelder-Mead',
                   options={'xatol': 1e-7, 'fatol': 1e-11, 'maxiter': 6000})
    return -res.fun, np.exp(res.x)


def F1_ode(s, w, T, N=300):
    sig = s * s / (1 - w); F = 0.0; dx = 1.0 / N
    def phi(x, F):
        m = (w - s) * exp(-T * x); d = sig - F
        if d <= 0: return 0.0
        if d >= m: return 1e9
        return -m * log(1 - d / m)
    for k in range(N):
        x = k * dx
        k1 = phi(x, F); k2 = phi(x + dx / 2, F + dx / 2 * k1)
        k3 = phi(x + dx / 2, F + dx / 2 * k2); k4 = phi(x + dx, F + dx * k3)
        F += dx / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    return F


def margin_ode(z, w0):
    p, T, q, a, S, r, t = params(z)
    return min((a - r) - T * (s - min(F1_ode(s, w, T) for w in np.linspace(w0, 0.99, 80)))
               for s in np.linspace(0.02, q / 2, 15))


if __name__ == "__main__":
    for z in (0.70, 0.678, 0.6772, 0.67):
        print(f"S1: z={z}: w0 from sphere-packing exclusion = {w0_sp(z):.4f}")
    for N in (1, 2, 4, 8):
        zt = brentq(lambda z: opt_pw(z, N, w0_sp(z))[0], 0.672, 0.70, xtol=2e-6)
        print(f"S2: {N}-piece optimal tangents + SP floor: threshold z={zt:.6f}, p={zt*zt:.6f}")
    zt = brentq(lambda z: margin_ode(z, w0_sp(z)), 0.674, 0.68, xtol=2e-5)
    print(f"S2: pointwise-optimal tangent ODE + SP floor: threshold z={zt:.5f}, p={zt*zt:.5f}")
    zt = brentq(lambda z: opt_pw(z, 8, w0_line(z))[0], 0.655, 0.675, xtol=2e-4)
    print(f"S3: 8 pieces + straight-line floor [sketch]: threshold z~{zt:.4f}, p~{zt*zt:.4f}, w0~{w0_line(zt):.4f}")
