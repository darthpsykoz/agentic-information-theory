"""Random-switch DF rate with an explicit discrete relay constellation (float estimates).

Normalisation (real model, nats): Y = sqrt(d) Xs 1{L} + Xr + Z at the destination, with
Xr = 0 in listen slots (prob g) and Xr in the received-amplitude scale, E[Xr^2] <= r.
Source: Gaussian of variance 1/g (whole-block unit power) in listen slots, silent in
transmit slots.  DF (Cover--El Gamal, relay input V = (S_r, X_r)) gives

    R = min{ g c(a/g),  g c(d/g) + I(V; Y) },   c(z) = log(1+z)/2.

Transmit constellation: points +-(g0 + k*Delta), k = 0..K-1, P propto exp(-nu x^2),
total mass (1-g); optionally an extra zero-point mass e (relay silent while in T).
"""
import numpy as np
from scipy.optimize import brentq, minimize

LOG2 = np.log(2.0)


def c(z):
    return 0.5 * np.log1p(z)


def constellation(g, r, g0, Delta, K=None, e=0.0):
    """Return points, masses (transmit part, total 1-g) with power exactly r (bisect nu)."""
    if K is None:
        K = int(np.ceil((8 * np.sqrt(r / max(1 - g - e, 1e-9)) + 4) / Delta)) + 1
    s = g0 + Delta * np.arange(K)
    pts = np.concatenate([-s[::-1], s])

    def power(lognu):
        w = np.exp(-np.exp(lognu) * pts ** 2 + np.exp(lognu) * g0 ** 2)
        w = w / w.sum() * (1 - g - e)
        return float(w @ pts ** 2) - r

    lo, hi = -30.0, 10.0
    if power(lo) < 0:  # cannot reach power r even with flat weights: widen
        return None
    if power(hi) > 0:
        return None
    ln = brentq(power, lo, hi, xtol=1e-14)
    w = np.exp(-np.exp(ln) * pts ** 2 + np.exp(ln) * g0 ** 2)
    w = w / w.sum() * (1 - g - e)
    keep = w > 1e-300
    pts, w = pts[keep], w[keep]
    if e > 0:
        pts = np.concatenate([pts, [0.0]])
        w = np.concatenate([w, [e]])
    return pts, w


def I_VY(g, d, pts, w, ny=None):
    """I(V;Y) with V in {L} u pts.  Mixture: g N(0, 1+d/g) + sum w_k N(x_k, 1)."""
    vL = 1 + d / g
    span = max(np.abs(pts).max() + 12, 12 * np.sqrt(vL))
    dy = 0.02
    y = np.arange(-span, span + dy, dy)
    f = g * np.exp(-y ** 2 / (2 * vL)) / np.sqrt(2 * np.pi * vL)
    for i in range(0, len(pts), 256):
        P, W = pts[i:i + 256], w[i:i + 256]
        f += (W[:, None] * np.exp(-(y[None, :] - P[:, None]) ** 2 / 2)).sum(0) / np.sqrt(2 * np.pi)
    hY = -np.sum(np.where(f > 0, f * np.log(np.maximum(f, 1e-300)), 0)) * dy
    hcond = g * 0.5 * np.log(2 * np.pi * np.e * vL) + (1 - g) * 0.5 * np.log(2 * np.pi * np.e)
    return hY - hcond


def rate(g, a, d, r, g0, Delta, e=0.0):
    cs = constellation(g, r, g0, Delta, e=e)
    if cs is None:
        return -np.inf, -np.inf
    pts, w = cs
    return g * c(a / g), g * c(d / g) + I_VY(g, d, pts, w)


def C_det_upper(a, d, r):
    """max_g min{ g c((a+d)/g) + d/2, (1-g) c((sqrt d + sqrt r)^2/(1-g)) + d/2 } (float)."""
    rr = (np.sqrt(d) + np.sqrt(r)) ** 2
    f = lambda g: g * c((a + d) / g) - (1 - g) * c(rr / (1 - g))
    g = brentq(f, 1e-12, 1 - 1e-12, xtol=1e-15)
    return g * c((a + d) / g) + d / 2, g


def best_D(g, r, d=0.0, x0=(2.0, 0.8)):
    """Maximise I(V;Y) over (g0, Delta) for fixed listen fraction g."""
    def obj(z):
        g0, De = np.exp(z)
        cs = constellation(g, r, g0, De)
        if cs is None:
            return 10.0
        return -I_VY(g, d, *cs)
    res = minimize(obj, np.log(x0), method="Nelder-Mead",
                   options=dict(xatol=1e-4, fatol=1e-9, maxiter=400))
    return -res.fun, np.exp(res.x)
