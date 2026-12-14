#!/usr/bin/env python3
"""Illustrative finite-n comparison (float64; NOT a proof).

For n in {20, 50, 100, 200, 300} the file finite_n_priors.json stores a
numerically optimal prior pi_n (atoms, weights) of the n-trial binomial channel,
obtained by Blahut-Arimoto followed by Newton's method on the
Karush-Kuhn-Tucker equations.  This script does not trust the file: it
re-evaluates the a-posteriori bracket

        I(pi_n) <= C_n <= max_{0<=p<=1} D(Bin(n,p) || Q_{pi_n})

(the maximum is located on a fine arcsine grid and refined by a bounded
scalar optimiser), and then prints

  y_n     = sqrt(n) (C_n - (1/2) ln(n pi/(2e)))          -> kappa,
  D_n/2   = (Z_n - e^{C_n})/2                             -> B,
  n p_{n,1}                                               -> x_1,
  e^{C_n} pi_n({0})                                       -> w_0,
  sqrt(n) pi_n({0})                                       -> w_0 sqrt(2e/pi),

where Z_n = sum_s C(n,s) exp(h_s + h_{n-s} - h_n), h_s = s H_{s-1}.
Usage: python3 finite_n_table.py     (a few seconds; needs numpy, scipy)
"""
import json
import math
import os

import numpy as np
from scipy import optimize, special

HERE = os.path.dirname(os.path.abspath(__file__))
KAPPA = (1.289114545, 1.289114818)    # certified enclosures (poisson_certify.py)
B_ENC = (0.057634956761, 0.057635058971)


def logW(n, p):
    p = np.atleast_1d(np.asarray(p, float))
    s = np.arange(n + 1)
    lb = special.gammaln(n + 1) - special.gammaln(s + 1) - special.gammaln(n - s + 1)
    with np.errstate(divide='ignore', invalid='ignore'):
        a = np.where(s[None, :] == 0, 0.0, s[None, :] * np.log(p[:, None]))
        b = np.where(s[None, :] == n, 0.0, (n - s[None, :]) * np.log1p(-p[:, None]))
    return lb[None, :] + a + b


def divergence(n, p, logQ):
    lw = logW(n, p)
    w = np.exp(lw)
    t = np.where(w > 0, w * (np.where(w > 0, lw, 0.0) - logQ[None, :]), 0.0)
    return t.sum(1)


def bracket(n, atoms, w):
    logQ = np.log(w @ np.exp(logW(n, atoms)))
    lower = float(w @ divergence(n, atoms, logQ))
    g = np.sin(np.pi * np.linspace(0, 1, 40001) / 2) ** 2
    Dv = divergence(n, g, logQ)
    upper = float(Dv.max())
    for i in np.argsort(Dv)[-200:]:
        lo, hi = g[max(i - 1, 0)], g[min(i + 1, len(g) - 1)]
        r = optimize.minimize_scalar(lambda p: -divergence(n, np.array([p]), logQ)[0],
                                     bounds=(lo, hi), method='bounded',
                                     options={'xatol': 1e-15})
        upper = max(upper, -r.fun)
    return lower, upper


def Z(n):
    H = np.concatenate([[0.0], np.cumsum(1.0 / np.arange(1, n + 1))])   # H_0..H_n
    h = np.array([s * H[s - 1] if s > 0 else 0.0 for s in range(n + 1)])
    s = np.arange(n + 1)
    lb = special.gammaln(n + 1) - special.gammaln(s + 1) - special.gammaln(n - s + 1)
    return float(np.exp(lb + h + h[::-1] - h[n]).sum())


def main():
    P = json.load(open(os.path.join(HERE, 'finite_n_priors.json')))
    ys = {}
    print('  n  k_n   C_n (nats)          bracket width   y_n        D_n/2      n p_n1    e^C pi0   sqrt(n) pi0')
    for key in sorted(P, key=int):
        n = int(key)
        atoms = np.array([float(a) for a in P[key]['atoms']])
        w = np.array([float(v) for v in P[key]['weights']])
        lo, up = bracket(n, atoms, w)
        C = 0.5 * (lo + up)
        y = math.sqrt(n) * (C - 0.5 * math.log(n * math.pi / (2 * math.e)))
        Dn2 = (Z(n) - math.exp(C)) / 2
        ys[n] = y
        print('%4d %3d  %.15f  %.1e   %.6f   %.7f  %.5f   %.6f  %.5f'
              % (n, len(atoms), C, up - lo, y, Dn2, n * atoms[1],
                 math.exp(C) * w[0], math.sqrt(n) * w[0]))
    ns = np.array([100.0, 200.0, 300.0])
    coef = np.linalg.solve(np.vstack([np.ones(3), ns ** -0.5, 1 / ns]).T,
                           np.array([ys[100], ys[200], ys[300]]))
    print('fit y_n = k0 + k1 n^(-1/2) + k2 n^(-1) through n = 100, 200, 300: k0 = %.5f'
          % coef[0])
    print('limit:            kappa in [%.9f, %.9f], B in [%.12f, %.12f],'
          % (KAPPA + B_ENC))
    print('                  x_1 in (2.4285, 2.4575), w_0 in [0.947470, 0.948078],'
          ' w_0 sqrt(2e/pi) in [1.24638, 1.24719]')


if __name__ == '__main__':
    main()
