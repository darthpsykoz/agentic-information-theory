"""Numerical check of Claim 6 (first-order structure), numpy/scipy only.
At x = 0 (kap = 0), with alpha = mu sqrt(gam), lam = t sqrt(gam), e = t gam:
  ln(u Lf) = gam * Phi(beta, t, mu) + O(gam^2),
  Phi = mu^2 (1+2S) - 2 mu (t + S - beta S) + S (1+beta^2) + (t^2 - 2 beta t S)/(1+S),
  min over (t, mu) = beta^2 S/(1+S), at t = 1+S+beta S, mu = 1 (alpha = sqrt(gam)).
We compare a difference quotient at
gam = 1e-10 with the closed form, and minimise Phi numerically."""
import numpy as np
from scipy.optimize import minimize


def lnuLf(S, gam, beta, t, mu):
    b = 1 + S; sg = np.sqrt(gam); lam, e, al = t * sg, t * gam, mu * sg
    v = 1 + lam ** 2
    cA = sg - al * (1 + e); cB = -beta * sg - al * (1 - beta * e)
    u = (1 - al * lam) ** 2 + al ** 2 + (cA ** 2 + cB ** 2) * S
    Lf = ((1 - beta * e) ** 2 * S + v) / b
    return np.log1p(u * Lf - 1)


def Phi(S, beta, t, mu):
    return mu ** 2 * (1 + 2 * S) - 2 * mu * (t + S - beta * S) + S * (1 + beta ** 2) + (t ** 2 - 2 * beta * t * S) / (1 + S)


rng = np.random.default_rng(0)
worst = 0
for _ in range(200):
    S, beta, t, mu = rng.uniform(0.1, 10), rng.uniform(0, 2), rng.uniform(0.5, 20), rng.uniform(0, 2)
    g = 1e-10
    worst = max(worst, abs(lnuLf(S, g, beta, t, mu) / g - Phi(S, beta, t, mu)) / (1 + abs(Phi(S, beta, t, mu))))
print("max relative mismatch of difference quotient vs Phi over 200 random points: %.2e" % worst)
for S in (0.5, 1, 3, 10):
    for beta in (0, 0.1, 0.5, 1):
        res = minimize(lambda z: Phi(S, beta, z[0], z[1]), [1.0, 0.5])
        print("S=%-4g beta=%-4g min Phi=%.10f  beta^2 S/b=%.10f  argmin t=%.6f (b+beta S=%.6f) mu=%.6f"
              % (S, beta, res.fun, beta ** 2 * S / (1 + S), res.x[0], 1 + S + beta * S, res.x[1]))
