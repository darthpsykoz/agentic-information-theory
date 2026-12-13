"""Shared-bias LAN test of 2026-12-11 Claim 1, recentred at a bias x0.

Local parameters at centre x0 (depolarizing, Z-basis letters (I+xZ)/2):
  beta = eta^2/(1-eta^2 x0^2)                       Bob (classical sign)
  c    = 2b/(1-x0^2) + w (d^2 x0/L)^2/(1-L^2)       Eve classical parts
  j    = w (d r/L)^2,  commutator rr = L            Eve oscillator
with a=1-p, b=p/3, w=a+b, r=(a-b)/w, d=sqrt(1-r^2), L=sqrt(r^2+d^2 x0^2).
Condition (T -> infinity):  beta > c + j/g_inf,
  g_inf = 1 - rr^2/(2(1+sqrt(1-rr^2 c/(c+j)))).
Finite T: compare D_B = beta/(2(1+beta T)) with
  D_E = c/(2(1+cT)) + j/(2(1+cT)^2 f(v)), v=1+j T/(1+cT), f(v)=(v+sqrt(v(v-rr^2)))/2.
"""
import numpy as np
from scipy.optimize import brentq

def local(p, x0, errors=3):
    a, b = 1 - p, p / errors
    if errors == 3:
        ccl, eta = 2 * b, a - b
    else:
        ccl, eta = 0.0, a
    w = a + b; r = (a - b) / w; d = np.sqrt(1 - r * r)
    L = np.sqrt(r * r + (d * x0) ** 2)
    beta = eta ** 2 / (1 - (eta * x0) ** 2)
    c = ccl / (1 - x0 ** 2) + w * (d * d * x0 / L) ** 2 / (1 - L ** 2)
    j = w * (d * r / L) ** 2
    return beta, c, j, L

def margin_inf(p, x0, errors=3):
    beta, c, j, rr = local(p, x0, errors)
    ginf = 1 - rr ** 2 / (2 * (1 + np.sqrt(1 - rr ** 2 * c / (c + j))))
    return beta - c - j / ginf

def margin_T(p, x0, T, errors=3):
    beta, c, j, rr = local(p, x0, errors)
    DB = beta / (2 * (1 + beta * T))
    v = 1 + j * T / (1 + c * T)
    f = (v + np.sqrt(v * (v - rr ** 2))) / 2
    DE = c / (2 * (1 + c * T)) + j / (2 * (1 + c * T) ** 2 * f)
    return DB - DE

if __name__ == "__main__":
    for errors in (3, 2):
        xs = np.linspace(0, 0.95, 96)
        best = []
        for x0 in xs:
            try:
                pt = brentq(lambda p: margin_inf(p, x0, errors), 0.05, 0.33 if errors == 3 else 0.33)
            except ValueError:
                pt = np.nan
            best.append(pt)
        best = np.array(best)
        i = np.nanargmax(best)
        print("errors", errors, "x0=0 threshold", best[0], "best", best[i], "at x0", xs[i])
