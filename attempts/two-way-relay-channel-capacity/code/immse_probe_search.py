"""Float search (numpy/scipy) for the design parameters of the refined strict
converse in 2026-12-13-claude-opus-5-5-immse-probes.md (Claims 2-5).

Inequality (nats), for every code with deficit x and every design
(gam, beta, t, mu, ls) with 0 < gam, beta >= 0, 2*beta*gam <= 1, a <= 1, 0 < ls < 1/2:

    G(x) / (2 K)  <=  r(x)                                   (*)

 b = 1+S, c = ln(b)/2, p = b(1-exp(-2x)), kap = sqrt(S p),
 G = 2(c-x) - ln(1+2S+2kap)/2,
 lam = t sqrt(gam), e = t gam, v = 1+lam^2, alpha = mu sqrt(gam),
 cA = sqrt(gam) - alpha(1+e),  cB = -beta sqrt(gam) - alpha(1-beta e),
 u  = (1-alpha lam)^2 + alpha^2 + (cA^2+cB^2) S + 2|cA cB| kap,
 Lf = ((1-beta e)^2 S + v)/b,   a = (1+e(1-beta)/2)/sqrt(v),
 mid = e^2 (1+beta)^2 (S+kap)/(4v),
 eta = 2x, sig2 = (eta - ln(1-2 ls)/2)/ls,
 R = sqrt(2 eta) + eta + sqrt(2 eta sig2) + 2 eta,
 r = x + ln(u Lf)/2 + mid + R,
 K = 1 + (1 - 2 beta gam)/(gam (1+beta)^2).

If (*) fails at x*, it fails at every x <= x*, so C_sym(S) <= (c - x*)/ln 2 bits.
Variants: 1 = I-MMSE only (beta=0, codex alpha, codex replacement cost F),
2 = + score refinement, 3 = + weighted-difference probes and free (t, mu).
Usage: python3 immse_probe_search.py      (about 2-4 minutes)
"""
import numpy as np
from scipy.optimize import minimize

LN2 = np.log(2)


def margin(S, x, gam, beta, t, mu, variant=3, ls=None):
    b = 1 + S; c = 0.5 * np.log(b)
    p = b * (1 - np.exp(-2 * x)); kap = np.sqrt(S * p)
    G = 2 * (c - x) - 0.5 * np.log(1 + 2 * S + 2 * kap)
    lam = t * np.sqrt(gam); e = t * gam; v = 1 + lam ** 2
    al = mu * np.sqrt(gam)
    cA = np.sqrt(gam) - al * (1 + e); cB = -beta * np.sqrt(gam) - al * (1 - beta * e)
    u = (1 - al * lam) ** 2 + al ** 2 + (cA ** 2 + cB ** 2) * S + 2 * abs(cA * cB) * kap
    Lf = ((1 - beta * e) ** 2 * S + v) / b
    a = (1 + e * (1 - beta) / 2) / np.sqrt(v)
    mid = e ** 2 * (1 + beta) ** 2 * (S + kap) / (4 * v)
    eta = 2 * x
    if variant >= 2:
        if ls is None:
            ls = min(0.25, max(np.sqrt(eta), 1e-30))
        sig2 = (eta - 0.5 * np.log(1 - 2 * ls)) / ls
        R = np.sqrt(2 * eta) + eta + np.sqrt(2 * eta * sig2) + 2 * eta
    else:  # codex: 2 F(eta), F = 2 eta + sqrt(2 eta (4 eta + 2 ln 2))
        R = 2 * (2 * eta + np.sqrt(2 * eta * (4 * eta + 2 * LN2)))
    r = x + 0.5 * np.log(u * Lf) + mid + R
    K = 1 + (1 - 2 * beta * gam) / (gam * (1 + beta) ** 2)
    ok = (a <= 1) and (2 * beta * gam <= 1)
    return (G / (2 * K) - r) if ok else -1e3


def best(S, x, variant=3):
    b = 1 + S
    cand = (-1e9, None)
    betas = [0.0] if variant < 3 else [0, .01, .02, .05, .1, .2, .5, 1]
    for beta in betas:
        for lg in np.linspace(-8, 0, 81):
            gam = 10 ** lg
            t, mu = (b + beta * S, (b + beta * S) / (1 + 2 * S)) if variant == 3 else (b, 1.0)
            m = margin(S, x, gam, beta, t, mu, variant)
            if m > cand[0]:
                cand = (m, (gam, beta, t, mu))
    g, be, t, mu = cand[1]
    if variant < 3:
        f = lambda z: -margin(S, x, np.exp(z[0]), 0.0, b, 1.0, variant)
        res = minimize(f, [np.log(g)], method="Nelder-Mead", options=dict(xatol=1e-12, fatol=1e-22))
        return -res.fun, (float(np.exp(res.x[0])), 0.0, b, 1.0)
    f = lambda z: -margin(S, x, np.exp(z[0]), abs(z[1]), z[2], z[3], 3)
    res = minimize(f, [np.log(g), be, t, mu], method="Nelder-Mead",
                   options=dict(xatol=1e-13, fatol=1e-22, maxiter=40000))
    z = res.x
    return -res.fun, (float(np.exp(z[0])), float(abs(z[1])), float(z[2]), float(z[3]))


def largest_x(S, variant):
    lo, hi = 1e-40, 1.0
    for _ in range(90):
        mid = np.sqrt(lo * hi)
        if best(S, mid, variant)[0] > 0:
            lo = mid
        else:
            hi = mid
    return lo


if __name__ == "__main__":
    for S in (0.1, 0.5, 1.0, 3.0, 10.0, 100.0):
        row = []
        for var in (1, 2, 3):
            xs = largest_x(S, var)
            row.append(xs)
        xc = row[2] * 0.98
        m, par = best(S, xc, 3)
        print("S=%-6g x*[v1,v2,v3] nats = %.4e %.4e %.4e | bits v3 = %.4e" % (S, *row, row[2] / LN2))
        print("    certify at x=%.6e: margin=%.3e params gam=%.9g beta=%.9g t=%.9g mu=%.9g"
              % (xc, m, *par))
