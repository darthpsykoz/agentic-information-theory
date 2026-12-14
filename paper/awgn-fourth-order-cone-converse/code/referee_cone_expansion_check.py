#!/usr/bin/env python3
"""Numerical sanity check (NOT a proof) of the cone-bound expansion j_n = L_n + U + o(1)
proved in Appendix D, and of the second-order quantile coefficient e used there.

j_n = -ln v_n(q_n), q_n = eps-quantile of S = cos(angle(Y, x)), computed from the exact law
P(S <= s) = E Phi(w sqrt(H) - sqrt(nP)), w = s/sqrt(1-s^2), H ~ chi^2_{n-1}, and
v_n(s) = (1/2) I_{1-s^2}((n-1)/2, 1/2) for s > 0.  mpmath, 30 digits.
"""
import mpmath as mp

mp.mp.dps = 30


def cdf_S(s, n, P):
    w = s / mp.sqrt(1 - s * s)
    k = mp.mpf(n - 1) / 2
    # H = 2G, G ~ Gamma(k,1); integrate in the standardized variable for stability
    def integrand(g):
        return mp.ncdf(w * mp.sqrt(2 * g) - mp.sqrt(n * P)) * mp.exp((k - 1) * mp.log(g) - g - mp.loggamma(k))
    c, sd = k, mp.sqrt(k)
    return mp.quad(integrand, [max(mp.mpf(0), c - 12 * sd), c - 4 * sd, c, c + 4 * sd, c + 12 * sd])


def jn(n, P, eps):
    cst = mp.sqrt(P / (1 + P))
    B = mp.sqrt(1 + P / 2)
    tau = B * (1 + P) ** mp.mpf(-1.5)
    z = mp.sqrt(2) * mp.erfinv(2 * eps - 1)
    s0 = cst + tau * z / mp.sqrt(n)
    q = mp.findroot(lambda s: cdf_S(s, n, P) - eps, (s0 - 3 / mp.sqrt(n), s0 + 3 / mp.sqrt(n)), solver="illinois", tol=mp.mpf(10) ** -40)
    v = mp.betainc(mp.mpf(n - 1) / 2, mp.mpf(1) / 2, 0, 1 - q * q, regularized=True) / 2
    return -mp.log(v), q


def U(P, eps):
    z = mp.sqrt(2) * mp.erfinv(2 * eps - 1)
    S = (6 + 6 * P + 4 * P ** 2 + P ** 3) / (6 * (1 + P) ** 2 * (2 + P))
    return S * z ** 2 + P * (5 * P + 9) / (6 * (1 + P) * (2 + P)) + mp.log(2 * mp.pi * P / (1 + P) ** 2) / 2


for P, eps in [(1, 0.1), (3, 0.7), (0.5, 0.01)]:
    P = mp.mpf(P); eps = mp.mpf(eps)
    C = mp.log(1 + P) / 2
    V = P * (P + 2) / (2 * (1 + P) ** 2)
    z = mp.sqrt(2) * mp.erfinv(2 * eps - 1)
    rows = []
    for n in [1000, 4000, 16000]:
        j, q = jn(n, P, eps)
        L = n * C + mp.sqrt(n * V) * z + mp.log(n) / 2
        rows.append((n, j - L))
        print(f"P={float(P)} eps={float(eps)} n={n}: j_n-L_n={mp.nstr(j-L,10)}  U={mp.nstr(U(P,eps),10)}")
    # Richardson extrapolation in n^{-1/2}
    (n1, a1), (n2, a2), (n3, a3) = rows
    ext = 2 * a3 - a2  # n ratio 4 => sqrt ratio 2
    print(f"   extrapolated (n^-1/2 Richardson) = {mp.nstr(ext,10)}, diff from U = {mp.nstr(ext-U(P,eps),3)}")
