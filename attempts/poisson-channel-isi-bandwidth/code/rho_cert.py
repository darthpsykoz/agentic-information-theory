"""Certified enclosure of rho(p0,p1) = spectral radius of the integral operator
   (K f)(x) = int_0^1 (p0*y + p1*x)^(-1/2) f(y) dy   on [0,1],
and of the high-SNR constant kappa = log(max(p0,p1)*rho) - (1/2) log(2*pi*e).

Method (Collatz-Wielandt): for a test function f > 0 that is piecewise constant
on cells [x_i, x_{i+1}], (Kf)(x) has the closed form
   sum_j f_j (2/p0) [sqrt(p0 y_{j+1} + p1 x) - sqrt(p0 y_j + p1 x)]
and is nonincreasing in x (K is nonincreasing in x, f >= 0).  Hence on cell i
   (Kf)(x_{i+1})/f_i <= (Kf)(x)/f_i <= (Kf)(x_i)/f_i,
and pairing with the positive left Perron eigenfunction gives
   min_i (Kf)(x_{i+1})/f_i <= rho <= max_i (Kf)(x_i)/f_i.
All quantities in the final inequalities are evaluated in mpmath interval
arithmetic (outward rounding); the test function f itself is an arbitrary
float vector (heuristically the discretized Perron vector), which does not
affect rigour.

Usage:  .venv/bin/python rho_cert.py  [N]
"""
import sys
import numpy as np
from mpmath import iv, mp, mpf, floor, ceil

GRADE = 3

def mesh(N):
    # graded mesh, exact binary floats; fine near x = 0 where K varies fastest
    return np.array([(i / N) ** GRADE for i in range(N + 1)])

def perron_vector(p0, p1, N):
    x = mesh(N)
    mid = 0.5 * (x[:-1] + x[1:])
    # collocation matrix with exact y-integrals over cells
    A = (2.0 / p0) * (np.sqrt(p0 * x[None, 1:] + p1 * mid[:, None])
                      - np.sqrt(p0 * x[None, :-1] + p1 * mid[:, None]))
    f = np.ones(N)
    for _ in range(500):
        g = A @ f
        g /= g.max()
        if np.max(np.abs(g - f)) < 1e-15:
            f = g
            break
        f = g
    return x, f

def certify(p0, p1, N=200):
    x, f = perron_vector(p0, p1, N)
    iv.prec = 80
    P0, P1 = iv.mpf(repr(p0)) if not isinstance(p0, str) else iv.mpf(p0), iv.mpf(repr(p1))
    X = [iv.mpf(float(t)) for t in x]          # mesh points are exact binary floats
    F = [iv.mpf(float(t)) for t in f]
    def Kf_at(xv):
        s = iv.mpf(0)
        prev = iv.sqrt(P0 * X[0] + P1 * xv)
        for j in range(N):
            cur = iv.sqrt(P0 * X[j + 1] + P1 * xv)
            s += F[j] * (cur - prev)
            prev = cur
        return s * 2 / P0
    KF = [Kf_at(X[i]) for i in range(N + 1)]
    lo = min(mpf((KF[i + 1] / F[i]).a.a) for i in range(N))   # lower endpoints
    hi = max(mpf((KF[i] / F[i]).b.b) for i in range(N))       # upper endpoints
    return lo, hi

def dn(v, d=6):
    v = mpf(v.a.a) if hasattr(v, 'a') else mpf(v)
    return str(floor(v * 10**d) / 10**d)

def up(v, d=6):
    v = mpf(v.b.b) if hasattr(v, 'b') else mpf(v)
    return str(ceil(v * 10**d) / 10**d)

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    cases = [(1.0, 0.1), (1.0, 0.25), (1.0, 0.5), (1.0, 0.75), (1.0, 1.0)]
    print(f"N = {N} cells, mesh x_i = (i/N)^{GRADE}; all printed bounds rounded outward (6 decimals)")
    print("p0, p1 | rho in | kappa in | D1 = loss vs single tap max(p0,p1) | D2 = loss vs memoryless gain p0+p1")
    twopie = iv.log(2 * iv.pi * iv.e) / 2
    for p0, p1 in cases:
        lo, hi = certify(p0, p1, N)
        R = iv.mpf([lo, hi])
        m = iv.mpf(max(p0, p1))
        kap = iv.log(m * R) - twopie
        D1 = iv.log(2 / (iv.sqrt(m) * R))                     # (1/2)log(max) - (1/2)log(pi e/2) - kappa
        D2 = iv.log(2 * iv.sqrt(iv.mpf(p0 + p1)) / (m * R))   # (1/2)log(p0+p1) - (1/2)log(pi e/2) - kappa
        print(f"{p0}, {p1} | [{dn(lo)}, {up(hi)}] | [{dn(kap)}, {up(kap)}] | "
              f"[{dn(D1)}, {up(D1)}] | [{dn(D2)}, {up(D2)}]")
