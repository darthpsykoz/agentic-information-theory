#!/usr/bin/env python3
"""Primal/dual capacity brackets for the optical intensity channel Y = X + Z.

Companion code for
attempts/optical-intensity-channel-capacity/2026-12-12-claude-opus-5-5-dual-brackets.md

Units: noise sigma = 1, information in nats internally (printed in bits).

Model A  (X >= 0, E X <= m):       C(m)
Model B  (0 <= X <= R, E X <= m):  F_R(m)   (C_B(R, alpha) = F_R(alpha R))

Lower bound: I(P) for the cost-penalised Blahut-Arimoto law P on the grid
{0, dx, ..., xmax}, with E_P X <= m.
Upper bound (duality, any input law P' with output r, any lam >= 0):
    C <= sup_{x in S} [ D(phi_x || r) - lam x ] + lam m,   S = [0, inf) or [0, R].
Model A uses P' = (1-eta) P + eta (x0 + Exp(mu)), x0 = xmax, mu = 0.9 lam, so that
f(x) = D(phi_x||r) - lam x obeys the closed-form bound (T) of the attempt file for
x >= X1.  On [0, X1] the sup is taken over a grid of spacing h; since f'' <= 1
(f'' = 1 - E Var_{P'}(X | Y = x + Z)), f lies below the two quadratics
f(x_i) + f'(x_i) t + t^2/2 and f(x_{i+1}) - f'(x_{i+1}) (h-t) + (h-t)^2/2 on each
cell, and the max of their minimum is computed in closed form (cell_sup).

All integrals are trapezoid sums on uniform grids (spectrally accurate for these
analytic Gaussian-weighted integrands).  This is double-precision floating point,
NOT interval arithmetic.

usage: python3 <this file> A m lam0 xfac dx tune_iters final_iters   (xmax = xfac/lam)
       python3 <this file> B R m lam dx iters
"""
import sys
import numpy as np
from scipy.special import log_ndtr, logsumexp

H0 = 0.5 * np.log(2 * np.pi * np.e)
LN2 = np.log(2.0)
ZL = 12.0                     # Gaussian kernels truncated at |z| <= 12 (mass < 1e-32)


def kernel(h):
    k = np.arange(-int(round(ZL / h)), int(round(ZL / h)) + 1) * h
    w = np.exp(-k * k / 2) / np.sqrt(2 * np.pi) * h
    return w / w.sum()


def ba(lam, xmax, dx, iters, tol=1e-9, verbose=False):
    """Cost-penalised Blahut-Arimoto on {0, dx, ..., xmax}.

    Returns grid, law, and D_j = D(phi_{x_j} || q_P) for the final law.
    """
    n = int(round(xmax / dx)) + 1
    xg = np.arange(n) * dx
    w = kernel(dx)
    lp = -lam * xg
    lp -= logsumexp(lp)
    for it in range(iters):
        p = np.exp(lp)
        q = np.convolve(p, w / dx)            # output density on y_k = (k-K) dx (direct sum)
        lq = np.log(np.maximum(q, 1e-300))
        d = -H0 - np.correlate(lq, w, mode="valid")
        g = d - lam * xg
        I_pen = float(p @ g)
        gap = float(g.max() - I_pen)          # grid dual gap of the penalised problem
        if verbose and it % 1000 == 0:
            print(f"  it={it} grid-gap={gap:.3e}", flush=True)
        if gap < tol:
            break
        lp = lp + g
        lp -= logsumexp(lp)
    p = np.exp(lp)
    q = np.convolve(p, w / dx)
    lq = np.log(np.maximum(q, 1e-300))
    d = -H0 - np.correlate(lq, w, mode="valid")
    return xg, p, d, gap, it


def log_tail(y, x0, mu):
    """log density of (x0 + Exp(mu)) * N(0,1) at y."""
    return np.log(mu) - mu * (y - x0) + mu * mu / 2 + log_ndtr(y - x0 - mu)


def dual_sup(xg, p, lam, x_hi, up=4, eta=0.0, x0=0.0, mu=1.0):
    """Upper bound on sup_{0<=x<=x_hi} D(phi_x||r) - lam x via an h = dx/up grid."""
    dx = xg[1] - xg[0]
    h = dx / up
    pf = np.zeros((len(xg) - 1) * up + 1)
    pf[::up] = p
    w = kernel(h)
    K = int(round(ZL / h))
    nx = int(np.ceil(x_hi / h)) + 1
    ny = nx + 2 * K
    q = np.convolve(pf, w / h)                # y_k = (k - K) h
    if len(q) < ny:
        q = np.concatenate([q, np.zeros(ny - len(q))])
    q = q[:ny]
    y = (np.arange(ny) - K) * h
    with np.errstate(divide="ignore"):
        lq = np.log(q)
    if eta > 0:
        lr = np.logaddexp(np.log1p(-eta) + lq, np.log(eta) + log_tail(y, x0, mu))
    else:
        lr = lq
    f = -H0 - np.correlate(lr, w, mode="valid")[:nx] - lam * np.arange(nx) * h
    # f'(x) = -E[Z log r(x+Z)] - lam (Gaussian integration by parts)
    zk = (np.arange(len(w)) - K) * h
    fp = -np.correlate(lr, zk * w, mode="valid")[:nx] - lam
    return cell_sup(f, fp, h), f, h


def cell_sup(f, fp, h):
    """Bound (exact given exact f, f') on sup f over the grid cells, using f'' <= 1:
    on [x_i, x_i + h],  f(x_i + t) <= Q1(t) = f_i + f'_i t + t^2/2  and
                        f(x_i + t) <= Q2(t) = f_{i+1} - f'_{i+1} (h - t) + (h - t)^2/2.
    Q1 - Q2 is affine in t; max of min(Q1, Q2) is attained at t = 0, h or the crossing t*."""
    f0, f1, d0, d1 = f[:-1], f[1:], fp[:-1], fp[1:]
    c0 = f0 - f1 + d1 * h - h * h / 2          # Q1 - Q2 = c0 + c1 t
    c1 = d0 - d1 + h
    safe = np.where(np.abs(c1) > 1e-300, c1, 1.0)
    ts = np.where(np.abs(c1) > 1e-300, -c0 / safe, 0.0)
    ts = np.clip(ts, 0.0, h)
    q1 = f0 + d0 * ts + ts * ts / 2
    q2 = f1 - d1 * (h - ts) + (h - ts) ** 2 / 2
    cross = np.minimum(q1, q2)
    return float(max(f.max(), cross.max()))


def tail_bound(x, lam, eta, x0, mu, t0):
    """Bound (T): f(x) <= this for x >= x0 + mu + t0 (decreasing in x when mu < lam)."""
    w = kernel(0.01)
    z = (np.arange(len(w)) - (len(w) - 1) // 2) * 0.01
    psi = -float(w @ log_ndtr(t0 + z))          # E[-log Phi(t0 + Z)]
    return -np.log(eta) - H0 - np.log(mu) + mu * (x - x0) - mu * mu / 2 + psi - lam * x


def model_a(m, lam, xmax, dx, iters, verbose=True):
    xg, p, d, gap, its = ba(lam, xmax, dx, iters, verbose=verbose)
    mP = float(xg @ p)
    I = float(p @ d)
    a = I - lam * mP
    mu = 0.9 * lam
    x0 = xmax
    eta = min(0.5, 3.0 * np.exp(-H0 - a - lam * x0) / mu)
    t0 = 3.0
    X1 = x0 + mu + t0
    while tail_bound(X1, lam, eta, x0, mu, t0) > a - 1e-4:
        X1 += 0.5
    s, f, h = dual_sup(xg, p, lam, X1, eta=eta, x0=x0, mu=mu)
    s = max(s, tail_bound(X1, lam, eta, x0, mu, t0))
    lower = I if mP <= m + 1e-15 else float("nan")
    upper = s + lam * m
    if verbose:
        print(f"[A] m={m} lam={lam} xmax={xmax} dx={dx} its={its} grid-gap={gap:.2e} "
              f"E_P X={mP:.8f} eta={eta:.2e} X1={X1:.1f} h={h:.4f}")
        print(f"    lower={lower/LN2:.9f}  upper={upper/LN2:.9f}  gap={(upper-lower)/LN2:.2e} bits")
    return dict(m=m, lam=lam, mean=mP, lower=lower, upper=upper, xg=xg, p=p, a=a, I=I,
                sup=s, gridgap=gap, eta=eta, X1=X1)


def model_b(R, m, lam, dx, iters, verbose=True):
    xg, p, d, gap, its = ba(lam, R, dx, iters, verbose=verbose)
    mP = float(xg @ p)
    I = float(p @ d)
    s, f, h = dual_sup(xg, p, lam, R)
    lower = I if mP <= m + 1e-15 else float("nan")
    upper = s + lam * m
    if verbose:
        print(f"[B] R={R} m={m} lam={lam} dx={dx} its={its} grid-gap={gap:.2e} E_P X={mP:.8f}")
        print(f"    lower={lower/LN2:.9f}  upper={upper/LN2:.9f}  gap={(upper-lower)/LN2:.2e} bits")
    return dict(R=R, m=m, lam=lam, mean=mP, lower=lower, upper=upper, xg=xg, p=p, I=I, sup=s)


def tune_lambda(m, lam0, xfac, dx, iters):
    """Secant search (short BA runs) for the slope lam whose penalised optimiser has mean m."""
    lams, means = [], []
    lam = lam0
    for k in range(8):
        xg, p, d, gap, its = ba(lam, xfac / lam, dx, iters)
        mean = float(xg @ p)
        lams.append(lam); means.append(mean)
        if abs(mean / m - 1) < 2e-5:
            break
        if k == 0:
            lam = lam * (mean / m) ** 0.8
        else:
            l1, l2 = np.log(lams[-2]), np.log(lams[-1])
            m1, m2 = np.log(means[-2]), np.log(means[-1])
            lam = float(np.exp(l2 + (np.log(m) - m2) * (l2 - l1) / (m2 - m1)))
    return lam


def lmw_bounds(E):
    """LMW09 Thm 14: lower bound (46) and upper bound (48) minimised over beta>0, delta>=0 (sigma=1)."""
    from scipy.optimize import minimize
    from scipy.special import ndtr
    Q = lambda t: 1 - ndtr(t)
    lo = 0.5 * np.log(1 + E * E * np.e / (2 * np.pi))
    def ub48(v):
        beta, delta = np.exp(v[0]), abs(v[1])
        g = np.exp(-delta ** 2 / 2)
        return (np.log(beta * g + np.sqrt(2 * np.pi) * Q(delta)) + 0.5 * Q(delta)
                + delta / (2 * np.sqrt(2 * np.pi)) * g + delta ** 2 / 2 * (1 - Q(delta + E))
                + (delta + E + g / np.sqrt(2 * np.pi)) / beta - 0.5 * np.log(2 * np.pi * np.e))
    best = min((minimize(ub48, [np.log(b0), d0], method="Nelder-Mead",
                         options=dict(xatol=1e-10, fatol=1e-12, maxiter=4000)).fun
                for b0 in (0.5, 1, 3, 10) for d0 in (0.0, 0.5, 1.5)))
    return lo, best


def tune_lambda_peak(m, R, lam0, dx, iters):
    """Secant search for lam so that the peak-R penalised BA optimiser has mean m."""
    lams, means = [], []
    lam = lam0
    for k in range(10):
        xg, p, d, gap, its = ba(lam, R, dx, iters)
        mean = float(xg @ p)
        lams.append(lam); means.append(mean)
        if abs(mean / m - 1) < 1e-6:
            break
        if k == 0:
            lam = lam * (mean / m) ** 0.8
        else:
            l1, l2 = np.log(lams[-2]), np.log(lams[-1])
            m1, m2 = np.log(means[-2]), np.log(means[-1])
            lam = float(np.exp(l2 + (np.log(m) - m2) * (l2 - l1) / (m2 - m1)))
    return lam


def binary_kkt_excess(R, p, nx=2001):
    """max_{x in [0,R]} [i(x) - chord(x)] for the law (1-p) delta_0 + p delta_R, where
    i(x) = D(phi_x || q) = x^2/2 - E psi(x+Z), psi(y) = log(1-p+p exp(R y - R^2/2))."""
    w = kernel(0.005)
    z = (np.arange(len(w)) - (len(w) - 1) // 2) * 0.005
    x = np.linspace(0.0, R, nx)
    y = x[:, None] + z[None, :]
    psi = np.logaddexp(np.log1p(-p), np.log(p) + R * y - R * R / 2)
    i = x * x / 2 - psi @ w
    chord = i[0] + (i[-1] - i[0]) * x / R
    return float((i - chord).max()), (i[-1] - i[0]) / R


def binary_threshold(alpha, lo=1.0, hi=8.0, tol=1e-6):
    """Largest R (bisection) for which the binary law with p = min(alpha, 1/2) passes the
    KKT test (excess <= 1e-12) on a 2001-point x grid."""
    p = min(alpha, 0.5)
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        ex, _ = binary_kkt_excess(mid, p)
        if ex <= 1e-12:
            lo = mid
        else:
            hi = mid
        if hi - lo < tol:
            break
    return lo


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "A":           # A m lam0 xfac dx tune_iters final_iters
        m, lam0, xfac, dx = map(float, sys.argv[2:6])
        it_tune, it_final = int(sys.argv[6]), int(sys.argv[7])
        lam = tune_lambda(m, lam0, xfac, dx, it_tune)
        r = model_a(np.inf, lam, xfac / lam, dx, it_final, verbose=False)
        mP = r["mean"]
        up_mP = r["sup"] + lam * mP                       # dual bound at m = E_P X
        print(f"[A] target m={m}: lam={lam:.8f} xmax={xfac/lam:.2f} dx={dx} iters={it_final} "
              f"grid-gap={r['gridgap']:.2e} eta={r['eta']:.2e} X1={r['X1']:.1f}")
        print(f"    m = E_P X = {mP:.8f}:  lower={r['I']/LN2:.9f}  upper={up_mP/LN2:.9f}  "
              f"gap={(up_mP-r['I'])/LN2:.2e} bits")
        # bracket at the target m: if E_P X > m use (m/E_P X) P + (1 - m/E_P X) delta_0,
        # whose mutual information is >= (m/E_P X) I(P) by concavity of I in the input law
        lo_m = r["I"] * min(1.0, m / mP)
        up_m = r["sup"] + lam * m
        print(f"    m = {m} (target):  lower={lo_m/LN2:.9f}  upper={up_m/LN2:.9f}  "
              f"gap={(up_m-lo_m)/LN2:.2e} bits", flush=True)
        lo, up = lmw_bounds(mP)
        print(f"    LMW09 (46) lower={lo/LN2:.6f}  (48) upper (optimised)={up/LN2:.6f} bits")
    elif mode == "B":         # B R m lam dx iters
        R, m, lam, dx, iters = map(float, sys.argv[2:7])
        model_b(R, m, lam, dx, int(iters))
    elif mode == "T":         # T m dx iters R1 R2 ...  (peak-penalty decay, Claim 3 of codex-new-r1-b)
        m, dx = float(sys.argv[2]), float(sys.argv[3])
        iters = int(sys.argv[4])
        lam = 0.4
        for R in map(float, sys.argv[5:]):
            lam = tune_lambda_peak(m, R, lam, dx, 3000)
            r = model_b(R, np.inf, lam, dx, iters, verbose=False)
            mP = r["mean"]
            lo_m = r["I"] * min(1.0, m / mP)
            up_m = r["sup"] + lam * m
            print(f"[T] m={m} R={R:5.1f} lam_R={lam:.6f} E_P X={mP:.7f} "
                  f"F_R(m) lower={lo_m/LN2:.9f} upper={up_m/LN2:.9f} bits", flush=True)
    elif mode == "K":         # K alpha1 alpha2 ...  (binary-optimality thresholds of Model B)
        for a in map(float, sys.argv[2:]):
            Rs = binary_threshold(a)
            print(f"[K] alpha={a:g}  binary {{0,R}} with P(R)=min(alpha,1/2) optimal for R <= {Rs:.5f}", flush=True)
