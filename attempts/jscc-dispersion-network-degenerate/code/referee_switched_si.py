#!/usr/bin/env python3
"""Referee check for attempts/jscc-dispersion-network-degenerate/2026-12-12-codex-new-r1-a.md.

Independent recomputation (natural logs) of
  * the source split  V = A + B  (A = Var m(S), B = E Var(J|S), J = -log P(S|T))
    for S = T xor N, T ~ Bern(q), N ~ Bern(1/4), q in {1/2, 1/4};
  * the 8-input / 4-output channel of the attempt (cyclic shifts of (1/2,1/2,0,0)
    and (a,c,c,c), c=(1-a)/3, H(a,c,c,c) = log 2): capacity by Blahut-Arimoto,
    V_- = 0, V_+ = a(1-a) log^2(a/c);
  * F(r) = E min_{v in {V-,V+}} Phi_{v + rho B}(r + Z),  Z ~ N(0, rho A),
    its eps-quantiles, and the two "naive" substitutions
      KV-substitution  (A -> 0, B -> V): F_KV(r) = min_v Phi_{v+rho V}(r)
      YH-substitution  (A -> V, B -> 0): F_YH(r) = E min_v Phi_v(r + Z'), Z' ~ N(0, rho V);
  * an exact finite-n check: e_n(k) = sum_s P(s) min_{type in {fam1, fam2}}
    Pr[i_type(x;Y^n) - j(s;T^k) <= 0 | s]  (the information-spectrum quantity L(0)
    restricted to the two endpoint types), compared with F((kH - nC)/sqrt n).

Usage:  python3 referee_switched_si.py
"""
import numpy as np
from scipy import integrate, optimize, stats

LN2, LN3 = np.log(2.0), np.log(3.0)


def source_split(q, nu=0.25):
    """Return H, Vtot, A, B, P(S=1), beta0=P(N=1|S=0), beta1=P(N=1|S=1)."""
    pS1 = q * (1 - nu) + (1 - q) * nu
    beta1 = (1 - q) * nu / pS1          # S=1, N=1  <=> T=0
    beta0 = q * nu / (1 - pS1)          # S=0, N=1  <=> T=1
    j0, j1 = -np.log(1 - nu), -np.log(nu)  # J value for N=0 / N=1
    H = (1 - nu) * j0 + nu * j1
    Vtot = (1 - nu) * j0**2 + nu * j1**2 - H**2
    m = {0: (1 - beta0) * j0 + beta0 * j1, 1: (1 - beta1) * j0 + beta1 * j1}
    b = {0: beta0 * (1 - beta0) * (j1 - j0)**2, 1: beta1 * (1 - beta1) * (j1 - j0)**2}
    Em = (1 - pS1) * m[0] + pS1 * m[1]
    A = (1 - pS1) * m[0]**2 + pS1 * m[1]**2 - Em**2
    B = (1 - pS1) * b[0] + pS1 * b[1]
    assert abs(Em - H) < 1e-12 and abs(A + B - Vtot) < 1e-12
    return dict(H=H, V=Vtot, A=A, B=B, pS1=pS1, beta0=beta0, beta1=beta1)


def channel():
    ent = lambda a: -(a * np.log(a) + (1 - a) * np.log((1 - a) / 3))
    a = optimize.brentq(lambda a: ent(a) - LN2, 0.2500001, 0.999999)
    c = (1 - a) / 3
    rows = []
    for s in range(4):
        rows.append(np.roll([0.5, 0.5, 0, 0], s))
    for s in range(4):
        rows.append(np.roll([a, c, c, c], s))
    W = np.array(rows, float)
    # Blahut-Arimoto
    p = np.ones(8) / 8
    for _ in range(5000):
        qy = p @ W
        D = np.array([W[x, W[x] > 0] @ np.log(W[x, W[x] > 0] / qy[W[x] > 0]) for x in range(8)])
        p = p * np.exp(D); p /= p.sum()
    qy = p @ W
    D = np.array([W[x, W[x] > 0] @ np.log(W[x, W[x] > 0] / qy[W[x] > 0]) for x in range(8)])
    C = p @ D
    # conditional variances against uniform output (unique cap-achieving output)
    vrow = []
    for x in range(8):
        sup = W[x] > 0
        l = np.log(W[x, sup] / 0.25)
        vrow.append(W[x, sup] @ l**2 - (W[x, sup] @ l)**2)
    return dict(a=a, c=c, W=W, C=C, Dmax=D.max(), vrow=np.array(vrow))


def Phi_d(u, d):
    if d <= 0:
        return (np.asarray(u) >= 0).astype(float)
    return stats.norm.cdf(u / np.sqrt(d))


def F_switch(r, rho, A, B, vm, vp):
    g = lambda z: min(Phi_d(r + z, vm + rho * B), Phi_d(r + z, vp + rho * B))
    if A <= 0:
        return g(0.0)
    s = np.sqrt(rho * A)
    f = lambda z: g(z) * stats.norm.pdf(z / s) / s
    # integrate over |z| <= 14 s, splitting at the switching point z = -r
    lo, hi = -14 * s, 14 * s
    pts = [lo] + ([-r] if lo < -r < hi else []) + [hi]
    v1 = sum(integrate.quad(f, pts[i], pts[i + 1], limit=400, epsabs=1e-14, epsrel=1e-12)[0]
             for i in range(len(pts) - 1))
    v2 = 0.0
    return v1 + v2


def quantile(Ffun, eps):
    return optimize.brentq(lambda r: Ffun(r) - eps, -10, 10, xtol=1e-12)


def finite_n_error(n, k, src, ch):
    """Exact e_n(k) restricted to fam-1 type and uniform fam-2 type (n % 4 == 0), threshold 0."""
    a, c = ch["a"], ch["c"]
    # fam-1: i = n log 2 deterministic.  fam-2: i = n log(4c) + K log(a/c), K ~ Bin(n,a)
    Kpmf = stats.binom.pmf(np.arange(n + 1), n, a)
    iv2 = n * np.log(4 * c) + np.arange(n + 1) * np.log(a / c)
    order = np.argsort(iv2)
    iv2s, Kcdf = iv2[order], np.cumsum(Kpmf[order])
    # j = k log(4/3) + M log 3, M = Bin(k-w, beta0) + Bin(w, beta1)
    pw = stats.binom.pmf(np.arange(k + 1), k, src["pS1"])
    ws = np.nonzero(pw > 1e-16)[0]
    tot = 0.0
    Mgrid = np.arange(k + 1)
    jv = k * np.log(4 / 3) + Mgrid * LN3
    for w in ws:
        p0 = stats.binom.pmf(np.arange(k - w + 1), k - w, src["beta0"])
        p1 = stats.binom.pmf(np.arange(w + 1), w, src["beta1"])
        Mp = np.convolve(p0, p1)
        # fam-1: Pr[n log2 - j <= 0] = Pr[j >= n log 2]
        e1 = Mp[jv >= n * LN2 - 1e-12].sum()
        # fam-2: Pr[i2 <= j] = sum_M P(M) Pr[i2 <= j(M)]
        idx = np.searchsorted(iv2s, jv + 1e-12, side="right")
        cdf_at = np.where(idx > 0, Kcdf[np.maximum(idx - 1, 0)], 0.0)
        e2 = Mp @ cdf_at
        tot += pw[w] * min(e1, e2)
    return tot


def main():
    ch = channel()
    print("channel: a=%.10f c=%.10f  C(BA)=%.12f  log2=%.12f  max_x D(W_x||q*)=%.12f"
          % (ch["a"], ch["c"], ch["C"], LN2, ch["Dmax"]))
    print("row variances vs uniform output:", np.round(ch["vrow"], 10))
    vm, vp = ch["vrow"].min(), ch["vrow"].max()
    C = LN2
    for q in (0.5, 0.25):
        src = source_split(q)
        rho = C / src["H"]
        print("\nq=%.2f: H=%.10f V=%.10f A=%.10f B=%.10f P(S=1)=%.4f beta0=%.4f beta1=%.4f rho=%.6f"
              % (q, src["H"], src["V"], src["A"], src["B"], src["pS1"], src["beta0"], src["beta1"], rho))
        F = lambda r: F_switch(r, rho, src["A"], src["B"], vm, vp)
        FKV = lambda r: F_switch(r, rho, 0.0, src["V"], vm, vp)
        FYH = lambda r: F_switch(r, rho, src["V"], 0.0, vm, vp)
        print("  eps    r*_true     r*_KVsub    r*_YHsub   (theta = r*/H; k* = rho n + theta sqrt n)")
        for eps in (0.001, 0.01, 0.1, 0.3, 0.5, 0.7, 0.9):
            print("  %.3f  %+.8f  %+.8f  %+.8f" % (eps, quantile(F, eps), quantile(FKV, eps), quantile(FYH, eps)))
        src["F"], src["FKV"], src["FYH"] = F, FKV, FYH
        src["rho"] = rho
    # finite-n check for q = 1/4 (A > 0)
    print("\nfinite-n exact check (two endpoint types, threshold 0), q=1/4:")
    src = source_split(0.25); rho = C / src["H"]
    F = lambda r: F_switch(r, rho, src["A"], src["B"], vm, vp)
    FKV = lambda r: F_switch(r, rho, 0.0, src["V"], vm, vp)
    FYH = lambda r: F_switch(r, rho, src["V"], 0.0, vm, vp)
    print("    n     k      r_n       e_n(k)     F(r_n)    F_KV(r_n)  F_YH(r_n)")
    for n in (400, 1600, 6400):
        for rtarget in (-0.15, 0.0, 0.15):
            k = int(round((n * C + rtarget * np.sqrt(n)) / src["H"]))
            r = (k * src["H"] - n * C) / np.sqrt(n)
            e = finite_n_error(n, k, src, ch)
            print("  %5d %6d  %+.5f  %.6f  %.6f  %.6f  %.6f" % (n, k, r, e, F(r), FKV(r), FYH(r)))


if __name__ == "__main__":
    main()
