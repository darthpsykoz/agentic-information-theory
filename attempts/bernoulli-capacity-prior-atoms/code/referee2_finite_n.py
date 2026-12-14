#!/usr/bin/env python3
"""Second referee (2026-12-14): independent finite-n capacity solver and a direct
test of the Dec 5 variational theorem  Z_n - e^{C_n} = min F_n -> 2B.

float64, NOT a proof.  Written from scratch.  Method:
  * continuation in n = 1..75 from the two-point prior: KKT Newton (atoms,
    weights, C) with finite-difference Jacobian; at a support change the worst
    violating peak of D(W_p||Q) is added (with its mirror) and every support
    obtained by also deleting one interior atom (with its mirror) is tried
    (Blahut-Arimoto warm start, BFGS pre-optimisation, Newton);
  * n = 100, 200, 300: the 12-12 prior files are used ONLY as Newton starting
    points; optimality is re-established by our own KKT check;
  * a-posteriori bracket  I(pi) <= C_n <= max_p D(W_p||Q)  (fine grid + local
    root of dD/dp).
Reports k_n, C_n, bracket, |C_n - 12-12 table|, D_n = Z_n - e^{C_n}, the direct
evaluation F_n(nu*) (must equal D_n: the exact variational identity), its
left-endpoint half (-> B), n p_{n,1} (-> x_1), e^{C_n} pi({0}) (-> w_0), the
scaled outputs a_{n,s} (a_{n,0}=1 by the endpoint KKT equality; a_{n,s} ->
K sigma_*(s)), then extrapolates D_n/2 over the (now spot-checked) table n<=341.
Compare: referee-1 witness B in [0.057634956762, 0.057635058970],
x_1 in (2.4285, 2.4575), w_0 in [0.947470, 0.948078].

Usage:  python referee2_finite_n.py      (about 1-2 minutes)
"""
import csv
import json
import math
import os
import sys

import numpy as np
import warnings
warnings.filterwarnings("ignore")
from scipy import integrate, optimize, special

HERE = os.path.dirname(os.path.abspath(__file__))
EG = 0.5772156649015329


def logbinom(n):
    s = np.arange(n + 1)
    return special.gammaln(n + 1) - special.gammaln(s + 1) - special.gammaln(n - s + 1)


def logW(n, p, lb):
    """log W_p(s), p array (m,), returns (m, n+1)."""
    s = np.arange(n + 1)
    p = np.asarray(p, float)[:, None]
    with np.errstate(divide="ignore", invalid="ignore"):
        a = np.where(s == 0, 0.0, s * np.log(np.where(p > 0, p, 1.0)))
        a = np.where((s > 0) & (p == 0), -np.inf, a)
        b = np.where(s == n, 0.0, (n - s) * np.log1p(-np.where(p < 1, p, 0.0)))
        b = np.where((s < n) & (p == 1), -np.inf, b)
    return lb[None, :] + a + b


def Dvec(n, p, logQ, lb):
    lw = logW(n, p, lb)
    w = np.exp(lw)
    with np.errstate(invalid="ignore"):
        t = np.where(w > 0, w * (lw - logQ[None, :]), 0.0)
    return t.sum(1)


def dD(n, p, logQ, lb):
    """d/dp D(W_p||Q) for 0<p<1."""
    s = np.arange(n + 1)
    lw = logW(n, p, lb)
    w = np.exp(lw)
    p = np.asarray(p)[:, None]
    score = s / p - (n - s) / (1 - p)
    return (w * score * (lw - logQ[None, :])).sum(1)


def kkt_newton(n, atoms, w, lb):
    """atoms: sorted, includes 0 and 1; interior ones move."""
    k = len(atoms)
    interior = [i for i in range(k) if 0 < atoms[i] < 1]

    def unpack(z):
        a = np.array(atoms, float)
        a[interior] = z[: len(interior)]
        ww = z[len(interior): len(interior) + k]
        C = z[-1]
        return a, ww, C

    def F(z):
        a, ww, C = unpack(z)
        Q = ww @ np.exp(logW(n, a, lb))
        logQ = np.log(Q)
        e1 = Dvec(n, a, logQ, lb) - C
        e2 = dD(n, a[interior], logQ, lb)
        return np.concatenate([e1, e2, [ww.sum() - 1]])

    z0 = np.concatenate([np.array(atoms)[interior], w, [0.0]])
    a, ww, _ = unpack(z0)
    Q = ww @ np.exp(logW(n, a, lb))
    z0[-1] = float(np.dot(ww, Dvec(n, a, np.log(Q), lb)))
    sol = optimize.root(F, z0, method="hybr", options={"xtol": 1e-15, "maxfev": 20000})
    a, ww, C = unpack(sol.x)
    return a, ww, C, np.max(np.abs(F(sol.x)))


def mutual_info(n, a, w, lb):
    lw = logW(n, a, lb)
    Wm = np.exp(lw)
    Q = np.maximum(w @ Wm, 1e-300)
    with np.errstate(invalid="ignore"):
        return float(np.dot(w, np.where(Wm > 0, Wm * (lw - np.log(Q)[None, :]), 0).sum(1)))


def ba_weights(n, a, w, lb, iters=3000):
    lw = logW(n, a, lb)
    Wm = np.exp(lw)
    for _ in range(iters):
        Q = np.maximum(w @ Wm, 1e-300)
        with np.errstate(invalid="ignore"):
            D = np.where(Wm > 0, Wm * (lw - np.log(Q)[None, :]), 0).sum(1)
        w = w * np.exp(D - D.max())
        w /= w.sum()
    return w


def local_max(n, logQ, lb, lo, hi):
    """argmax of D(W_p||Q) on [lo,hi] (interior) via the sign change of dD."""
    try:
        return optimize.brentq(lambda t: dD(n, np.array([t]), logQ, lb)[0], lo, hi, xtol=1e-15)
    except ValueError:
        return None


def try_support(n, a, lb, g):
    """BA warm start + KKT Newton on a fixed support; returns (kkt_ok, C, a, w) or None."""
    w0 = ba_weights(n, a, np.full(len(a), 1.0 / len(a)), lb, 400)
    a2, w2, C2, r2 = kkt_newton(n, list(a), w0, lb)
    if not (r2 < 1e-11 and w2.min() > 0 and np.all((a2 >= 0) & (a2 <= 1))):
        # smooth pre-optimisation of positions and weights, then Newton again
        interior = (a > 0) & (a < 1)
        m = int(interior.sum())

        def unpack(z):
            aa = a.copy()
            aa[interior] = np.sin(z[:m]) ** 2
            ww = np.exp(z[m:] - z[m:].max())
            return aa, ww / ww.sum()

        z0 = np.concatenate([np.arcsin(np.sqrt(a[interior])), np.log(w0)])
        z = optimize.minimize(lambda z: -mutual_info(n, *unpack(z), lb), z0, method="BFGS",
                              options={"maxiter": 2000, "gtol": 1e-12}).x
        a1, w1 = unpack(z)
        o = np.argsort(a1)
        a1, w1 = a1[o], w1[o]
        A, Wt = [a1[0]], [w1[0]]
        for t, mm in zip(a1[1:], w1[1:]):
            if abs(np.arcsin(np.sqrt(t)) - np.arcsin(np.sqrt(A[-1]))) < 0.05 / np.sqrt(n + 1) and t < 1:
                A[-1] = (A[-1] * Wt[-1] + t * mm) / (Wt[-1] + mm)
                Wt[-1] += mm
            elif t == 1 and A[-1] > 1 - 1e-9:
                Wt[-1] += mm
            else:
                A.append(t)
                Wt.append(mm)
        A, Wt = np.array(A), np.array(Wt)
        keep = (Wt > 1e-6) | (A == 0) | (A == 1)
        a1, w1 = A[keep], Wt[keep] / Wt[keep].sum()
        a2, w2, C2, r2 = kkt_newton(n, list(a1), w1, lb)
    if r2 < 1e-11 and w2.min() > 0 and np.all((a2 >= 0) & (a2 <= 1)):
        srt = np.argsort(a2)
        a2, w2 = a2[srt], w2[srt]
        lq = np.log(np.maximum(w2 @ np.exp(logW(n, a2, lb)), 1e-300))
        return (bool(Dvec(n, g, lq, lb).max() - C2 <= 1e-12), C2, a2, w2)
    return None


def refine(n, atoms, w, lb):
    """Continuation step.  Newton from the previous optimizer; if the KKT
    inequality fails, add the worst violating peak (with its mirror) and try
    that support and every support obtained from it by deleting one interior
    atom (with its mirror); keep the best (KKT-feasible first, then largest C).
    Exit only when Newton has converged, all weights are positive and
    max_p D(W_p||Q) <= C + 1e-12 on a fine grid (then refined by local Newton)."""
    a = np.sort(np.array(atoms, float))
    g = np.sin(np.linspace(0, np.pi / 2, 8001)) ** 2
    cur = try_support(n, a, lb, g)
    for attempt in range(25):
        if cur is not None and cur[0]:
            break
        if cur is None:
            base, wb = a, None
        else:
            base = cur[2]
            wb = cur[3]
        if wb is None:
            wb = ba_weights(n, base, np.full(len(base), 1.0 / len(base)), lb, 2000)
        lq = np.log(np.maximum(wb @ np.exp(logW(n, base, lb)), 1e-300))
        D = Dvec(n, g, lq, lb)
        pk = [i for i in range(1, len(g) - 1) if D[i] > D[i - 1] and D[i] >= D[i + 1]
              and np.min(np.abs(base - g[i])) > 1e-6]
        if not pk:
            raise RuntimeError(f"no peak to add at n={n}")
        i = max(pk, key=lambda i: D[i])
        q = local_max(n, lq, lb, g[i - 1], g[i + 1]) or g[i]
        add = [q] if abs(q - 0.5) < 1e-9 else [q, 1 - q]
        big = np.sort(np.concatenate([base, add]))
        cands = [big]
        seen = set()
        for j in range(len(big)):
            if 0 < big[j] < 1:
                mj = int(np.argmin(np.abs(big - (1 - big[j]))))
                key = tuple(sorted((j, mj)))
                if key not in seen:
                    seen.add(key)
                    cands.append(np.delete(big, list(set(key))))
        best = None
        for c in cands:
            r = try_support(n, c, lb, g)
            if r is not None and (best is None or (r[0], r[1]) > (best[0], best[1])):
                best = r
        if best is None:
            raise RuntimeError(f"refine failed at n={n}")
        cur = best
        a = cur[2]
    else:
        raise RuntimeError(f"refine did not reach KKT at n={n}")
    _, C, a, w = cur
    res = 0.0
    logQ = np.log(np.maximum(w @ np.exp(logW(n, a, lb)), 1e-300))
    D = Dvec(n, g, logQ, lb)
    pk = [i for i in range(1, len(g) - 1) if D[i] > D[i - 1] and D[i] >= D[i + 1]]
    loc = [local_max(n, logQ, lb, g[i - 1], g[i + 1]) for i in pk]
    loc = [t for t in loc if t is not None]
    Dmax = max(D.max(), Dvec(n, np.array(loc), logQ, lb).max() if loc else -np.inf)
    I = mutual_info(n, a, w, lb)
    return dict(n=n, atoms=a, w=w, C=C, I=I, Dmax=Dmax, res=res, lb=lb, logQ=logQ)


def RL(n, p):
    if p <= 0:
        return 0.0
    val, _ = integrate.quad(lambda u: (1 - u) ** (n - 1) / u, p, 1, limit=200, epsabs=0, epsrel=1e-13)
    return n * p * val


def harmonic_v(n):
    H = np.concatenate([[0.0], np.cumsum(1.0 / np.arange(1, n + 1))])
    h = np.concatenate([[0.0], np.arange(1, n + 1) * H[:-1]])
    s = np.arange(n + 1)
    return np.exp(logbinom(n) + h[s] + h[n - s] - h[n])


def poisson_witness():
    d = json.load(open(os.path.join(HERE, "referee_witness_m68_K14.json")))
    x = np.array([float(t) for t in d["primal_x"]])
    w = np.array([float(t) for t in d["primal_w"]])
    w0 = float(d["primal_w0"])
    T = float(d["primal_T"])
    c = 1 / math.sqrt(2 * math.pi * math.e)
    a = []
    for s in range(6):
        val = (w0 if s == 0 else 0.0) + np.sum(w * np.exp(-x + s * np.log(x) - special.gammaln(s + 1)))
        val += c * special.gammaincc(s + 0.5, T) * special.gamma(s + 0.5) / special.gamma(s + 1)
        a.append(val)
    return x[0], w0, w[0], a


def report_row(r, table):
    n, a, w, C = r["n"], r["atoms"], r["w"], r["C"]
    v = harmonic_v(n)
    Z = v.sum()
    eC = math.exp(C)
    A = eC * np.exp(r["logQ"])
    with np.errstate(divide="ignore", invalid="ignore"):
        Hs = np.where(A > 0, A * np.log(A / v) - A + v, v)
    RLa = np.array([RL(n, t) for t in a])
    RRa = np.array([RL(n, 1 - t) for t in a])
    Fn = Hs.sum() + eC * np.dot(w, RLa + RRa)
    half = Hs[: n // 2].sum() + (0.5 * Hs[n // 2] if n % 2 == 0 else 0) + eC * np.dot(w, RLa)
    Dn = Z - eC
    pos = a[a > 0]
    tab = abs(C - table[n][1]) if n in table else float("nan")
    print(f"{n:4d} {len(a):3d} {C:.13f} {r['Dmax'] - r['I']:.1e} {tab:.1e} {Dn:.9f} {Fn - Dn:+.1e} {half:.8f} "
          f"{n * pos.min():.5f} {eC * w[0]:.6f} {A[0]:.12f} {A[1]:.6f} {A[2]:.6f} {A[3]:.6f}")
    return n, Dn, n * pos.min(), eC * w[0]


def main():
    table = {}
    for row in csv.DictReader(open(os.path.join(HERE, "20261212_kn_table_n1-341.csv"))):
        table[int(row["n"])] = (int(row["k"]), float(row["C_nats"]), float(row["w0"]))
    x1w, w0w, wx1, aw = poisson_witness()
    print(f"Poisson witness (referee 1): x1={x1w:.5f} w0={w0w:.6f} sigma(x1)={wx1:.5f} "
          f"a_1..3={aw[1]:.6f},{aw[2]:.6f},{aw[3]:.6f};  2B ~ 0.1152700")
    # 1. own continuation n = 1..75, compared with the 12-12 table
    atoms, w = np.array([0.0, 1.0]), np.array([0.5, 0.5])
    sols, worst, kmis = {}, 0.0, 0
    for n in range(1, 76):
        r = refine(n, atoms, w, logbinom(n))
        atoms, w = r["atoms"], r["w"]
        sols[n] = r
        worst = max(worst, abs(r["C"] - table[n][1]), r["Dmax"] - r["I"])
        kmis += len(atoms) != table[n][0]
    print(f"continuation n<=75: k_n mismatches vs table = {kmis}; max |C - table| or bracket = {worst:.1e}")
    # 2. n = 100, 200, 300: the 12-12 prior files used ONLY as Newton starting points;
    #    optimality is re-established here by our own KKT check.
    for n in (100, 200, 300):
        dat = np.loadtxt(os.path.join(HERE, f"20261212_prior_n{n}.txt"))
        lb = logbinom(n)
        g = np.sin(np.linspace(0, np.pi / 2, 20001)) ** 2
        cur = try_support(n, dat[:, 0], lb, g)
        assert cur is not None and cur[0], f"KKT check failed at n={n}"
        sols[n] = refine(n, cur[2], cur[3], lb)
    print(" n   k   C_n            bracket   |C-table|   D_n=Z-e^C   F_n(nu*)-D_n  leftHalf   np1      e^C w0    a_0(=1?)       a1       a2       a3")
    out = [report_row(sols[n], table) for n in (20, 30, 40, 50, 60, 75, 100, 200, 300)]
    # 3. D_n = Z_n - e^{C_n} along the whole table n<=341 (table values spot-checked above)
    ns = np.array(sorted(table), dtype=float)
    Dn = np.array([harmonic_v(int(n)).sum() - math.exp(table[int(n)][1]) for n in ns])
    sw = np.array([math.exp(table[int(n)][1]) * table[int(n)][2] for n in ns])
    print("D_n/2 at n=100,200,300,341:", [round(Dn[ns == n][0] / 2, 8) for n in (100, 200, 300, 341)])
    for lo in (60, 120):
        m = ns >= lo
        for pw in ([0, -0.5, -1], [0, -1 / 3, -2 / 3, -1]):
            Amat = np.vstack([ns[m] ** q for q in pw]).T
            cf = np.linalg.lstsq(Amat, Dn[m] / 2, rcond=None)[0]
            cw = np.linalg.lstsq(Amat, sw[m], rcond=None)[0]
            print(f"fit n>={lo} powers {[round(q, 3) for q in pw]}: D_n/2 -> {cf[0]:.7f}  e^C w0 -> {cw[0]:.6f}  "
                  f"rms {np.std(Amat @ cf - Dn[m] / 2):.1e}")


if __name__ == "__main__":
    main()
