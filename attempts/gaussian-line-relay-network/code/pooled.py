#!/usr/bin/env python3
"""Pooled single-relay converses for the symmetric two-relay Gaussian line network.

Companion code for
  attempts/gaussian-line-relay-network/2026-12-12-claude-opus-5-5-pooled-converses.md

Two genie reductions (Claims 2 and 3 of the attempt file) give
  C_2(a, s) <= C_RC(S12 = a + s, S13 = s, S23 = (sqrt a + sqrt s)^2)      (pool R1 and R2)
  C_2(s, s) <= C_RC(S12 = s,     S13 = 2 s, S23 = 2 s)                     (pool R2 and D, a = s)
where C_RC(S12, S13, S23) is the capacity of the scalar Gaussian relay channel with unit powers.
Each C_RC is bounded by the El Gamal-Gohari-Nair (EGN 2022) Corollary 1 bound in Gaussian form,
evaluated by egn_lowsnr.exact_terms (copied unchanged from
attempts/gaussian-relay-channel-capacity/code/egn_lowsnr.py, where it was validated against
EGN's Fig. 4).

The EGN value is a MAXIMUM over (rho, alpha, beta, sigma); a numerical optimiser can only
under-estimate it, so the printed bounds are [heuristic] until certified.  We use differential
evolution with several seeds plus a dense grid check (grid_check) to reduce that risk.

Run:  python3 pooled.py
"""
import numpy as np
from scipy.optimize import differential_evolution
from egn_lowsnr import exact_terms, cutset_rate, df_rate, cf_rate

LN2 = np.log(2)


def egn_rc(S12, S13, S23, seeds=(1, 2, 3, 4)):
    g12, g13, g23 = np.sqrt(S12), np.sqrt(S13), np.sqrt(S23)

    def unpack(x):
        return x[0], x[1], 1 - 10 ** x[2], x[3]

    def obj(x):
        rho, alpha, beta, sigma = unpack(x)
        if beta <= 0 or abs(sigma) >= 1:
            return 1e3
        R, sl, psd, _ = exact_terms(g12, g13, g23, 1.0, 1.0, rho, alpha, beta, sigma)
        if not np.isfinite(R):
            return 1e3
        pen = 0.0
        if sl < 0:
            pen += 1e4 * (-sl)
        if psd < 0:
            pen += 1e4 * (-psd)
        return -R + pen

    bounds = [(-0.999, 0.999), (0, 0.99999), (-12, -0.0001), (-0.999, 0.999)]
    best = None
    for sd in seeds:
        r = differential_evolution(obj, bounds, seed=sd, tol=1e-12, maxiter=3000, popsize=40,
                                   polish=True)
        if best is None or r.fun < best.fun:
            best = r
    rho, alpha, beta, sigma = unpack(best.x)
    R, sl, psd, _ = exact_terms(g12, g13, g23, 1.0, 1.0, rho, alpha, beta, sigma)
    return R, (rho, alpha, beta, sigma, sl, psd)


def grid_check(S12, S13, S23, n=(41, 41, 25, 41)):
    """Dense feasible-grid maximum of the EGN functional (sanity check against the optimiser)."""
    g12, g13, g23 = np.sqrt(S12), np.sqrt(S13), np.sqrt(S23)
    best = -np.inf
    for rho in np.linspace(-0.99, 0.99, n[0]):
        for alpha in np.linspace(0.0, 0.999, n[1]):
            for lb in np.linspace(-8, -0.001, n[2]):
                beta = 1 - 10 ** lb
                for sigma in np.linspace(-0.99, 0.99, n[3]):
                    if (1 - alpha) * (1 - beta) < sigma ** 2 * alpha * beta:
                        continue
                    R, sl, psd, _ = exact_terms(g12, g13, g23, 1.0, 1.0, rho, alpha, beta, sigma)
                    if sl >= 0 and np.isfinite(R) and R > best:
                        best = R
    return best


def report(label, S12, S13, S23, grid=False):
    R, info = egn_rc(S12, S13, S23)
    g = (np.sqrt(S12), np.sqrt(S13), np.sqrt(S23))
    cs = cutset_rate(*g, 1, 1)
    line = (f"{label}: RC(S12={S12:.4g}, S13={S13:.4g}, S23={S23:.4g})  "
            f"cutset {cs / LN2:.6f}  EGN {R / LN2:.6f}  [DF {df_rate(*g, 1, 1) / LN2:.6f}, "
            f"CF {cf_rate(*g, 1, 1) / LN2:.6f}] bits  params={np.round(info[:4], 5)}")
    if grid:
        line += f"  grid-max {grid_check(S12, S13, S23) / LN2:.6f}"
    print(line, flush=True)
    return R, cs


def pooled_relays(a, s):
    return a + s, s, (np.sqrt(a) + np.sqrt(s)) ** 2


def pooled_dest(s):
    return s, 2 * s, 2 * s


if __name__ == "__main__":
    print("Symmetric line network, K = 2.  Network cut-set = F(a + 2s) when s <= a + a^2.")
    for (a, s) in [(1, 1), (0.25, 0.25), (4, 4), (10, 10), (1, 0.25), (4, 1)]:
        print(f"--- a={a}, s={s}: F(a+2s) = {0.5 * np.log2(1 + a + 2 * s):.6f} bits")
        report("  pool R1+R2", *pooled_relays(a, s))
        if a == s:
            report("  pool R2+D ", *pooled_dest(s))
