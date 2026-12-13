"""Numerical sanity check of the root-coordinate Jensen count (Claims 1-2 of
2026-12-12-claude-opus-5-5-gap-depth-reduction.md) on stored exact optimizers.

f(zeta) = F(zeta^2/4), F(u) = u Log u - u - sum_y p_u(y) l_y - C,
l_y = log(y! P_Y(y)), is the analytic continuation of the KKT gap
D(Pois(u) || P_Y) - C to Re zeta > 0.  For a real centre zeta0 and radius R
this script
  * checks f against the real-variable gap at zeta0,
  * evaluates the Jensen mean  (1/2pi) int log|f(zeta0 + R e^{it})| dt,
  * reports max_t [log|f| - (Im zeta)^2/2] on the circle (the growth factor
    log Q' of Lemma 2, which the theorem bounds by O(log B)),
  * compares the Jensen budget  mean - log|f(zeta0)|  with the atom
    contribution  2 * sum_{atoms in disc} log(R / |a - zeta0|)  (Jensen
    guarantees budget >= contribution, since interior atoms are double zeros).
Usage: python3 jensen_window_check.py data/kkt_poisson_lam0_0.jsonl
"""
import json
import sys

import numpy as np
from scipy.special import gammaln


def setup(rec):
    lam0 = rec["lam0"]
    x = np.array(rec["x"]) + lam0
    w = np.array(rec["w"])
    C = rec["C_bits"] * np.log(2)
    B = rec["A"] + lam0
    ymax = int(3 * B + 30 * np.sqrt(3 * B) + 80)
    ys = np.arange(ymax + 1, dtype=float)
    lg = gammaln(ys + 1)
    with np.errstate(divide="ignore", invalid="ignore"):
        lw = ys[None, :] * np.log(x[:, None]) - x[:, None] - lg[None, :]
    lw = np.where(x[:, None] == 0, np.where(ys[None, :] == 0, 0.0, -np.inf), lw)
    m = lw.max(0)
    logP = m + np.log((w[:, None] * np.exp(lw - m[None, :])).sum(0))
    ell = lg + logP
    return dict(x=x, C=C, B=B, ys=ys, lg=lg, ell=ell, lam0=lam0)


def f(S, zeta):
    zeta = np.atleast_1d(np.asarray(zeta, complex))
    u = zeta ** 2 / 4
    ys, lg, ell = S["ys"], S["lg"], S["ell"]
    out = np.empty(len(u), complex)
    for i, uu in enumerate(u):
        lp = -uu + ys * np.log(uu) - lg          # log p_u(y), complex
        out[i] = uu * np.log(uu) - uu - np.sum(np.exp(lp) * ell) - S["C"]
    return out


def real_gap(S, zeta0):
    u = zeta0 ** 2 / 4
    ys, lg = S["ys"], S["lg"]
    lw = ys * np.log(u) - u - lg
    W = np.exp(lw)
    logP = S["ell"] - lg
    return float(np.sum(W * (lw - logP))) - S["C"]


def main():
    recs = [json.loads(l) for l in open(sys.argv[1])]
    rec = recs[-1]
    S = setup(rec)
    L = 2 * np.sqrt(S["B"])
    roots = 2 * np.sqrt(S["x"])
    print(f"A = {rec['A']:.2f}, N = {rec['N']}, L = {L:.3f}")
    print(" zeta0    R    |f(z0)|   rel.err  logQ'max  Jensen_budget  atom_contrib")
    nt = 2048
    th = (np.arange(nt) + 0.5) * 2 * np.pi / nt
    for frac in (0.3, 0.5, 0.7):
        c = frac * L
        # pick the reference point of largest |f| within +-1/2 of c
        cand = np.linspace(c - 0.5, c + 0.5, 101)
        vals = np.abs([real_gap(S, z) for z in cand])
        z0 = cand[np.argmax(vals)]
        f0 = f(S, z0)[0]
        rel = abs(f0.real - real_gap(S, z0)) / abs(real_gap(S, z0))
        for R in (4.0, 6.0, 8.0):
            if z0 <= R:
                continue
            zc = z0 + R * np.exp(1j * th)
            fv = f(S, zc)
            logabs = np.log(np.abs(fv))
            mean = logabs.mean()
            growth = (logabs - zc.imag ** 2 / 2).max()
            budget = mean - np.log(abs(f0))
            inside = roots[np.abs(roots - z0) < R]
            contrib = 2 * np.sum(np.log(R / np.abs(inside - z0)))
            print(f"{z0:6.2f} {R:5.1f} {abs(f0):9.2e} {rel:8.1e} {growth:8.2f}"
                  f" {budget:12.2f} {contrib:12.2f}")


if __name__ == "__main__":
    main()
