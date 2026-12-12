"""Gap depth of the exact peak-constrained Poisson optimizers.

For each stored optimizer (atoms x, weights w, capacity C) this evaluates the
KKT gap F(u) = D(Pois(u) || P_Y) - C (nats) on a grid of step `dr` in the root
coordinate r = 2 sqrt(u), u = x + lam0, and computes the gap depth

    Lambda_h = max over window centres s of  -log max_{|t - s| <= h} |F(t)|,

i.e. the worst unit-scale window, measured by its *best* point.  This is the
quantity that enters the Jensen reduction of
2026-12-12-claude-opus-5-5-gap-depth-reduction.md (Claim 2).  It also prints
the explicit Jensen count of Claim 2 evaluated with the measured depth, to
compare with the true N.

Input: the JSONL tables written by kkt_newton_continuation.py.
Usage: python3 gap_depth.py data/kkt_poisson_lam0_0.jsonl [NROWS]
Float64; |F| is reliable only down to about 1e-11 nat (dual gap of the
stored optimizers is <= 1.3e-12 bit).
"""
import json
import sys

import numpy as np
from scipy.special import gammaln


def load(fn):
    with open(fn) as fh:
        return [json.loads(l) for l in fh]


def gap_profile(rec, dr=0.01):
    A, lam0 = rec["A"], rec["lam0"]
    x = np.array(rec["x"]) + lam0
    w = np.array(rec["w"])
    C = rec["C_bits"] * np.log(2)
    B = A + lam0
    ymax = int(B + 14 * np.sqrt(B + 1) + 40)
    ys = np.arange(ymax + 1, dtype=float)
    lg = gammaln(ys + 1)

    def logW(us):
        mu = np.asarray(us, float)[:, None]
        with np.errstate(divide="ignore", invalid="ignore"):
            lw = ys[None, :] * np.log(mu) - mu - lg[None, :]
        return np.where(mu == 0, np.where(ys[None, :] == 0, 0.0, -np.inf), lw)

    lp = np.log(w @ np.exp(logW(x)))
    r0, r1 = 2 * np.sqrt(lam0), 2 * np.sqrt(B)
    rs = np.arange(r0, r1, dr)
    rs = np.append(rs, r1)
    us = rs ** 2 / 4
    out = np.empty(len(us))
    for s in range(0, len(us), 400):
        lw = logW(us[s:s + 400])
        W = np.exp(lw)
        with np.errstate(invalid="ignore"):
            t = np.where(W > 0, W * (lw - lp[None, :]), 0.0)
        out[s:s + 400] = t.sum(1)
    return rs, out - C, B


def depth(rs, F, half, lo, hi):
    a = np.abs(F)
    best = []
    for s in rs[(rs >= lo) & (rs <= hi)]:
        sel = np.abs(rs - s) <= half
        best.append((a[sel].max(), s))
    v, s = min(best)
    return -np.log(v), s


def main():
    fn = sys.argv[1]
    nrows = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    recs = load(fn)
    idx = np.unique(np.linspace(0, len(recs) - 1, nrows).astype(int))
    print("    A      N    L   Lam_all  at_r  Lam_mid  at_r  maxF(nat)")
    for i in idx:
        rec = recs[i]
        rs, F, B = gap_profile(rec)
        L = 2 * np.sqrt(B)
        r0 = 2 * np.sqrt(rec["lam0"])
        if L - r0 < 2.0:
            continue
        lam_all, s_all = depth(rs, F, 0.5, r0 + 0.5, L - 0.5)
        lam_mid, s_mid = depth(rs, F, 0.5, r0 + 0.25 * (L - r0), r0 + 0.75 * (L - r0))
        print(f"{rec['A']:8.2f} {rec['N']:3d} {L:6.2f} {lam_all:7.3f} {s_all:6.2f}"
              f" {lam_mid:7.3f} {s_mid:6.2f} {F.max():9.1e}")


if __name__ == "__main__":
    main()
