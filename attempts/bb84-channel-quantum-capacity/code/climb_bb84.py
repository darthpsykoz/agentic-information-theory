#!/usr/bin/env python3
"""Continuation in v of real mod-m rank-R codes on the additive-noise channel Phi_v
(BB84 oscillator limit). Saves states with Ic > 0 to --out-dir.

usage: climb_bb84.py --mod 3 --res 0 1 --M 150 --K 230 --v-list 0.36 0.37 ... \
           [--init file.npy | --nbar 20 --r 0.5 --w 0.5] --out-dir states
"""
import argparse
import time
from math import sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

from bb84_bosonic import evaluator, q_of_v, fb


def opt(ev, c_init, maxiter, method):
    x0 = ev.pack(c_init)
    Ic0, pe0, _ = ev.eval_and_grad(c_init, need_grad=False)
    scale = min(max(1.0 / max(abs(Ic0), 1e-12), 1e2), 1e10)
    best = {"Ic": Ic0, "x": x0.copy(), "pe": pe0}

    def obj(x):
        Ic, pe, g = ev.eval_and_grad(ev.unpack(x), need_grad=True)
        if Ic > best["Ic"] and pe < 1e-6:
            best.update(Ic=Ic, x=x.copy(), pe=pe)
        return -scale * Ic, -2.0 * scale * ev.pack(g)

    opts = {"maxiter": maxiter, "gtol": 1e-10}
    if method == "L-BFGS-B":
        opts.update(maxcor=60, ftol=1e-16)
    res = minimize(obj, x0, jac=True, method=method, options=opts)
    best_ic = best["Ic"]
    print(f"   [{method}] nit={res.nit} nfev={res.nfev} Ic0={Ic0:+.4e} -> {best_ic:+.4e} msg={str(res.message)[:50]}", flush=True)
    c = ev.unpack(best["x"])
    nrm = sqrt(sum(float(np.vdot(ci, ci).real) for ci in c))
    return best["Ic"], best["pe"], [ci / nrm for ci in c]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mod", type=int, default=3)
    ap.add_argument("--res", type=int, nargs="+", default=[0, 1])
    ap.add_argument("--M", type=int, required=True)
    ap.add_argument("--K", type=int, required=True)
    ap.add_argument("--v-list", type=float, nargs="+", required=True)
    ap.add_argument("--init", type=Path)
    ap.add_argument("--nbar", type=float, default=20.0)
    ap.add_argument("--r", type=float, default=0.5)
    ap.add_argument("--w", type=float, default=0.5)
    ap.add_argument("--maxiter", type=int, default=1500)
    ap.add_argument("--rounds", type=int, default=2)
    ap.add_argument("--method", default="L-BFGS-B")
    ap.add_argument("--name", default="mod3")
    ap.add_argument("--out-dir", type=Path, required=True)
    a = ap.parse_args()
    a.out_dir.mkdir(parents=True, exist_ok=True)
    R = len(a.res)
    ev = evaluator(a.v_list[0], a.M, a.K, a.mod, a.res)
    if a.init is not None:
        A = np.load(a.init).real
        P = np.zeros((R, a.M + 1))
        m = min(a.M + 1, A.shape[1])
        P[:, :m] = A[:, :m]
        c = ev.from_full_psi(P)
    else:
        ws = [a.w, 1 - a.w] if R == 2 else [1.0 / R] * R
        c = fb.make_squeezed_mod_init(a.M, a.mod, a.res, mean_n=a.nbar, squeeze_r=a.r, weights=ws)
    for v in a.v_list:
        t0 = time.time()
        ev = evaluator(v, a.M, a.K, a.mod, a.res)
        for _ in range(a.rounds):
            Ic, pe, c = opt(ev, c, a.maxiter, a.method)
        ws = [float(np.vdot(ci, ci).real) for ci in c]
        nbar = sum(float(np.sum(ev.in_idx[i] * c[i] ** 2)) for i in range(R))
        tail = sum(float(np.sum(c[i][-3:] ** 2)) for i in range(R))
        print(f"v={v:.5f} q={q_of_v(v):.6f} Ic={Ic:+.6e} pe={pe:.1e} nbar={nbar:.2f} "
              f"w={[round(x, 4) for x in ws]} tail={tail:.1e} ({time.time() - t0:.0f}s)", flush=True)
        if Ic > 1e-12 and pe < 1e-6:
            np.save(a.out_dir / f"{a.name}_M{a.M}_K{a.K}_v{v:.5f}.npy", ev.to_full_psi(c))
        else:
            break


if __name__ == "__main__":
    main()
