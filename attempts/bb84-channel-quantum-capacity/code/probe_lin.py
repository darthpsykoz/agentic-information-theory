"""Evaluate squeezed mod-3 rank-2 seeds on Phi_v.
usage: probe_lin.py v M K alpha r w res(e.g. 0,1)"""
import sys
import time
from bb84_bosonic import evaluator, q_of_v, fb

v = float(sys.argv[1]); M = int(sys.argv[2]); K = int(sys.argv[3])
alpha = float(sys.argv[4]); r = float(sys.argv[5]); w = float(sys.argv[6])
res = [int(x) for x in sys.argv[7].split(',')]
t0 = time.time()
ev = evaluator(v, M, K, 3, res)
c = fb.make_squeezed_mod_init(M, 3, res, mean_n=alpha ** 2, squeeze_r=r, weights=[w, 1 - w])
Ic, pe, _ = ev.eval_and_grad(c, need_grad=False)
print(f"v={v} q={q_of_v(v):.6f} M={M} K={K} alpha={alpha} r={r} w={w} res={res}: "
      f"Ic={Ic:+.6e} pe={pe:.2e} ({time.time() - t0:.1f}s)", flush=True)
