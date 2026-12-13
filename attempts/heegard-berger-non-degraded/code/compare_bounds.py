"""Compare, for the fair BSC(p)/BEC(e) example: max(WZ1,WZ2), the Unal-Wagner minimax
converse (alpha=0 coupling, brute-force convex program), the new less-noisy sandwich
converse (ln_sandwich.py) and the HB inner bound (Lagrangian dual).  Floating point.
Usage: python3 compare_bounds.py p e [hb]"""
import sys, numpy as np
from hb_tools import HB, Minimax, wz1, wz2
from ln_sandwich import feasible_frontier, bound

p, e = float(sys.argv[1]), float(sys.argv[2])
do_hb = len(sys.argv) > 3
fr = feasible_frontier(p, e)
print("p=%.3f e=%.3f  LN-feasible (e',zeta_min) frontier (every 10th):" % (p, e),
      [(round(a, 3), round(b, 4)) for a, b in fr[::10]], flush=True)
mm = Minimax(p, e)
hb = HB(p, e, N=1501) if do_hb else None
x0 = None
print("  D1     D2     maxWZ     minimax   LNsand    HB", flush=True)
for D1 in [0.0, 0.02, 0.04, 0.06, 0.08]:
    for D2 in np.round(np.linspace(0.02, e / 2 - 0.02, 5), 4):
        w = max(wz1(p, D1), wz2(e, D2))
        m = mm.value(D1, D2)
        b = bound(p, e, D1, D2, fr)
        if hb is not None:
            v, x0 = hb.value(D1, D2, x0)
        else:
            v = float('nan')
        flag = " <-- new LB beats minimax" if b > m + 1e-6 else ""
        print("%.3f  %.4f  %.5f  %.5f  %.5f  %.5f%s" % (D1, D2, w, m, b, v, flag), flush=True)
