"""R_HB (Lagrangian dual, floating point) versus max(WZ1,WZ2) on a (D1,D2) grid.
Usage: python3 hb_vs_wz.py p e"""
import sys, numpy as np
from hb_tools import HB, wz1, wz2
p, e = float(sys.argv[1]), float(sys.argv[2])
hb = HB(p, e, N=1501)
D1s = [0.02, 0.04, 0.06, 0.08, 0.10]
D2s = np.round(np.linspace(0.02, e / 2 - 0.02, 6), 4)
print("p=%.3f e=%.3f ; rows D1, cols D2=%s ; entries HB - max(WZ1,WZ2)" % (p, e, list(D2s)), flush=True)
x0 = None
for D1 in D1s:
    out = []
    for D2 in D2s:
        v, x0 = hb.value(D1, D2, x0)
        out.append(v - max(wz1(p, D1), wz2(e, D2)))
    print("%.3f " % D1 + " ".join("%+.5f" % g for g in out), flush=True)
