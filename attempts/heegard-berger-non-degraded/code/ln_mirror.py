"""Mirror less-noisy sandwich bound for the BEC-less-noisy regime 2p < e <= 4p(1-p):
   R >= WZ2(D2) + ln((1-2p')/(1-2p)) * phi1(D1),  4p'(1-p') = e,
   phi1(D1) = min_{x<=D1} (1-h(p*x)) (p-D1)/(p-x)   (D1 < p).
Compared with max(WZ1,WZ2), the minimax converse and HB.  Floating point."""
import sys, numpy as np
from hb_tools import h, star, HB, Minimax, wz1, wz2
p, e = float(sys.argv[1]), float(sys.argv[2])
pp = (1 - np.sqrt(1 - e)) / 2
fac = np.log((1 - 2 * pp) / (1 - 2 * p))
def phi1(D1):
    if D1 >= p: return 0.0
    xs = np.linspace(0, D1, 4001)
    return float(np.min((1 - h(star(p, xs))) * (p - D1) / (p - xs)))
mm = Minimax(p, e); hb = HB(p, e, N=1501); x0 = None
print("p=%.3f e=%.3f p'=%.5f factor=%.5f" % (p, e, pp, fac))
print("  D1     D2    maxWZ    minimax  mirror   HB")
for D1, D2 in [(0.04, 0.02), (0.06, 0.02), (0.06, 0.042), (0.08, 0.042), (0.08, 0.064), (0.10, 0.086)]:
    v, x0 = hb.value(D1, D2, x0)
    b = wz2(e, D2) + fac * phi1(D1)
    print("%.3f  %.3f  %.5f  %.5f  %.5f  %.5f" % (D1, D2, max(wz1(p, D1), wz2(e, D2)), mm.value(D1, D2), b, v), flush=True)
