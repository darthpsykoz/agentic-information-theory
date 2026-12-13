"""Driver: p = 1/4 sandwich table.  Usage: python3 run_sandwich.py
For each target D0 and slope s = ln((1-D0)/D0) prints JSON lines with
  kind=up : chained-block (k=1) achievable point (D_n, I_n) and Lagrangian upper bound F_n(s)
  kind=low: separator lower bound F_low,m(s) (certified by the Jensen/BA bound; 'slack' is the
            unused certificate gap per letter, already subtracted).
All F values in nats per letter; R(D_n) >= (F_low - s D_n)/ln 2 bits.
"""
import sys, json, time
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from block_sandwich import chained_upper_k, lower_F_cert, h

p = 0.25
grid = [0.06, 0.1, 0.2, 0.3, 0.4, 0.45]
for D0 in grid:
    s = float(np.log((1 - D0) / D0))
    print(json.dumps({"kind": "slb", "D0": D0, "s": s,
                      "F": float(h(p) - np.log1p(np.exp(-s)))}), flush=True)
    for m in (8, 10, 12, 14):
        t = time.time()
        lo, sl = lower_F_cert(m, p, s, 6000)
        print(json.dumps({"kind": "low", "D0": D0, "m": m, "F": lo, "slack": sl,
                          "sec": round(time.time() - t, 1)}), flush=True)
    for n in (6, 8, 10, 12):
        t = time.time()
        F, Dn, I, err = chained_upper_k(n, p, s, 1, 1500, rounds=12, tol=1e-11)
        print(json.dumps({"kind": "up", "D0": D0, "n": n, "F": F, "D": Dn, "I": I,
                          "sec": round(time.time() - t, 1)}), flush=True)
