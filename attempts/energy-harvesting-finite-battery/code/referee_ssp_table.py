"""Recompute Table I of Shemuel-Sabag-Permuter (arXiv:2502.07566v1) in floating point (referee).

For each eta with the printed |Q| = N + 1, compute
  * the reset-graph optimum with L = |Q| (= their lower Q-graph, Theorem 2, under the
    identification of the audited attempt), and
  * the boosted optimum b_N with N = |Q| - 1 (= their upper Q-graph, Theorem 3).
These are float64 optimisations (non-rigorous, accuracy about 1e-10); they test (i) whether the
problem model coincides with theirs, (ii) whether the graph identifications reproduce their
numbers, and (iii) whether the eta = 0.5 row is anomalous.
"""

import math
import sys
import warnings

from referee_solver import BoostedProgram, ResetProgram

warnings.filterwarnings("ignore")

TABLE = {  # eta: (|Q|, printed LB, printed UB)
    0.1: (100, 0.234150, 0.234151),
    0.2: (70, 0.360193, 0.360194),
    0.3: (40, 0.457051, 0.457052),
    0.4: (30, 0.538820, 0.538821),
    0.5: (20, 0.610944, 0.610945),
    0.6: (16, 0.678468, 0.678469),
    0.7: (12, 0.743533, 0.743534),
    0.8: (8, 0.810034, 0.810035),
    0.9: (7, 0.884596, 0.884597),
}

if __name__ == "__main__":
    etas = [float(a) for a in sys.argv[1:]] or sorted(TABLE)
    ln2 = math.log(2)
    print("eta  |Q|  lower(reset L=|Q|)  upper(boosted N=|Q|-1)  printed LB  printed UB  consistent?")
    for eta in etas:
        nq, lb, ub = TABLE[eta]
        _, lo = ResetProgram(eta, nq).solve()
        _, hi = BoostedProgram(eta, nq - 1).solve()
        lo, hi = lo / ln2, hi / ln2
        ok = (abs(lo - lb) < 1.5e-6) and (abs(hi - ub) < 1.5e-6)
        print(f"{eta:.1f}  {nq:3d}  {lo:.9f}         {hi:.9f}             {lb:.6f}    {ub:.6f}    {ok}",
              flush=True)
