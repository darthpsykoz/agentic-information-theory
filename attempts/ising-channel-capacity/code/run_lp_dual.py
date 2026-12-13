"""Compute the open-loop dual upper bound U_m (order-m Markov test kernel) by a cutting-plane LP.

Usage: python3 run_lp_dual.py m rounds outdir
Saves outdir/Lq_m{m}.npy (the test kernel as -log2 Q(y|ctx), flat index 2*ctx+y,
ctx = (y_1..y_m) big-endian) and prints the LP relaxation value (a lower bound on U_m)
and the exact max-mean-cycle value of the rounded kernel (an upper bound on C,
before the rigorous re-verification in verify_upper.py)."""
import sys, os, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ising_core import lp_dual

m = int(sys.argv[1]); rounds = int(sys.argv[2]); out = sys.argv[3]
t = time.time()
lpv, up, Lq = lp_dual(m, rounds=rounds, grid=np.linspace(0.02, 0.98, 25), verbose=True,
                      save_path=os.path.join(out, 'Lq_m%d.npy' % m))
np.save(os.path.join(out, 'Lq_m%d.npy' % m), Lq)
print(m, 'LP relaxation (<= U_m)', lpv, 'exact rho(Q) (>= U_m)', up, 'secs', time.time() - t, flush=True)
