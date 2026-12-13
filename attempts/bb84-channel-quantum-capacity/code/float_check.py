"""Float64 evaluation of a frozen certificate (exact integer amplitudes) on the BB84
oscillator limit at its rational q, for several output cutoffs K.
usage: float_check.py cert.json K1 [K2 ...]"""
import json
import sys
from fractions import Fraction

import numpy as np

from bb84_bosonic import evaluator, v_of_q

cert = json.load(open(sys.argv[1]))
q = Fraction(*cert["p"])
v = v_of_q(float(q))
A = np.array([[re for re, im in row] for row in cert["amplitudes"]], dtype=float)
A /= np.linalg.norm(A)
M = A.shape[1] - 1
for K in map(int, sys.argv[2:]):
    ev = evaluator(v, M, K, 3, [0, 1])
    Ic, pe, _ = ev.eval_and_grad(ev.from_full_psi(A), need_grad=False)
    print(f"q={q} v={v:.8f} M={M} K={K}: Ic={Ic:+.6e} bits, pe={pe:.2e}")
