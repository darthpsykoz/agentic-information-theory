#!/usr/bin/env python3
"""UV-corner vs Marton-corner on the BSC-noisy version of the Claim-4 channel.

X = {0,1,2}, K = 1{X != 0}, Y1 = BSC_d(K), Y2: 0 -> Bern(1/2), 1 -> 0, 2 -> 1.
Uses the evaluators of corner_scan.py (lower estimates of maxima).
"""
import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from corner_scan import Corner  # noqa: E402

W2 = np.array([[.5, .5], [1, 0], [0, 1.]])
ds = [float(a) for a in sys.argv[1:]] or [0.0, 0.02, 0.05, 0.1, 0.2, 0.3]
for d in ds:
    c = Corner(np.array([[1 - d, d], [d, 1 - d]]), W2)
    g, _ = c.G()
    uv, su = c.uv_corner(grid=11)
    m, sm = c.marton_corner(restarts=12)
    print(f"d={d} C1={c.C1:.5f} G={g:.5f} UV={uv:.5f}@s={su:.2f} "
          f"Marton={m:.5f}@s={sm:.3f} UV-Marton={uv - m:+.5f}", flush=True)
