"""Local L-BFGS refinement of the 572-point sum-dominant witness from scheduled_ratios.py.

Run from this directory:  python3 -B opus_refine_witness.py
Parametrization: p = softmax(theta) on the same support window {0,...,571}, start
theta = log(p + 1e-9).  Floating point only; this establishes nothing rigorous, it only
reports whether the optimizer finds a nearby law with a larger ratio (it does not).
"""
import os, sys
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scheduled_ratios import large_sum  # noqa: E402
from opus_search_integer import obj, stats  # noqa: E402

w = np.array(large_sum(), dtype=float)
p = w / w.sum()
h, s, d = stats(p)
print('start', (s - h) / (d - h), 'H', h, 'D+', s - h, 'D-', d - h)
res = minimize(obj, np.log(p + 1e-9), args=(1,), jac=True, method='L-BFGS-B',
               options={'maxiter': 20000, 'maxfun': 40000})
q = np.exp(res.x - res.x.max()); q /= q.sum()
h, s, d = stats(q)
print('end', (s - h) / (d - h), 'H', h, 'D+', s - h, 'D-', d - h, res.message)
