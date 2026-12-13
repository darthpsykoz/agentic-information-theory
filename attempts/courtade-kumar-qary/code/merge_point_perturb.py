"""First-order test of PMS around sets whose sections are cylinders.
Sections of A in [2]x[2]x Omega3: empty (w0), full (wf), {x1=0} (w1), {x2=0} (w2),
and a small fraction eps of a point section {(0,0)} (or other 2x2 set), taken from w0.
Prints (L-R)/eps for small eps; positive => PMS violated."""
import numpy as np, sys
from merge_types_search import objective

def sec(cells):
    S = np.zeros((2, 2))
    for c in cells: S[c] = 1
    return S

base = [sec([]), sec([(0,0),(0,1),(1,0),(1,1)]), sec([(0,0),(0,1)]), sec([(0,0),(1,0)])]
extra = {"point": sec([(0,0)]), "antipoint": sec([(0,1),(1,0),(1,1)]),
         "diag": sec([(0,0),(1,1)]), "L": sec([(0,0),(0,1),(1,0)])}
rng = np.random.default_rng(20261212)
best = -1
for name, P in extra.items():
    S = np.array(base+[P])
    for r in [0.05, 0.1, 0.2, 0.3, 0.5, 0.7, 0.9]:
        for c in [0.0, 0.1, 1.0]:
            for _ in range(200):
                w = rng.dirichlet(np.ones(4))
                for eps in [1e-4]:
                    ww = np.append(w*(1-eps), eps)
                    v = objective(ww, S, r, c)/eps
                    if v > best:
                        best = v; arg = (name, r, c, np.round(w, 3), eps)
print("max (L-R)/eps:", best, arg)
