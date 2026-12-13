"""Separator lower bound on the SLB gap at p=1/4, D=1/19 (compare Claim 3 of the
critical-gap attempt).  Scans s on a small grid; prints the best certified gap in nats."""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from block_sandwich import lower_F_cert, h

p, D = 0.25, 1 / 19
for m in (14,):
    best = max((lower_F_cert(m, p, s, 6000)[0] - s * D, s)
               for s in np.log(18) + np.linspace(0.0, 0.4, 9))
    print(m, "gap >=", best[0] - (h(p) - h(D)), "nats at s =", best[1], flush=True)
