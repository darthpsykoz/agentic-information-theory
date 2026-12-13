"""Heuristic (Claim 7): alignment exponent of a deterministic-quantiser decode-the-codeword scheme.
E_fix(R) = min (1-D) d(b0||p) + D d(b1||p)  s.t. (1-D) b0 + D (1-b1) >= u,  h(u) = R + h(D),
versus d_b(q_R||p), q_R = (u-D)/(1-2D) (the Kelly-Wagner outer bound when no time sharing)."""
import numpy as np
from wz_dsbs_bounds import h, hinv, db
for p, D in [(0.1, 0.05), (0.05, 0.03)]:
    print(f"p={p} D={D}")
    for R in np.linspace(h(D*(1-p)+p*(1-D)) - h(D) + 0.02, 1 - h(D) - 0.05, 5):
        u = hinv(R + h(D)); qR = (u - D)/(1 - 2*D)
        best = 1e9
        for b1 in np.linspace(1e-6, p, 4000):
            b0 = (u - D*(1 - b1))/(1 - D)
            if p <= b0 < 1: best = min(best, (1-D)*db(b0, p) + D*db(b1, p))
        print(f"  R={R:.4f}  E_fix={best:.5f}  d(q_R||p)={db(qR,p):.5f}  ratio={best/db(qR,p):.4f}  (1-2D)^2={(1-2*D)**2:.4f}")
