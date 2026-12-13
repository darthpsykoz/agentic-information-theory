"""Binary source, Hamming distortion, normalized output-first KL, deterministic decoder.

Evaluates the single-letter formula of Claim 2 of
2026-12-12-claude-opus-5-5-deterministic-decoder.md,

  D_det(R, Rc, P) = min E[d(X,Y)]  over P_{Y|X}
      s.t. I(X;Y) <= R,  D(q||p) <= P,  E_q[-log2 p(Y)] <= R + Rc + P,   (q = P_Y)

by brute force over the two-parameter channel P_{Y|X} (grid of 801 x 801),
and compares it with the classical distortion-rate value A(R)
(same minimisation without the two output constraints).

Source p = Bern(0.2).  Pure numpy, a few seconds.
"""
import numpy as np

p1 = 0.2
p = np.array([1 - p1, p1])
N = 801
e01 = np.linspace(0, 1, N)[:, None]   # P(Y=1 | X=0)
e10 = np.linspace(0, 1, N)[None, :]   # P(Y=0 | X=1)


def h(x):
    x = np.clip(x, 1e-300, 1)
    return -x * np.log2(x)


q1 = p[0] * e01 + p[1] * (1 - e10)
q0 = 1 - q1
HY = h(q0) + h(q1)
HYgX = p[0] * (h(e01) + h(1 - e01)) + p[1] * (h(e10) + h(1 - e10))
I = HY - HYgX
dist = p[0] * e01 + p[1] * e10
cross = -(q0 * np.log2(p[0]) + q1 * np.log2(p[1]))
KL = cross - HY

print("p = Bern(0.2), Hamming.  columns: R, Rc, P, A(R) (classical), D_det")
for R in [0.1, 0.2, 0.3, 0.5]:
    A = dist[I <= R + 1e-12].min()
    for Rc in [0.0, 0.2]:
        for P in [0.01, 0.05, 0.1, 0.3]:
            ok = (I <= R + 1e-12) & (KL <= P + 1e-12) & (cross <= R + Rc + P + 1e-12)
            Dd = dist[ok].min() if ok.any() else np.inf
            print(f"R={R:.2f} Rc={Rc:.2f} P={P:.2f}  A={A:.4f}  D_det={Dd:.4f}")
