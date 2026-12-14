"""Referee-2: test of the Laplace-tangent bound (1) of 2026-12-13-codex-scheduled.md,
h <= log(2L) + 1/2 + (G - L^2 T)/(2L)  whenever L > 0 and L*M <= 1/2,
on random concave quantile profiles p (any log-concave density), in exact quadrature
(no convolution grid).  Usage: python referee2_bound1.py [n] [seed]"""
import sys
import numpy as np
from referee2_claim1 import U, I, profile

n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
worst = (np.inf, None)
lap = np.minimum(U, 1 - U)
for it in range(n):
    if it % 2:
        k = rng.integers(1, 5)
        p = profile(rng.normal(0, 3, 2 * k))
    else:            # perturbations of the Laplace profile (the equality case)
        eps = 10 ** rng.uniform(-4, -1)
        k = rng.integers(1, 4)
        p = np.minimum(lap, profile(rng.normal(0, 1, 2 * k)) / eps) if rng.random() < .5 else \
            lap + eps * profile(rng.normal(0, 1, 2 * k))
    M = p.max()
    h = -I(np.log(p)); G = 2 * I(U * (1 - U) / p); T = 2 * I(p)
    for L in (1 / (2 * M)) * np.array([1.0, 0.9, 0.5, 0.1]):
        slack = np.log(2 * L) + 0.5 + (G - L * L * T) / (2 * L) - h
        if slack < worst[0]:
            worst = (slack, (L * M, h, G, T))
print(f'{n} profiles x 4 values of L: min slack of (1) = {worst[0]:.3e} at (LM, h, G, T) =', np.round(worst[1], 6))
