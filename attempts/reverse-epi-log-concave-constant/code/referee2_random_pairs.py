"""Referee-2: proof-inequality slacks on random (non-optimised) piecewise log-linear pairs,
with random reflections; grid as in referee2_optimizer.py.  Usage: python referee2_random_pairs.py [n] [seed]"""
import sys
import numpy as np
import referee2_optimizer as R

n = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
worst, rmax, used = {}, 0.0, 0
for it in range(n):
    kx, ky = rng.integers(2, 5), rng.integers(2, 5)
    f = R.density(R.rand_params(rng, kx), kx); g = R.density(R.rand_params(rng, ky), ky)
    if f is None or g is None:
        continue
    # skip pairs the grid cannot resolve (very narrow laws): need >= 250 cells per Gini mean
    if rng.random() < 0.5:
        g = g[::-1]
    q = R.quantities(f, g)
    if min(q['GX'], q['GY']) < 250 * R.DX:
        continue
    used += 1
    rmax = max(rmax, q['ratio'])
    for key, val in R.checks(q).items():
        if key not in worst or val < worst[key][0]:
            worst[key] = (val, q['ratio'], q['GX'] / q['GY'])
print(f'{used} resolved random pairs; max ratio {rmax:.6f}')
for key, (val, rat, gr) in sorted(worst.items()):
    print(f'  {key:28s} {val: .3e}   (ratio {rat:.4f}, G_X/G_Y {gr:.3f})')
