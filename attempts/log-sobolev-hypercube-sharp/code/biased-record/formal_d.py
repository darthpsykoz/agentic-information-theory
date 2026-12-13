"""(1) The 'formal' tower gain D(g, mu) of the record gate with all inputs of mean mu, next to
the actual output mean E_mu[g] and the leaf-cost proxy kappa(mu): the positive gaps are not
tower values because mu is not a fixed point.  (2) Leaf costs LAM*I - H of the near-dictators
x1 OR AND_k at mean 2^-k.  Usage: python3 formal_d.py"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bcomp import *
from pattern_scan import kappa, LAM, g, m

print('mu      E_mu[g]   formal D   kappa proxy   D - kappa')
for nu in [0.05, 0.1, 0.125, 0.15, 0.2, 0.25, 0.3]:
    H, pi, mean = gate_stats(g, m, [nu] * m); s2 = 1 - nu * nu; J = pi.sum()
    D = (s2 * H - J * h2(s2)) / (J - s2)
    print('%.3f   %.4f    %.4f     %.4f        %+.4f' % (nu, mean, D, kappa(nu), D - kappa(nu)))
print('\nk   nu=2^-k     LAM*I-H-LAM   (LAM*I-H-LAM)/nu    for x1 OR AND_k')
for k in range(2, 13):
    X = np.arange(1 << (k + 1))
    f = np.where(((X & 1) == 1) | ((X >> 1) == (1 << k) - 1), -1.0, 1.0)
    mu, H, I = plain_stats(f); c = LAM * I - H - LAM
    print('%2d  %.6f    %+.5f       %+.3f' % (k, abs(mu), c, c / abs(mu)))
