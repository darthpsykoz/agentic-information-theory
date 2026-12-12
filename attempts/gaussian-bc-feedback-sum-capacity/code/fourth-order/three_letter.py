"""Exact (quadrature) evaluation of a 3-letter nonlinear feedback scheme on the
symmetric unit-gain Gaussian BC, independent unit noises, binary uniform messages:
    X1 = c0*s2
    X2 = c1*s1
    X3 = s1*(a3 + kap*Z11) + s2*(b3 + mu*Z22)
Z11 = receiver-1 noise at letter 1 (= Y11 - X1, known to the encoder by feedback),
Z22 = receiver-2 noise at letter 2.  Returns V = I(s1;Y1^3) + I(s2;Y2^3) (nats) and
E = sum_i E X_i^2.  Given (s1,s2,y_{k,1},y_{k,2}) the letter-3 output of receiver k is
Gaussian, so the 3-D densities are exact finite mixtures; integrals by tensor
Gauss-Hermite quadrature adapted to each conditional component.
"""
import numpy as np
from numpy.polynomial.hermite_e import hermegauss

NQ = 48
xq, wq = hermegauss(NQ)
wq = wq / np.sqrt(2 * np.pi)          # E f(N(0,1)) ~ sum wq f(xq)
S = (-1.0, 1.0)


def npdf(x, var):
    return np.exp(-x * x / (2 * var)) / np.sqrt(2 * np.pi * var)


def rx_info(own, other, mean1, mean2, mean3, var3):
    """I(own; Y1,Y2,Y3) for one receiver.  mean_l(own, other, y1, y2) give the conditional
    mean of letter l (letters 1,2 have unit noise; letter 3 has variance var3(own,other))."""
    # sample from p(y|own,other) by quadrature: y1 = m1 + z1, y2 = m2 + z2, y3 = m3 + sqrt(v)*z3
    Z1, Z2, Z3 = np.meshgrid(xq, xq, xq, indexing='ij')
    W = wq[:, None, None] * wq[None, :, None] * wq[None, None, :]

    def dens(u, y1, y2, y3):
        # p(y | own=u) = 1/2 sum_other ...
        tot = 0.0
        for o in S:
            tot = tot + 0.5 * npdf(y1 - mean1(u, o), 1.0) * npdf(y2 - mean2(u, o), 1.0) \
                * npdf(y3 - mean3(u, o, y1, y2), var3(u, o))
        return tot

    I = 0.0
    for u in S:
        for o in S:
            y1 = mean1(u, o) + Z1
            y2 = mean2(u, o) + Z2
            y3 = mean3(u, o, y1, y2) + np.sqrt(var3(u, o)) * Z3
            pu = dens(u, y1, y2, y3)
            pm = 0.5 * (dens(-1.0, y1, y2, y3) + dens(1.0, y1, y2, y3))
            I += 0.25 * np.sum(W * np.log(pu / pm))
    return I


def V_E(c0, c1, a3, kap, b3, mu):
    # receiver 1: own = s1, other = s2. y11 = c0 s2 + Z11, y12 = c1 s1 + Z12,
    # y13 = s1(a3 + kap (y11 - c0 s2)) + s2 b3 + mu s2 Z22 + Z13 : var 1 + mu^2
    I1 = rx_info(None, None,
                 lambda u, o: c0 * o, lambda u, o: c1 * u,
                 lambda u, o, y1, y2: u * (a3 + kap * (y1 - c0 * o)) + o * b3,
                 lambda u, o: 1.0 + mu ** 2)
    # receiver 2: own = s2, other = s1. y21 = c0 s2 + Z21, y22 = c1 s1 + Z22,
    # y23 = s2(b3 + mu (y22 - c1 s1)) + s1 a3 + kap s1 Z11 + Z23 : var 1 + kap^2
    I2 = rx_info(None, None,
                 lambda u, o: c0 * u, lambda u, o: c1 * o,
                 lambda u, o, y1, y2: u * (b3 + mu * (y2 - c1 * o)) + o * a3,
                 lambda u, o: 1.0 + kap ** 2)
    E = c0 ** 2 + c1 ** 2 + a3 ** 2 + kap ** 2 + b3 ** 2 + mu ** 2
    return I1 + I2, E


if __name__ == "__main__":
    # sanity: no feedback single letters -> V = I_BPSK(c0^2) + I_BPSK(c1^2)
    from scipy.integrate import quad
    def ibpsk(s):
        f = lambda y: npdf(y - np.sqrt(s), 1) * np.log(2 * npdf(y - np.sqrt(s), 1) /
                                                       (npdf(y - np.sqrt(s), 1) + npdf(y + np.sqrt(s), 1)))
        return quad(f, -30, 30)[0]
    V, E = V_E(0.3, 0.4, 0, 0, 0, 0)
    print("sanity:", V, ibpsk(0.09) + ibpsk(0.16))
