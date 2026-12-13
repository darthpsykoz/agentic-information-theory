"""Biased block-composition calculus for the Fourier entropy-influence ratio.

Conventions: inputs y_i in {+1,-1}; table index bit i = 1 <=> y_i = -1; tables are +-1 arrays.
For a gate g and independent inputs with means mu_i the mu-biased Fourier weights are
w_S = (E[g prod_{i in S} (y_i-mu_i)/sigma_i])^2.  If f = g(h_1,...,h_m) on disjoint variable
blocks with E h_i = mu_i, then (exactly)
    H(f) = H(w) + sum_i pi_i * eta(h_i),     I(f) = sum_i pi_i * iota(h_i),
with pi_i = sum_{S ni i} w_S, eta(h) = (H(h) - h2(1-mu^2))/(1-mu^2), iota(h) = I(h)/(1-mu^2).
"""
import numpy as np, sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'fei-constant-search'))


def record():
    from certify import core_from_design, ag23_classes, host_edges
    cl = ag23_classes()
    core = core_from_design(9, cl[(0, 1)] + cl[(1, 0)], cl[(1, 1)] + cl[(1, 2)])
    EDGES = [(27, 283), (45, 173), (195, 227), (360, 362), (216, 220), (54, 118),
             (325, 341), (390, 398), (432, 433)]
    f, n = host_edges(core, 9, EDGES)
    return f.astype(float), n


def biased_coeffs(g, m, mus):
    v = np.asarray(g, float).reshape([2] * m)  # axis k of reshape = bit (m-1-k)
    for i in range(m):
        ax = m - 1 - i
        mu = mus[i]; s = np.sqrt(1 - mu * mu); a = (1 + mu) / 2; b = (1 - mu) / 2
        v = np.moveaxis(v, ax, 0)
        v0, v1 = v[0].copy(), v[1].copy()
        v = np.stack([a * v0 + b * v1, (a * v0 * (1 - mu) + b * v1 * (-1 - mu)) / s])
        v = np.moveaxis(v, 0, ax)
    return v.reshape(1 << m)


SIZES = {}


def popc(m):
    if m not in SIZES:
        X = np.arange(1 << m)
        SIZES[m] = np.array([(X >> i) & 1 for i in range(m)])  # m x N
    return SIZES[m]


def gate_stats(g, m, mus):
    c = biased_coeffs(g, m, mus); w = c * c
    nz = w > 1e-300
    H = -(w[nz] * np.log2(w[nz])).sum()
    pi = popc(m) @ w
    return H, pi, c[0]


def h2(p):
    p = np.clip(p, 0, 1)
    out = 0.0
    for q in (p, 1 - p):
        if q > 0: out -= q * np.log2(q)
    return out


def plain_stats(f):
    f = np.asarray(f, float); N = f.size; m = N.bit_length() - 1
    c = biased_coeffs(f, m, [0.0] * m); w = c * c; nz = w > 1e-300
    return c[0], -(w[nz] * np.log2(w[nz])).sum(), (popc(m).sum(0) * w).sum()


def eta_iota(mu, H, I):
    s2 = 1 - mu * mu
    return (H - h2(s2)) / s2, I / s2
