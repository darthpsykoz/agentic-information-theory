#!/usr/bin/env python3
"""
Lower-bound certificate for Witsenhausen's counterexample at (k, sigma) = (0.2, 5).

Bound chain (see attempts/witsenhausen-counterexample/2026-12-13-claude-opus-5-5-cluster-chain.md):
  J* >= (1/(sigma sqrt(2 pi))) * int_{-d/2}^{d/2} min_u T4(w(r), u) dr                (residue genie)
  T4  = sum_i w_i k^2 u_i^2 + sum_i int t_i^2 A_i B_{i+1} / (A_i + B_{i+1}) dy          (cumulative lemma,
        A_i = W_{i-1} + W_i,  B_{i+1} = W_{i+1} + W_{i+2},  W_j(y) = w_j phi(y - s_j)      4-point truncation)
      >= sum ctrl + sum_i [F0_i + DL_i + DR_i]                                              (supermodular split)
  F0 = t^2 int AB/(A+B),  DL = t^2 int A1 B^2/((A+A1+B)(A+B)),  DR = t^2 int B1 A^2/((A+B+B1)(A+B)).
Residues are rounded to a mesh (concavity in w), displacements to a grid of step h (unbiased common
rounding for ctrl and F0, deterministic box envelopes for DL, DR).  All tables are lower Riemann sums
using that every phi factor attains its extrema over an interval at the interval's endpoints (or at 0).

Floating point: float64 throughout; every table and weight is multiplied by (1 - 1e-9) (resp. 1 - 1e-12),
which dominates the accumulated relative rounding error of sums/products/quotients of positive numbers
(<= 1e4 operations per entry, unit roundoff 1.1e-16) and of numpy's exp (a few ulp; checked against decimal in check_exp()).
Usage:  python3 cluster_split_cert.py [--quick] [--cache FILE]   (full run: ~0.5-1 h on 10 cores)
"""
import sys, time, numpy as np
from fractions import Fraction as Fr
from multiprocessing import Pool

SIG, K2 = 5.0, 0.04
SQ2PI = np.sqrt(2 * np.pi)
MARG_T, MARG_W = 1 - 1e-9, 1 - 1e-12

def phi_nodes(m_lo, m_hi, dy):
    m = np.arange(m_lo, m_hi + 1, dtype=np.float64)
    z = m * dy
    return np.exp(-z * z / 2) / SQ2PI          # index j <-> node m_lo + j

def psi(A, B):
    return A * B / (A + B)

class Params:
    def __init__(s, quick=False):
        if quick:
            s.h, s.dgrid, s.M, s.Gc, s.tD, s.n, s.mq = 0.05, 51, 4.5, 2.5, 9.0, 8, 6
            s.rF, s.rD = 10, 4              # h/dyF, h/dyD
        else:
            s.h, s.dgrid, s.M, s.Gc, s.tD, s.n, s.mq = 0.02, 128, 4.5, 2.5, 9.0, 8, 17
            s.rF, s.rD = 8, 2
        s.d = s.h * s.dgrid
        s.S = int(round(s.M / s.h))         # u grid s*h, s=-S..S
        s.P = int(round(s.Gc / s.h))        # neighbour gap indices 0..P
        s.KD = int(round(s.tD / s.h))       # main gap indices 0..KD for D tables
        s.Gmax = s.dgrid + 2 * s.S          # largest gap index
        s.dyF, s.dyD = s.h / s.rF, s.h / s.rD
        s.Y = 7.0

# ---------------- tables (all lower bounds, times MARG_T) ----------------
def F0_table(a, b, p):
    """F0lo[k] <= t^2 int psi(a phi(y), b phi(y-t)) dy at t = k h (lower Riemann sum)."""
    r, dy = p.rF, p.dyF
    tmax = p.Gmax * p.h
    mlo, mhi = int(-p.Y / dy), int((tmax + p.Y) / dy) + 1
    ph = phi_nodes(mlo - r * p.Gmax - 1, mhi + 1, dy)
    off = -(mlo - r * p.Gmax - 1)          # node m -> ph[m + off]
    m = np.arange(mlo, mhi)                 # cells [m, m+1]
    Amin = a * np.minimum(ph[m + off], ph[m + 1 + off])
    out = np.zeros(p.Gmax + 1)
    for k in range(1, p.Gmax + 1):
        sh = r * k
        Bmin = b * np.minimum(ph[m - sh + off], ph[m + 1 - sh + off])
        out[k] = (k * p.h) ** 2 * dy * psi(Amin, Bmin).sum()
    return out * MARG_T

def D_tables(l, a, b, c, p):
    """DL[g1idx, tidx], DR[tidx, g3idx] lower envelopes over boxes |gap - grid gap| < h (gaps >= 0)."""
    r, dy = p.rD, p.dyD
    mlo, mhi = int(-p.Y / dy), int((p.tD + p.Y) / dy) + 1
    pad = r * (p.KD + p.P + 4)
    ph = phi_nodes(mlo - pad, mhi + pad, dy); off = -(mlo - pad)
    m = np.arange(mlo, mhi)
    # node-index offsets for gap g = j h :  j*r
    def lo(j): return max(j - 1, 0) * r
    def hi(j): return (j + 1) * r
    kk = np.arange(p.KD + 1)
    tlo = np.maximum(kk - 1, 0) * r; thi = (kk + 1) * r
    # B = b phi(y - t):  (y - t) in [m - thi, m+1 - tlo]
    Bmin = b * np.minimum(ph[m[None, :] - thi[:, None] + off], ph[m[None, :] + 1 - tlo[:, None] + off])
    e0 = m[None, :] - thi[:, None]; e1 = m[None, :] + 1 - tlo[:, None]
    Bmax = b * np.where((e0 <= 0) & (e1 >= 0), ph[off],          # interval contains 0 -> phi(0)
                        np.maximum(ph[e0 + off], ph[e1 + off]))
    Amin = a * np.minimum(ph[m + off], ph[m + 1 + off])
    Amax = a * np.maximum(ph[m + off], ph[m + 1 + off])
    t2 = (np.maximum(kk - 1, 0) * p.h) ** 2
    DL = np.zeros((p.P + 1, p.KD + 1)); DR = np.zeros((p.KD + 1, p.P + 1))
    for j in range(p.P + 1):
        if l > 0:
            # A1 = l phi(y + g1): (y + g1) in [m + lo(j), m+1 + hi(j)]
            A1 = l * np.minimum(ph[m + lo(j) + off], ph[m + 1 + hi(j) + off])
            integ = A1[None, :] * Bmin ** 2 / ((Amax + A1)[None, :] + Bmin) / (Amax[None, :] + Bmin)
            DL[j] = t2 * dy * integ.sum(1)
        if c > 0:
            # B1 = c phi(y - t - g3): in [m - thi - hi(j), m+1 - tlo - lo(j)]
            B1 = c * np.minimum(ph[m[None, :] - thi[:, None] - hi(j) + off],
                                ph[m[None, :] + 1 - tlo[:, None] - lo(j) + off])
            integ = B1 * Amin[None, :] ** 2 / (Amin[None, :] + Bmax + B1) / (Amin[None, :] + Bmax)
            DR[:, j] = t2 * dy * integ.sum(1)
    return DL * MARG_T, DR * MARG_T

# ---------------- dynamic programme over (u_{j-1}, u_j) ----------------
def chain_lower(args):
    rR, p = args
    idx = np.arange(-p.n, p.n + 1)
    x = rR + p.d * idx
    w = np.exp(-x * x / (2 * SIG ** 2)) * MARG_W
    nv = len(w); S = p.S; NU = 2 * S + 1; OV = NU
    s = np.arange(-S, S + 1)
    ctrl = np.append(K2 * (s * p.h) ** 2, K2 * p.M ** 2)        # overflow charged k^2 M^2
    G = p.dgrid + s[None, :] - s[:, None]                         # gap index, row = left vertex
    Gc = np.clip(G, 0, p.Gmax)
    INF = np.inf
    F0 = [F0_table(w[i], w[i + 1], p) for i in range(nv - 1)]
    DLs, DRs = [], []
    for i in range(nv - 1):
        l = w[i - 1] if i >= 1 else 0.0
        c = w[i + 2] if i + 2 < nv else 0.0
        DL, DR = D_tables(l, w[i], w[i + 1], c, p)
        DLs.append(DL); DRs.append(DR)
    # init (u_0, u_1)
    V = np.zeros((NU + 1, NU + 1))                             # overflow rows/cols: no edge term
    V[:NU, :NU] = np.where(G >= 0, F0[0][Gc], INF)
    V += w[0] * ctrl[:, None] + w[1] * ctrl[None, :]
    for j in range(1, nv - 1):
        # Dsum[g_ab, g_bc] = DL_{(j,j+1)}[g_ab, g_bc] + DR_{(j-1,j)}[g_ab, g_bc]
        Dsum = np.zeros((p.Gmax + 1, p.Gmax + 1))
        Dsum[:p.P + 1, :p.KD + 1] += DLs[j]
        Dsum[:p.KD + 1, :p.P + 1] += DRs[j - 1]
        Vn = np.full((NU + 1, NU + 1), INF)
        f0 = F0[j]
        for b in range(NU):
            base = V[:NU, b]
            ga = Gc[:, b]; gcv = Gc[b, :]
            Mx = base[:, None] + Dsum[np.ix_(ga, gcv)]
            best = np.minimum(Mx.min(0), V[OV, b])               # a = overflow: no D terms
            Vn[b, :NU] = np.where(G[b, :] >= 0, f0[gcv] + best, INF)
            Vn[b, OV] = V[:, b].min()                              # c = overflow: no edge terms
        Vn[OV, :NU] = V[:, OV].min()                               # b = overflow: no edge terms
        Vn[OV, OV] = V[:, OV].min()
        V = Vn + w[j + 1] * ctrl[None, :]
    return float(V.min()) * MARG_T, float(w.sum())

def check_exp():
    """max relative error of numpy exp against Python's decimal (40 digits) on a sample."""
    from decimal import Decimal, getcontext
    getcontext().prec = 40
    z = np.random.default_rng(1).uniform(0, 60, 3000)
    v = np.exp(-z)
    return max(float(abs(Decimal(float(v[i])) / (-Decimal(float(z[i]))).exp() - 1)) for i in range(len(z)))

def main():
    quick = '--quick' in sys.argv
    p = Params(quick)
    t0 = time.time()
    print('params h=%g d=%g M=%g Gc=%g tD=%g n=%d mesh=%d' % (p.h, p.d, p.M, p.Gc, p.tD, p.n, p.mq), flush=True)
    print('max rel err of np.exp on sample vs decimal: %.3e' % check_exp(), flush=True)
    q = p.d / (2 * p.mq)
    rs = [j * q for j in range(p.mq + 1)]
    # optional resume cache (one line 'j value sum_w' per finished residue); pass --cache FILE
    cache = sys.argv[sys.argv.index('--cache') + 1] if '--cache' in sys.argv else None
    done = {}
    if cache:
        import os
        if os.path.exists(cache):
            for line in open(cache):
                j, v, ws = line.split(); done[int(j)] = (float(v), float(ws))
    todo = [j for j in range(len(rs)) if j not in done]
    with Pool(min(10, max(1, len(todo)))) as pool:
        for j, out in zip(todo, pool.imap(chain_lower, [(rs[j], p) for j in todo])):
            done[j] = out
            if cache:
                with open(cache, 'a') as fh:
                    fh.write('%d %r %r\n' % (j, out[0], out[1]))
    res = [done[j] for j in range(len(rs))]
    z = [v for v, _ in res]
    for r, (v, ws) in zip(rs, res):
        print('r=%.4f  DP=%.9f  sum_w=%.6f' % (r, v, ws), flush=True)
    # trapezoid over [0, d/2], doubled by reflection symmetry
    Z = [Fr(v) for v in z]
    trap = Fr(q) * (sum(Z) - (Z[0] + Z[-1]) / 2) * 2
    qq = Fr(q)
    lower = trap / (Fr(5) * Fr(2507, 1000) * (1 + qq * qq / 4)) - Fr(76, 100) * Fr(p.h) ** 2
    print('certified lower bound J*(0.2,5) >= %.6f' % float(lower), flush=True)
    print('time %.1f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
