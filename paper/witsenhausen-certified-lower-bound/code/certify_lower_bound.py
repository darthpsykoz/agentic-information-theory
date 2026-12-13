#!/usr/bin/env python3
"""
Certified lower bound on the optimal cost of Witsenhausen's counterexample at (k, sigma) = (0.2, 5),
computed with OUTWARD (directed) rounding.  Supplementary code for the manuscript
"A Certified Lower Bound for Witsenhausen's Counterexample at the Benchmark Parameters".

Bound chain (manuscript Sections III-IV): residue genie -> cumulative-weight edge relaxation with
four-level truncation -> supermodular split into F0 + DL + DR -> residue mesh -> grid rounding with
the 0.76 h^2 deduction and box envelopes -> overflow relaxation -> dynamic programme over pairs of
displacements.  Arithmetic safeguards:

 1. Every Gaussian value phi(m*dy) and every prior weight exp(-x^2/50) is computed with
    Python's `decimal` (prec 50, correctly rounded exp/sqrt, pi hard-coded to 50 digits and
    checked) and converted to float64 with two ulp steps outward: phlo <= phi <= phhi,
    wlo <= w.  numpy's libm exp is NOT used anywhere in the certified path.
 2. Every elementwise +, *, / in the tables is followed by np.nextafter one ulp in the safe
    direction (lower bounds: numerators/products down, denominators up, quotient down).  For
    nonnegative operands round-to-nearest is within half an ulp of the exact result, so one
    ulp outward is a valid bound (also for subnormal results); negative results of a step down
    from 0 are clamped to 0 (exact value is >= 0).
 3. Sums over y-cells (n <= 2^15 nonnegative terms): any-order float summation satisfies
    computed >= exact * (1-u)^(n-1) >= exact * (1 - 2^-38); we multiply by (1 - 2^-30) and step
    down, which is a valid lower bound.
 4. Control charges use k2lo = nextafter(0.04, 0) < 0.04 and directed products.
 5. Dynamic programme: only additions of nonnegative floats and min.  Rounding is monotone,
    so the computed DP equals the min over paths of the computed path sums, and each path sum
    has <= 64 roundings, each fl(a+b) >= (a+b)(1-u).  Hence computed >= exact*(1-2^-53)^64.
    We multiply by (1 - 10^-12) in exact rational arithmetic.
 6. Mesh nodes are the exact float values actually used; trapezoid weights and the cell width
    q_max in (1 + q_max^2/4) are exact rationals; the last node is exactly d/2 = 64 h.
    1/sqrt(2 pi) is replaced by 1/2.506629 (2.506629^2 > 2*3.1415927 > 2 pi).
 All final assembly is exact (fractions.Fraction).

Usage: python3 certify_lower_bound.py [--quick] [--procs N] [--cache FILE]
"""
import sys, time, numpy as np, math
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
from multiprocessing import Pool

INF = np.inf
def dn(x):  # one ulp toward -inf, clamp at 0 (all exact quantities here are >= 0)
    return np.maximum(np.nextafter(x, -INF), 0.0)
def up(x):
    return np.nextafter(x, INF)
def mul_lo(a, b): return dn(np.multiply(a, b))
def mul_hi(a, b): return up(np.multiply(a, b))
def add_hi(a, b): return up(np.add(a, b))
def div_lo(a, b): return dn(np.divide(a, b))
SUMFAC = 1.0 - 2.0 ** -30
def sum_lo(x, axis=None):
    n = x.shape[axis] if axis is not None else x.size
    assert n < 2 ** 15
    return dn(np.multiply(x.sum(axis), SUMFAC))

# ---------------- rigorous Gaussian values ----------------
getcontext().prec = 50
PI50 = Decimal('3.1415926535897932384626433832795028841971693993751')
assert abs(float(PI50) - math.pi) < 1e-15
INV_SQ2PI = 1 / (2 * PI50).sqrt()

def _out(v, n=2):
    f = np.float64(float(v)); lo = hi = f
    for _ in range(n):
        lo = np.nextafter(lo, -INF); hi = np.nextafter(hi, INF)
    return max(lo, 0.0), hi

_PHI_CACHE = {}
def phi_bounds(dy, mmax):
    """phlo[m+mmax] <= phi(m*dy) <= phhi[m+mmax], m = -mmax..mmax (phi even)."""
    key = (float(dy), mmax)
    if key in _PHI_CACHE: return _PHI_CACHE[key]
    D = Decimal(float(dy))           # exact binary value of dy
    lo = np.empty(mmax + 1); hi = np.empty(mmax + 1)
    for m in range(mmax + 1):
        z = D * m
        v = (-(z * z) / 2).exp() * INV_SQ2PI
        lo[m], hi[m] = _out(v)
    LO = np.concatenate([lo[:0:-1], lo]); HI = np.concatenate([hi[:0:-1], hi])
    _PHI_CACHE[key] = (LO, HI)
    return LO, HI

def weights_lo(R, p):
    out = []
    dex = Decimal(float(p.h)) * p.dgrid          # the exact genie spacing d = dgrid * h
    for i in range(-p.n, p.n + 1):
        x = Decimal(float(R)) + i * dex
        out.append(_out((-(x * x) / 50).exp())[0])
    return np.array(out)

class Params:
    def __init__(s, quick=False):
        if quick:
            s.h, s.dgrid, s.M, s.Gc, s.tD, s.n, s.mq = 0.05, 51, 4.5, 2.5, 9.0, 8, 6
            s.rF, s.rD = 10, 4
        else:
            s.h, s.dgrid, s.M, s.Gc, s.tD, s.n, s.mq = 0.02, 128, 4.5, 2.5, 9.0, 8, 17
            s.rF, s.rD = 8, 2
        s.d = s.h * s.dgrid
        s.S = int(round(s.M / s.h)); s.P = int(round(s.Gc / s.h)); s.KD = int(round(s.tD / s.h))
        s.Gmax = s.dgrid + 2 * s.S
        s.dyF, s.dyD = s.h / s.rF, s.h / s.rD
        assert s.dyF * s.rF == s.h and s.dyD * s.rD == s.h   # exact (rF, rD powers of 2 or exact)
        s.Y = 7.0
        assert s.S * s.h >= s.M          # overflow states have |u| > S h >= M: charge k^2 M^2 is a lower bound

# ---------------- tables (rigorous lower bounds) ----------------
def F0_table(a, b, p):
    r, dy = p.rF, p.dyF
    tmax = p.Gmax * p.h
    mlo, mhi = int(-p.Y / dy), int((tmax + p.Y) / dy) + 1
    mmax = max(abs(mlo - r * p.Gmax - 1), mhi + 1) + 1
    PL, _ = phi_bounds(dy, mmax); off = mmax
    m = np.arange(mlo, mhi)
    Amin = mul_lo(a, np.minimum(PL[m + off], PL[m + 1 + off]))
    out = np.zeros(p.Gmax + 1)
    for k in range(1, p.Gmax + 1):
        sh = r * k
        Bmin = mul_lo(b, np.minimum(PL[m - sh + off], PL[m + 1 - sh + off]))
        psi = div_lo(mul_lo(Amin, Bmin), add_hi(Amin, Bmin))
        tl = mul_lo(np.float64(k), p.h)
        out[k] = mul_lo(mul_lo(mul_lo(tl, tl), dy), sum_lo(psi))
    return out

def D_tables(l, a, b, c, p):
    r, dy = p.rD, p.dyD
    mlo, mhi = int(-p.Y / dy), int((p.tD + p.Y) / dy) + 1
    pad = r * (p.KD + p.P + 4)
    mmax = max(abs(mlo - pad), mhi + pad) + 1
    PL, PH = phi_bounds(dy, mmax); off = mmax
    m = np.arange(mlo, mhi)
    def lo(j): return max(j - 1, 0) * r
    def hi(j): return (j + 1) * r
    kk = np.arange(p.KD + 1)
    tlo = np.maximum(kk - 1, 0) * r; thi = (kk + 1) * r
    Bmin = mul_lo(b, np.minimum(PL[m[None, :] - thi[:, None] + off], PL[m[None, :] + 1 - tlo[:, None] + off]))
    e0 = m[None, :] - thi[:, None]; e1 = m[None, :] + 1 - tlo[:, None]
    Bmax = mul_hi(b, np.where((e0 <= 0) & (e1 >= 0), PH[off], np.maximum(PH[e0 + off], PH[e1 + off])))
    Amin = mul_lo(a, np.minimum(PL[m + off], PL[m + 1 + off]))
    Amax = mul_hi(a, np.maximum(PH[m + off], PH[m + 1 + off]))
    tl = mul_lo(np.maximum(kk - 1, 0).astype(np.float64), p.h)
    t2dy = mul_lo(mul_lo(tl, tl), dy)
    DL = np.zeros((p.P + 1, p.KD + 1)); DR = np.zeros((p.KD + 1, p.P + 1))
    BB = mul_lo(Bmin, Bmin); AA = mul_lo(Amin, Amin)
    den2L = add_hi(Amax[None, :], Bmin)
    den2R = add_hi(Amin[None, :], Bmax)
    for j in range(p.P + 1):
        if l > 0:
            A1 = mul_lo(l, np.minimum(PL[m + lo(j) + off], PL[m + 1 + hi(j) + off]))
            num = mul_lo(A1[None, :], BB)
            den = mul_hi(add_hi(add_hi(Amax, A1)[None, :], Bmin), den2L)
            DL[j] = mul_lo(t2dy, sum_lo(div_lo(num, den), axis=1))
        if c > 0:
            B1 = mul_lo(c, np.minimum(PL[m[None, :] - thi[:, None] - hi(j) + off],
                                      PL[m[None, :] + 1 - tlo[:, None] - lo(j) + off]))
            num = mul_lo(B1, AA[None, :])
            den = mul_hi(add_hi(add_hi(Amin[None, :], Bmax), B1), den2R)
            DR[:, j] = mul_lo(t2dy, sum_lo(div_lo(num, den), axis=1))
    return DL, DR

K2LO = np.nextafter(0.04, 0.0)
assert Fr(float(K2LO)) < Fr(4, 100)

def build_tables(w, p):
    nv = len(w)
    F0 = [F0_table(w[i], w[i + 1], p) for i in range(nv - 1)]
    DLs, DRs = [], []
    for i in range(nv - 1):
        l = w[i - 1] if i >= 1 else 0.0
        c = w[i + 2] if i + 2 < nv else 0.0
        DL, DR = D_tables(l, w[i], w[i + 1], c, p)
        DLs.append(DL); DRs.append(DR)
    return F0, DLs, DRs

def dp(w, F0, DLs, DRs, p):
    """DP over states (u_{j-1}, u_j), with precomputed lower-rounded control charges."""
    nv = len(w); S = p.S; NU = 2 * S + 1; OV = NU
    s = np.arange(-S, S + 1)
    sh = mul_lo(np.abs(s).astype(np.float64), p.h)        # |u|, nonnegative (dn clamps at 0)
    ctrl = np.append(mul_lo(K2LO, mul_lo(sh, sh)), mul_lo(K2LO, p.M * p.M))   # 4.5^2 exact
    wc = [mul_lo(w[i], ctrl) for i in range(nv)]
    G = p.dgrid + s[None, :] - s[:, None]
    Gc = np.clip(G, 0, p.Gmax)
    V = np.zeros((NU + 1, NU + 1))
    V[:NU, :NU] = np.where(G >= 0, F0[0][Gc], INF)
    V += wc[0][:, None]
    V += wc[1][None, :]
    for j in range(1, nv - 1):
        Dsum = np.zeros((p.Gmax + 1, p.Gmax + 1))
        Dsum[:p.P + 1, :p.KD + 1] += DLs[j]
        Dsum[:p.KD + 1, :p.P + 1] += DRs[j - 1]
        Vn = np.full((NU + 1, NU + 1), INF)
        f0 = F0[j]
        for b in range(NU):
            base = V[:NU, b]
            ga = Gc[:, b]; gcv = Gc[b, :]
            Mx = base[:, None] + Dsum[np.ix_(ga, gcv)]
            best = np.minimum(Mx.min(0), V[OV, b])
            Vn[b, :NU] = np.where(G[b, :] >= 0, f0[gcv] + best, INF)
            Vn[b, OV] = V[:, b].min()
        Vn[OV, :NU] = V[:, OV].min()
        Vn[OV, OV] = V[:, OV].min()
        V = Vn + wc[j + 1][None, :]
    return float(V.min())

def chain_lower(args):
    R, p = args
    w = weights_lo(R, p)
    F0, DLs, DRs = build_tables(w, p)
    return dp(w, F0, DLs, DRs, p), float(w.sum())

def mesh(p):
    q = p.d / (2 * p.mq)
    R = [j * q for j in range(p.mq)] + [p.d / 2]
    if Fr(R[-1]) != Fr(p.h) * p.dgrid / 2:
        print('WARNING: d != dgrid*h exactly in float (quick mode): run is a sanity check, not a certificate')
    assert all(R[i] < R[i + 1] for i in range(len(R) - 1))
    return R

def main():
    quick = '--quick' in sys.argv
    procs = int(sys.argv[sys.argv.index('--procs') + 1]) if '--procs' in sys.argv else 10
    p = Params(quick)
    t0 = time.time()
    print('params h=%r d=%r M=%g Gc=%g tD=%g n=%d mesh=%d' % (p.h, p.d, p.M, p.Gc, p.tD, p.n, p.mq), flush=True)
    R = mesh(p)
    # exact geometry checks
    xmax = max(abs(Fr(r) + i * Fr(p.h) * p.dgrid) for r in R for i in (-p.n, p.n))
    qmax = max(Fr(R[i + 1]) - Fr(R[i]) for i in range(len(R) - 1))
    assert xmax < 25 and qmax * 25 / 25 <= 1, (xmax, qmax)
    cache = sys.argv[sys.argv.index('--cache') + 1] if '--cache' in sys.argv else None
    done = {}
    if cache:
        import os
        if os.path.exists(cache):
            for line in open(cache):
                j, v, ws = line.split(); done[int(j)] = (float.fromhex(v), float.fromhex(ws))
    todo = [j for j in range(len(R)) if j not in done]
    # warm the phi cache in the parent (forked children inherit it)
    w0 = weights_lo(R[0], p); F0_table(w0[8], w0[9], p); D_tables(w0[7], w0[8], w0[9], w0[10], p)
    with Pool(min(procs, max(1, len(todo)))) as pool:
        for j, out in zip(todo, pool.imap(chain_lower, [(R[j], p) for j in todo])):
            done[j] = out
            print('  done j=%d r=%.6f DP=%.12f (%.0f s)' % (j, R[j], out[0], time.time() - t0), flush=True)
            if cache:
                with open(cache, 'a') as fh:
                    fh.write('%d %s %s\n' % (j, out[0].hex(), out[1].hex()))
    Z = [Fr(done[j][0]) * (1 - Fr(1, 10 ** 12)) for j in range(len(R))]
    Rf = [Fr(r) for r in R]
    wts = [(Rf[min(j + 1, len(R) - 1)] - Rf[max(j - 1, 0)]) / 2 for j in range(len(R))]
    trap = 2 * sum(wt * z for wt, z in zip(wts, Z))          # integral over [-d/2, d/2] (even integrand)
    SQ2PI_UP = Fr(2506629, 10 ** 6)
    assert SQ2PI_UP ** 2 > 2 * Fr(31415927, 10 ** 7)
    lower = trap / (5 * SQ2PI_UP * (1 + qmax * qmax / 4)) - Fr(76, 100) * Fr(p.h) ** 2
    for j in range(len(R)):
        print('r=%.6f  DP_lo=%.12f  sum_w=%.6f' % (R[j], done[j][0], done[j][1]))
    print('qmax = %s' % float(qmax))
    print('rigorous lower bound J*(0.2,5) >= %.8f' % float(lower))
    num, den = lower.numerator, lower.denominator
    # print a short rational certificate value rounded DOWN to 6 decimals
    print('i.e. J*(0.2,5) >= %s' % (Fr(math.floor(lower * 10 ** 6), 10 ** 6)))
    print('time %.1f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
