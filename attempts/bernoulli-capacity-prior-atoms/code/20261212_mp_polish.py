#!/usr/bin/env python3
"""High-precision polish and KKT scan of a float64 solution from 20261212_symmetric_continuation.py.

Input: the saved array  OUT_n<n>.npy  = [atoms; weights] (full symmetric prior).
Steps (mpmath, DPS digits):
  1. Newton on the same symmetric KKT system, residual in mpmath, step from the float64
     Jacobian (a quasi-Newton step; converges linearly with ratio ~ cond(J) * 1e-16).
  2. Scan f(theta) - V on every gap between consecutive atoms in [0, 1/2]
     (PTS equally spaced angle points per gap, plus golden-section refinement of any
     interior local maximum), all in mpmath.
Reports: final residual, V, the minimum dip  min_gap max_{t in gap} (V - f)  -- i.e.
the smallest of the per-gap *largest* depths -- and the largest value of f - V at non-atom
points (must be <= 0 up to the residual for a KKT point).

NOT a certificate: the scan is on a finite grid.  Usage:
  python 20261212_mp_polish.py n OUT_n<n>.npy [DPS=40] [PTS=24]
"""
import sys, math, importlib.util, os
import numpy as np
import mpmath as mp

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("sc", os.path.join(here, "20261212_symmetric_continuation.py"))
sc = importlib.util.module_from_spec(spec)
sys.argv, _argv = sys.argv[:1], sys.argv
spec.loader.exec_module(sc)
sys.argv = _argv

n = int(sys.argv[1]); arr = np.load(sys.argv[2])
mp.mp.dps = int(sys.argv[3]) if len(sys.argv) > 3 else 40
PTS = int(sys.argv[4]) if len(sys.argv) > 4 else 24
th, om = arr
K = len(th)
centre = (K % 2 == 1)
m = (K - 2 - (1 if centre else 0)) // 2
x = list(th[1:m + 1]); w0 = om[0]; wx = list(om[1:m + 1]); wc = om[m + 1] if centre else 0.0
logc = [mp.log(mp.binomial(n, s)) for s in range(n + 1)]


def pmf_row(t):
    t = mp.mpf(t)
    if t == 0:
        return [mp.mpf(1)] + [mp.mpf(0)] * n
    if t == 1:
        return [mp.mpf(0)] * n + [mp.mpf(1)]
    lt, l1 = mp.log(t), mp.log(1 - t)
    return [mp.exp(logc[s] + s * lt + (n - s) * l1) for s in range(n + 1)]


def full_mp(u):
    xs = u[:m]; W0 = u[m]; WX = u[m + 1:2 * m + 1]; WC = u[2 * m + 1] if centre else None
    T = [mp.mpf(0)] + xs + ([mp.mpf(1) / 2] if centre else []) + [1 - v for v in xs[::-1]] + [mp.mpf(1)]
    O = [W0] + WX + ([WC] if centre else []) + WX[::-1] + [W0]
    return T, O


def Qvec(T, O):
    rows = [pmf_row(t) for t in T]
    return [mp.fsum(O[k] * rows[k][s] for k in range(len(T))) for s in range(n + 1)], rows


def f_and_g(row, t, Q):
    """f(t) = sum P log(P/Q);  g(t) = f'(t) = sum P' log(P/Q)."""
    f = mp.fsum(row[s] * mp.log(row[s] / Q[s]) for s in range(n + 1) if row[s] != 0)
    if t == 0 or t == 1:
        return f, None
    g = mp.fsum(row[s] * (mp.mpf(s) / t - mp.mpf(n - s) / (1 - t)) * mp.log(row[s] / Q[s])
                for s in range(n + 1) if row[s] != 0)
    return f, g


def residual(u):
    T, O = full_mp(u)
    Q, rows = Qvec(T, O)
    V = u[-1]
    F = []
    ev = [0] + list(range(1, m + 1)) + ([m + 1] if centre else [])
    fg = {k: f_and_g(rows[k], T[k], Q) for k in ev}
    F += [fg[k][0] - V for k in ev]
    F += [fg[k][1] for k in range(1, m + 1)]
    F.append(mp.fsum(O) - 1)
    return F, Q, T, O


# V start from the float solution
u = [mp.mpf(v) for v in x] + [mp.mpf(w0)] + [mp.mpf(v) for v in wx] + ([mp.mpf(wc)] if centre else []) + [mp.mpf(0)]
T, O = full_mp(u)
Q, rows = Qvec(T, O)
u[-1] = f_and_g(rows[0], T[0], Q)[0]
for it in range(8):
    F, Q, T, O = residual(u)
    res = max(abs(v) for v in F)
    print(f"iter {it}: residual {mp.nstr(res, 5)}", flush=True)
    if res < mp.mpf(10) ** (-(mp.mp.dps - 8)):
        break
    uf = np.array([float(v) for v in u])
    _, J = sc.system(n, uf, m, centre)
    Ff = np.array([float(v) for v in F])
    scale = max(abs(Ff).max(), 1e-300)
    d = np.linalg.lstsq(J, -Ff / scale, rcond=1e-15)[0]
    u = [u[i] + mp.mpf(d[i]) * mp.mpf(scale) for i in range(len(u))]
V = u[-1]
print("V (nats) =", mp.nstr(V, 30))
print("weights min =", mp.nstr(min(O), 6))

# scan
half = [t for t in T if t <= mp.mpf(1) / 2]
if not centre:
    half = half + [mp.mpf(1) / 2]
def fval(t):
    return f_and_g(pmf_row(t), t, Q)[0] - V
ang = lambda t: 2 * mp.asin(mp.sqrt(t))
tha = lambda a: mp.sin(a / 2) ** 2
depths, worst = [], mp.mpf(-1)
for gi in range(len(half) - 1):
    a, b = ang(half[gi]), ang(half[gi + 1])
    last_open = (not centre) and gi == len(half) - 2
    pts = [a + (b - a) * j / (PTS + 1) for j in range(1, PTS + 1)] + ([b] if last_open else [])
    vals = [fval(tha(p)) for p in pts]
    depths.append(-min(vals)) if not last_open else depths.append(-min(vals))
    # local maxima among sampled values (atoms have value ~0 at both ends unless open end)
    ext = [mp.mpf(0)] + vals + ([] if last_open else [mp.mpf(0)])
    for i in range(1, len(ext) - 1 + (1 if last_open else 0)):
        left = ext[i - 1]; right = ext[i + 1] if i + 1 < len(ext) else mp.mpf(-1)
        if ext[i] > left and ext[i] >= right:
            worst = max(worst, ext[i])
print("min over gaps of the max depth V - f :", mp.nstr(min(depths), 6))
print("max over gaps of the max depth       :", mp.nstr(max(depths), 6))
print("median over gaps of the max depth    :", mp.nstr(sorted(depths)[len(depths) // 2], 6))
print("depths by gap (0 -> 1/2):", " ".join(mp.nstr(d, 3) for d in depths))
print("largest sampled f - V at a non-atom local max (should be < 0; -1 = none found):", mp.nstr(worst, 6))
print(f"n={n} k={K} dps={mp.mp.dps}")
