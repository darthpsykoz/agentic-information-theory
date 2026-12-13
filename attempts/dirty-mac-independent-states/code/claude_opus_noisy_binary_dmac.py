#!/usr/bin/env python3
"""Reproducible checks for attempts/dirty-mac-independent-states/2026-12-13-claude-opus-5-5-noisy-binary-capacity.md

Sections
  A. Closed form of k*_eps (tangent point q_c = 1 - 2^{-h(eps)}): float sanity check.
  B. Per-letter lemma  H(S)-H(S^X^Z) <= kbar(P[X=1])  over a grid of all joint laws of (S,X).
     (Sanity check only; the lemma is proved analytically in the attempt file.)
  C. Multi-letter lemma  n - H(S^g(S)^Z) <= n*kbar(E w(g(S))/n):
     exhaustive over all 256 maps g for n=2, random maps for n=3,4.  (Sanity check only.)
  D. Rigorous rational-interval certificates (Fractions + atanh series with tail bound):
     D1. strict suboptimality of the best known single-letter region for the noisy binary
         doubly dirty MAC at (eps,q) = (1/100, 1/10) and (1/50, 3/20);
     D2. the F_5 partial-fold example: single-user folding functional exceeds the full-fold
         (linear-code) envelope K at cost c ~ 0.518 for Z = (1/2,3/10,1/10,1/20,1/20).
  E. Gaussian audit numbers (gap curves of earlier attempts, PZEK low-SNR slope,
     feasibility of the dual adversary point for the score constraints).

Standard library + numpy/scipy only.  Runtime: well under one minute.
"""
from fractions import Fraction as F
import itertools, math, random

import numpy as np
from scipy.optimize import brentq, minimize_scalar

LOG2 = math.log(2)


def h(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -(x * math.log2(x) + (1 - x) * math.log2(1 - x))


def kstar(q, e):
    """u.c.e. of [h(q)-h(e)]^+ on [0,1/2]; symmetric extension kbar on [0,1]."""
    q = min(q, 1 - q)
    qc = 1 - 2 ** (-h(e))
    if q <= qc:
        return q * math.log2((1 - qc) / qc)
    return h(q) - h(e)


# ---------------------------------------------------------------- A
for e in [1e-3, 0.01, 0.05, 0.11, 0.2, 0.3, 0.45]:
    qc = 1 - 2 ** (-h(e))
    assert e < qc < 0.5
    # tangency: h(qc)-h(e) = qc*h'(qc)
    assert abs((h(qc) - h(e)) - qc * math.log2((1 - qc) / qc)) < 1e-12
    # envelope dominates and is concave on a grid
    Q = np.linspace(0, 0.5, 2001)
    K = np.array([kstar(q, e) for q in Q])
    assert np.all(K >= np.array([h(q) - h(e) for q in Q]) - 1e-12)
    assert np.all(np.diff(K, 2) <= 1e-12)
print("A ok: tangent point q_c = 1-2^{-h(eps)} and envelope shape verified")

# ---------------------------------------------------------------- B
def Hb(ps):
    return -sum(p * math.log2(p) for p in ps if p > 1e-300)

worst = -1.0
grid = np.linspace(0, 1, 41)
for e in [0.001, 0.03, 0.11, 0.25, 0.4]:
    for a, b, c in itertools.product(grid, grid, grid):  # p(0,0),p(0,1),p(1,0)
        d = 1 - a - b - c
        if d < -1e-12:
            continue
        d = max(d, 0.0)
        sig = c + d                # P[S=1]
        w = b + d                  # P[X=1]
        v = b + c                  # P[S xor X = 1]
        t = v * (1 - e) + (1 - v) * e
        val = h(sig) - h(t) - kstar(w, e)
        worst = max(worst, val)
assert worst <= 1e-12, worst
print("B ok: per-letter lemma holds on grid, max excess = %.3e" % worst)

# ---------------------------------------------------------------- C
def multi_letter_excess(n, g, e):
    N = 1 << n
    # law of V = S xor g(S), S uniform
    pv = np.zeros(N)
    wt = 0.0
    for s in range(N):
        x = g[s]
        pv[s ^ x] += 1.0 / N
        wt += bin(x).count("1") / N
    # T = V xor Z, Z iid Bern(e)
    pz = np.array([e ** bin(z).count("1") * (1 - e) ** (n - bin(z).count("1")) for z in range(N)])
    pt = np.zeros(N)
    for v in range(N):
        if pv[v] > 0:
            for z in range(N):
                pt[v ^ z] += pv[v] * pz[z]
    HT = -sum(p * math.log2(p) for p in pt if p > 0)
    return (n - HT) / n - kstar(wt / n, e), (n - HT) / n


random.seed(7)
worstC = -1.0
for e in [0.01, 0.05, 0.11, 0.3]:
    for g in itertools.product(range(4), repeat=4):        # all 256 maps, n=2
        worstC = max(worstC, multi_letter_excess(2, g, e)[0])
    for n, trials in [(3, 4000), (4, 1500)]:
        N = 1 << n
        for _ in range(trials):
            # random maps biased towards low weight / folding structure
            mode = random.random()
            if mode < 0.3:
                g = [random.randrange(N) for _ in range(N)]
            elif mode < 0.6:   # fold onto a random small set of "codewords"
                cw = random.sample(range(N), random.randint(1, N // 2))
                g = [s ^ min(cw, key=lambda c: bin(s ^ c).count("1") + random.random() * 0.1) for s in range(N)]
            else:
                g = [random.choice([0, s, s & random.randrange(N)]) for s in range(N)]
            worstC = max(worstC, multi_letter_excess(n, g, e)[0])
assert worstC <= 1e-12, worstC
print("C ok: multi-letter folding bound holds (n=2 exhaustive, n=3,4 random); max excess = %.3e" % worstC)

# ---------------------------------------------------------------- D  rigorous rational intervals
TERMS = 60


def ln_bounds(x):
    """Rigorous rational bounds lo <= ln(x) <= hi for rational x > 0."""
    x = F(x)
    assert x > 0
    if x == 1:
        return F(0), F(0)
    if x < 1:
        lo, hi = ln_bounds(1 / x)
        return -hi, -lo
    u = (x - 1) / (x + 1)          # 0 < u < 1, ln x = 2 atanh u
    s, up, u2 = F(0), u, u * u
    for k in range(TERMS):
        s += up / (2 * k + 1)
        up *= u2
    lo = 2 * s
    hi = lo + 2 * up / ((2 * TERMS + 1) * (1 - u2))
    return lo, hi


LN2_LO, LN2_HI = ln_bounds(2)


def log2_bounds(x):
    lo, hi = ln_bounds(x)
    return (lo / LN2_HI if lo >= 0 else lo / LN2_LO), (hi / LN2_LO if hi >= 0 else hi / LN2_HI)


def H_bounds(ps):
    """Rigorous bounds on Shannon entropy (bits) of a rational pmf."""
    lo = hi = F(0)
    for p in ps:
        p = F(p)
        if p == 0:
            continue
        l2lo, l2hi = log2_bounds(p)    # both <= 0
        lo += -p * l2hi
        hi += -p * l2lo
    return lo, hi


def hb_bounds(x):
    return H_bounds([x, 1 - x])


def line_majorant_slope(wt, extra_log):
    """Rational s >= phi'(wt) where phi(w)=h(w)+w*extra_log (extra_log = log2(p-1)).

    For any rational wt with -log2(1-wt) <= (threshold), the line s*w majorizes phi(w)-threshold
    on [0,1] (concavity + tangent identity phi - w phi' = -log2(1-w))."""
    l_lo, l_hi = log2_bounds((1 - F(wt)) / F(wt))
    return l_hi + extra_log


# D1: binary.  B(q) = u.c.e.[2h(q)-1]^+ <= s*q whenever s >= 2 h'(wt), wt <= 1-2^{-1/2}.
wt = F(29, 100)
assert 2 * wt * wt - 4 * wt + 1 > 0          # (1-wt)^2 > 1/2  <=>  wt < 1-1/sqrt(2)
l_lo, l_hi = log2_bounds((1 - wt) / wt)
sB = 2 * l_hi
for (e, q) in [(F(1, 100), F(1, 10)), (F(1, 50), F(3, 20))]:
    kq_lo = hb_bounds(q)[0] - hb_bounds(e)[1]     # k*(q) >= h(q)-h(e)
    B_hi = sB * q
    assert kq_lo > B_hi, (e, q)
    print("D1 ok: eps=%s q=%s : k*(q) >= %.6f > %.6f >= single-letter sum bound (gap >= %.4f bit)"
          % (e, q, float(kq_lo), float(B_hi), float(kq_lo - B_hi)))

# D2: F_5 partial fold.  g = (0,4,4,4,4); value = H(sigma) - H(g(S)+Z); cost = P[S in {1,2,3}].
Z5 = [F(1, 2), F(3, 10), F(1, 10), F(1, 20), F(1, 20)]
sig = [F(1992, 10000), F(1728, 10000), F(1728, 10000), F(1728, 10000), None]
sig[4] = 1 - sum(sig[:4])
g = [0, 4, 4, 4, 4]
G = [F(0)] * 5
for a in range(5):
    G[g[a]] += sig[a]
GZ = [sum(G[a] * Z5[(b - a) % 5] for a in range(5)) for b in range(5)]
cost = sum(sig[a] for a in range(5) if g[a] != a)
val_lo = H_bounds(sig)[0] - H_bounds(GZ)[1]
HZ_lo, HZ_hi = H_bounds(Z5)
# choose wt rational with -log2(1-wt) <= H(Z)_lo, i.e. wt <= 1-2^{-H(Z)}; check via log bounds
wt5 = F(7095, 10000)
assert -log2_bounds(1 - wt5)[0] <= HZ_lo        # rigorous: -log2(1-wt5) <= H(Z), i.e. wt5 <= w_c
s5 = line_majorant_slope(wt5, log2_bounds(4)[1])
K_hi = s5 * cost
assert val_lo > K_hi
print("D2 ok: F_5 partial fold value >= %.6f > %.6f >= K(cost) at cost %.4f (excess >= %.4f bit)"
      % (float(val_lo), float(K_hi), float(cost), float(val_lo - K_hi)))

# ---------------------------------------------------------------- E  Gaussian audit (floats)
f = lambda x: 0.5 * np.log(x + 0.5)
ps = brentq(lambda x: f(x) / x - 0.5 / (x + 0.5), 1, 3)
m = f(ps) / ps
L = lambda p: m * p if p <= ps else f(p)
U = lambda p: minimize_scalar(lambda t: 0.5 * np.log((1 + p * (1 - t) ** 2) * (1 + 2 * p * t * t)),
                              bounds=(0, 1), method='bounded', options={'xatol': 1e-12}).fun
Cx = lambda p: minimize_scalar(lambda t: 0.5 * np.log(1 + p * (1 - t) ** 2) + p * t * t,
                               bounds=(0, 1), method='bounded', options={'xatol': 1e-12}).fun
P = np.linspace(0.01, 10, 4000)
for name, fn in [("single-user c(p)", lambda p: 0.5 * np.log(1 + p)), ("codex", Cx), ("gemini U(p)", U)]:
    gaps = np.array([fn(p) - L(p) for p in P]) / LOG2
    k = gaps.argmax()
    print("E: max gap to lattice envelope, %-17s %.5f bit at p=%.4f" % (name, gaps[k], P[k]))
print("E: lattice tangent SNR* = %.4f; inner low-SNR slope = %.4f bit/unit SNR (PZEK arXiv v1 states 0.425);"
      " 0.5*log2(1+SNR*)/SNR* = %.4f" % (ps, 0.5 * math.log2(ps + 0.5) / ps, 0.5 * math.log2(1 + ps) / ps))
for p in [0.01, 0.1, 0.5, 1.0, 1.0785, 2, 5, 10, 100]:
    t = brentq(lambda t: (3 * t - 1) + 2 * p * t * (1 - t) * (1 - 2 * t), 1e-12, 1 / 3)
    j, E = t * p, -t * p
    assert j * j + 2 * E * E / p <= j and 0 <= j <= 1
print("E ok: dual adversary point (j,E1,E2)=(t*p,-t*p,-t*p) satisfies three-vector Bessel at all tested p")
print("ALL CHECKS PASSED")
