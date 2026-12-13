#!/usr/bin/env python3
"""Independent referee checks for
attempts/dirty-mac-independent-states/2026-12-13-claude-opus-5-5-noisy-binary-capacity.md

Written from scratch (does not import the attempt's code).  Sections:
  R1  closed form of k*_eps vs numerical upper concave envelope            (Claim 1)
  R2  per-letter lemma on random joint laws; multi-letter bound by
      adversarial hill-climbing over deterministic maps {0,1}^n->{0,1}^n   (Claims 2,3)
  R3  exact Padakandla-Pradhan rate of the test channel V=S+X              (Claim 4 achievability)
  R4  k* < h(q*eps)-h(eps) on a grid                                     (Claim 5)
  R5  eps_0 threshold and the two certificates, 60-digit Decimal logs      (Claim 6)
  R6  F_5 example, 60-digit Decimal logs, plus Lagrangian estimate of F^   (Claim 8)
  R7  F_3 conjecture probe with a different optimizer                      (Claim 9, evidence only)
  R7b rigorous F_3 counterexample to Claim 9 (exact rationals + Decimal logs)
  R8  Gemini-toolkit adversary point: analytic t*(p+2)<1 and numerical
      check that every single perturbation bound is >= U(p)               (Claim 10)
Runtime: about 1-3 minutes.  Seeds fixed.  Floats are used for R1-R4, R7, R8 (evidence);
R5/R6 use exact rationals for the probabilities and Decimal(prec=60) natural logs, whose
rounding error (~1e-58) is negligible against margins >= 0.01 bit.
"""
import itertools, math, random
from decimal import Decimal, getcontext
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize, brentq

getcontext().prec = 60
LN2 = Decimal(2).ln()

def h(x):
    if x <= 0 or x >= 1: return 0.0
    return -x*math.log2(x) - (1-x)*math.log2(1-x)

def H(p):
    p = np.asarray(p, float); p = p[p > 1e-300]
    return float(-(p*np.log2(p)).sum())

def kstar(q, eps):
    qc = 1 - 2**(-h(eps))
    if q <= qc:
        return q*math.log2((1-qc)/qc) if qc > 0 else h(q)
    return h(q) - h(eps)

def kbar(w, eps):
    return kstar(min(w, 1-w), eps)

# ---------------- R1
def uce_numeric(eps, N=20001):
    W = np.linspace(0, 0.5, N)
    f = np.maximum([h(w) - h(eps) for w in W], 0)
    hull = []
    for P in zip(W, f):
        while len(hull) >= 2 and (hull[-1][0]-hull[-2][0])*(P[1]-hull[-2][1]) - (hull[-1][1]-hull[-2][1])*(P[0]-hull[-2][0]) >= 0:
            hull.pop()
        hull.append(P)
    hx, hy = map(np.array, zip(*hull))
    return W, np.interp(W, hx, hy)

mx = 0
for eps in [0.0, 0.001, 0.01, 0.05, 0.1, 0.2, 0.3, 0.45]:
    W, env = uce_numeric(eps)
    mx = max(mx, max(abs(env[i] - kstar(W[i], eps)) for i in range(0, len(W), 50)))
print(f"R1: max |numerical u.c.e. - closed form k*| over 8 eps = {mx:.2e}")

# ---------------- R2
random.seed(7); rng = np.random.default_rng(7)
worst2 = -1
for _ in range(200000):
    eps = random.uniform(0, 0.5)
    P = rng.dirichlet([0.5]*4)  # joint law of (S,X): P[s,x]
    pS1 = P[2] + P[3]; pX1 = P[1] + P[3]
    pT1_noZ = P[1] + P[2]  # S xor X = 1
    pT1 = pT1_noZ*(1-eps) + (1-pT1_noZ)*eps
    worst2 = max(worst2, h(pS1) - h(pT1) - kbar(pX1, eps))
print(f"R2a: per-letter lemma, 2e5 random (law, eps): max excess = {worst2:.2e}")

def excess_map(g, n, eps, Zconv):
    """g: array of length 2^n (ints), X = g(S); T = S xor X xor Z, S uniform."""
    N = 1 << n
    idx = np.arange(N)
    t0 = idx ^ g
    pt0 = np.bincount(t0, minlength=N) / N
    pt = Zconv(pt0)
    w = sum(bin(int(x)).count("1") for x in g) / (N*n)
    return n - H(pt) - n*kbar(w, eps)

def make_zconv(n, eps):
    N = 1 << n
    zl = np.array([eps**bin(z).count("1") * (1-eps)**(n-bin(z).count("1")) for z in range(N)])
    M = np.zeros((N, N))
    for t in range(N):
        for z in range(N):
            M[t ^ z, t] += zl[z]
    return lambda p: M @ p

worst3 = -9; arg = None
for n in [2, 3, 4]:
    N = 1 << n
    for eps in [0.0, 0.02, 0.1, 0.25]:
        Zc = make_zconv(n, eps)
        if n == 2:
            for g in itertools.product(range(N), repeat=N):
                e = excess_map(np.array(g), n, eps, Zc)
                if e > worst3: worst3, arg = e, (n, eps, g)
            continue
        restarts = 60 if n == 3 else 25
        for r in range(restarts):
            # start: random, or "partial identity" folding maps (X = S on a random subset of coordinates)
            if r % 2 == 0:
                g = rng.integers(0, N, N)
            else:
                mask = int(rng.integers(0, N)); g = np.arange(N) & mask
            cur = excess_map(g, n, eps, Zc)
            improved = True
            while improved:
                improved = False
                for s in rng.permutation(N):
                    old = g[s]
                    for v in range(N):
                        if v == old: continue
                        g[s] = v
                        e = excess_map(g, n, eps, Zc)
                        if e > cur + 1e-13:
                            cur, old, improved = e, v, True
                    g[s] = old
            if cur > worst3: worst3, arg = cur, (n, eps, tuple(int(x) for x in g))
print(f"R2b: multi-letter folding bound, n=2 exhaustive, n=3,4 hill-climb: max excess = {worst3:.2e} at n,eps={arg[:2]}")

# ---------------- R3
def pp_rate(q, eps):
    # V_j = S_j xor X_j, X_j ~ Bern(q) indep of S_j, Y = V1 xor V2 xor Z.
    HVgS = h(q)
    joint = {}
    for s1, x1, s2, x2, z in itertools.product([0, 1], repeat=5):
        pr = 0.25*(q if x1 else 1-q)*(q if x2 else 1-q)*(eps if z else 1-eps)
        v = (s1 ^ x1) ^ (s2 ^ x2); y = v ^ z
        joint[(v, y)] = joint.get((v, y), 0) + pr
    py = {y: joint.get((0, y), 0) + joint.get((1, y), 0) for y in (0, 1)}
    HVgY = sum(-p*math.log2(p/py[y]) for (v, y), p in joint.items() if p > 0)
    return HVgS - HVgY
m3 = max(abs(pp_rate(q, e) - (h(q) - h(e))) for q in np.linspace(0.01, 0.5, 50) for e in [0.01, 0.1, 0.3])
print(f"R3: PP rate H(V|S)-H(V1+V2|Y) - [h(q)-h(eps)]: max dev = {m3:.2e}")

# ---------------- R4
m4 = min(h(q*(1-e)+(1-q)*e) - h(e) - kstar(q, e) for e in np.linspace(0.005, 0.495, 60) for q in np.linspace(0.005, 0.495, 60))
print(f"R4: min over grid of [h(q*eps)-h(eps)] - k* = {m4:.3e} (>0 expected)")

# ---------------- R5
def Dlog2(x):  # x Fraction > 0
    return (Decimal(x.numerator).ln() - Decimal(x.denominator).ln()) / LN2
def Dh(x):
    x = Fraction(x)
    return -(Decimal(x.numerator)/Decimal(x.denominator))*Dlog2(x) - (Decimal((1-x).numerator)/Decimal((1-x).denominator))*Dlog2(1-x)
qs = 1 - 1/math.sqrt(2); Cs = 2*math.log2((1-qs)/qs)
eps0 = brentq(lambda e: math.log2((2**(-h(e)))/(1-2**(-h(e)))) - Cs, 1e-6, 0.2)
print(f"R5: q*={qs:.6f}, C*={Cs:.6f}, eps_0={eps0:.6f}, argmax q=1/(1+2^C*)={1/(1+2**Cs):.6f}")
# exact sqrt(2) bounds: C* = 2 log2((1-q*)/q*) = 2 log2(1+sqrt 2)
for e, q in [(Fraction(1, 100), Fraction(1, 10)), (Fraction(1, 50), Fraction(3, 20))]:
    he = Dh(e)
    qc = 1 - (Decimal(2) ** (-he))
    assert Decimal(q.numerator)/Decimal(q.denominator) > qc  # q in the h(q)-h(eps) branch
    k = Dh(q) - he
    sqrt2 = Decimal(2).sqrt()
    C = 2*((1+sqrt2).ln()/LN2)
    B = C*Decimal(q.numerator)/Decimal(q.denominator)  # B(q) = C* q exactly for q <= q*
    print(f"R5: eps={e}, q={q}: k* = {k:.8f}, B = {B:.8f}, gap = {k-B:.6f} bit")

# ---------------- R6
Z5 = [Fraction(1, 2), Fraction(3, 10), Fraction(1, 10), Fraction(1, 20), Fraction(1, 20)]
sig = [Fraction(1992, 10000), Fraction(1728, 10000), Fraction(1728, 10000), Fraction(1728, 10000), Fraction(2824, 10000)]
g = [0, 4, 4, 4, 4]
assert sum(sig) == 1 and sum(Z5) == 1
def DH(p):
    return sum(-(Decimal(x.numerator)/Decimal(x.denominator))*Dlog2(x) for x in p if x > 0)
G = [Fraction(0)]*5
for s in range(5): G[g[s]] += sig[s]
GZ = [sum(G[a]*Z5[(b-a) % 5] for a in range(5)) for b in range(5)]
cost = sum(sig[s] for s in range(5) if (g[s]-s) % 5 != 0)
val = DH(sig) - DH(GZ)
HZ = DH(Z5)
wc = 1 - Decimal(2)**(-HZ)
c = Decimal(cost.numerator)/Decimal(cost.denominator)
def phi(w): return -w*(w.ln()/LN2) - (1-w)*((1-w).ln()/LN2) + 2*w
def dphi(w): return ((1-w)/w).ln()/LN2 + 2
K = c*dphi(wc) if c <= wc else phi(c) - HZ
print(f"R6: F_5 cost={cost} ({float(cost)}), H(Z)={HZ:.8f}, w_c={wc:.8f}, value={val:.8f}, K(c)={K:.8f}, excess={val-K:.6f} bit")

# Lagrangian upper estimate of F^(c): min_lam [lam c + max_{g,sigma} (H(sigma)-H(g(S0)+Z) - lam cost)]
Zf = np.array([float(z) for z in Z5])
Zmat5 = np.array([[Zf[(b-a) % 5] for a in range(5)] for b in range(5)])
maps5 = [m for m in itertools.product(range(5), repeat=5) if len(set(m)) < 5]
def inner(lam, starts=2):
    best = -1e9
    for gm in maps5:
        gm = np.array(gm); moving = ((gm - np.arange(5)) % 5 != 0)
        def f(x):
            s = np.exp(np.clip(x, -40, 40)); s /= s.sum()
            Gm = np.bincount(gm, weights=s, minlength=5)
            gz = Zmat5 @ Gm
            return -(H(s) - H(gz) - lam*s[moving].sum())
        for _ in range(starts):
            r = minimize(f, rng.normal(size=5), method="Nelder-Mead", options={"xatol": 1e-9, "fatol": 1e-12, "maxiter": 3000})
            best = max(best, -r.fun)
    return best
# only maps with image size 1..4 can be non-bijective; bijections give <=0 but keep all for safety
lams = [0.66, 0.72]
ub = min(l*float(cost) + inner(l, 1) for l in lams)
print(f"R6: Lagrangian (float, local optimizer) estimate F^(0.5184) <= ~{ub:.5f} (attempt: ~0.3790)")

# ---------------- R7
def K_env(pr, Z, w):
    HZ = H(Z); wc = 1 - 2**(-HZ)
    if wc <= 0: return h(w) + w*math.log2(pr-1)
    phi_ = lambda u: h(u) + u*math.log2(pr-1)
    if w <= wc: return w*(math.log2((1-wc)/wc) + math.log2(pr-1))
    return phi_(min(w, (pr-1)/pr)) - HZ
pr = 3
maps3 = [np.array(m) for m in itertools.product(range(3), repeat=3) if len(set(m)) == 2]
worst7 = -9; arg7 = None
laws = [rng.dirichlet([a]*3) for a in [0.3, 0.6, 1.0, 3.0] for _ in range(25)]
laws += [np.array([1-2*d, d, d]) for d in [0.01, 0.05, 0.1, 0.2, 0.3]] + [np.array([1-d, d, 0.0]) for d in [0.05, 0.2, 0.4]]
for Z in laws:
    for gm in maps3:
        moving = (gm != np.arange(3))
        def f(x):
            s = np.exp(np.clip(x, -40, 40)); s /= s.sum()
            Gm = np.bincount(gm, weights=s, minlength=3)
            gz = np.array([sum(Gm[a]*Z[(b-a) % 3] for a in range(3)) for b in range(3)])
            return -(H(s) - H(gz) - K_env(3, Z, s[moving].sum()))
        for _ in range(4):
            r = minimize(f, rng.normal(size=3)*3, method="Powell", options={"xtol": 1e-10, "ftol": 1e-13, "maxiter": 4000})
            if -r.fun > worst7: worst7, arg7 = -r.fun, (np.round(Z, 4).tolist(), gm.tolist())
print(f"R7: F_3 partial-fold probe ({len(laws)} noise laws, all 18 partial maps): max excess = {worst7:.4e} at {arg7}")

# ---------------- R8
def tstar(p):
    return brentq(lambda t: (3*t-1) + 2*p*t*(1-t)*(1-2*t), 1e-12, 1/3)
def U(p):
    r = minimize(lambda t: 0.5*math.log((1+p*(1-t[0])**2)*(1+2*p*t[0]**2)), [0.2], bounds=[(0, 1)])
    return r.fun
worst8 = 1e9; worst_bessel = -1e9
for p in np.geomspace(0.01, 200, 80):
    t = tstar(p); sp = math.sqrt(p)
    worst_bessel = max(worst_bessel, t*(p+2) - 1)
    # single-point bound with score term, E_k = -t p:  c(u_i^2) + 1/2 ln(1+||u-x||^2 - 2 t sqrt(p) sum(u_k - sqrt p))
    def B(u):
        a = u - sp
        inside = 1 + (a**2).sum() - 2*t*sp*a.sum()
        return 0.5*math.log(1 + min(u[0]**2, u[1]**2)) + 0.5*math.log(inside)
    best = min(minimize(lambda u: B(np.array(u)), rng.normal(size=2)*2*sp + sp, method="Nelder-Mead",
                        options={"xatol": 1e-10, "fatol": 1e-13}).fun for _ in range(6))
    worst8 = min(worst8, best - U(p))
print(f"R8: max t*(p+2)-1 over p in [0.01,200] = {worst_bessel:.4f} (<0 expected); "
      f"min over p of [min_u single-point bound - U(p)] = {worst8:.2e} (>= -1e-9 expected)")
# analytic: f(1/(p+2)) = (p^3 - p^2 + 4)/(p+2)^3 > 0 for p>0
for p in [0.3, 1.0, 2.0, 7.0]:
    t = 1/(p+2); f = (3*t-1) + 2*p*t*(1-t)*(1-2*t)
    assert abs(f - (p**3 - p**2 + 4)/(p+2)**3) < 1e-12
print("R8: identity f(1/(p+2)) = (p^3-p^2+4)/(p+2)^3 checked")

# ---------------- R7b: rigorous F_3 counterexample to the attempt's Claim 9 (conjectural)
# Z = (1/200, 0, 199/200) on F_3, map g = (0,1,0) (X = g(S0)-S0 is nonzero only at S0 = 2),
# sigma = (8565, 1298, 137)/10000.  Exact rationals, Decimal(prec=60) logs.
Z3 = [Fraction(1, 200), Fraction(0), Fraction(199, 200)]
sig3 = [Fraction(8565, 10000), Fraction(1298, 10000), Fraction(137, 10000)]
g3 = [0, 1, 0]
G3 = [Fraction(0)]*3
for s in range(3): G3[g3[s]] += sig3[s]
GZ3 = [sum(G3[a]*Z3[(b-a) % 3] for a in range(3)) for b in range(3)]
cost3 = sum(sig3[s] for s in range(3) if (g3[s]-s) % 3 != 0)
val3 = DH(sig3) - DH(GZ3)
HZ3 = DH(Z3)
wc3 = 1 - Decimal(2)**(-HZ3)
c3 = Decimal(cost3.numerator)/Decimal(cost3.denominator)
phi3 = lambda w: -w*(w.ln()/LN2) - (1-w)*((1-w).ln()/LN2) + w   # h(w) + w log2(p-1), p = 3
dphi3 = lambda w: ((1-w)/w).ln()/LN2 + 1
K3 = c3*dphi3(wc3) if c3 <= wc3 else phi3(c3) - HZ3
# K3 is the exact value of the concave envelope at c3 (tangent line through the origin, slope phi'(w_c)).
assert val3 - K3 > Decimal("0.002")
print(f"R7b: F_3 certificate: cost={cost3}, H(Z)={HZ3:.10f}, w_c={wc3:.10f}, "
      f"H(sigma)-H(g(S0)+Z)={val3:.10f} > K(c)={K3:.10f}; excess={val3-K3:.6f} bit  => Claim 9 is FALSE")
print("REFEREE CHECKS DONE")
