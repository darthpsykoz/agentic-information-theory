"""Referee checks (2026-12-13) for
attempts/gaussian-z-interference-channel/2026-12-12-claude-opus-5-5-sato-window-gaussian-user2-slice.md

Written independently of zic_slice_and_window.py / zic_bsato_bruteforce.py (no imports from them).
Channel Y1 = X1 + Z1, Y2 = X2 + a X1 + Z2, g = a^2 in (0,1); weights R1 + lam*R2 (lam = 1/mu); nats.

Sections
 (R1) Claim 1: Sato/Kramer tau-bound is maximised at tau = P1 iff lam <= k (exact sign test + numeric).
 (R2) Claim 2: lam2 from Gohari-Nair-Ng ISIT'21 Thm 1 (N1=1, N2=(1-g)/g, power P2/g), exact rationals.
 (R3) Claim 4: (i) exact-rational check of the converse-map identities; (ii) 10^5 random feasible
      (x,y) points land in P_alpha; (iii) three-point program max (differential evolution),
      achievable profile max N(t)=min(m(p+t),P1+t), and S_SupGS by vertex enumeration agree;
      (iv) n=1 non-Gaussian X1 (PAM / Gaussian mixtures) never beats S_SupGS;
      (v) Hermite consistency: with X2 Gaussian (c3=0), the Nair-Zhao second-order coefficient is
      never an improvement at the Gaussian optimum alpha*(lam)  (necessary for Claim 4).
 (R4) Claim 5(a)(b): second differences of S_SupGS in P1; corner slopes of S_SupGS.
 (R5) Window table (Details Sec. 3) recomputed.
 (R6) beta_Sato(HK-GS) = min(T1, beta*) (ITA'17 Thm 5) by tangency test with local optimisation
      at beta = formula*(1 -/+ 2e-3).
 (R7) Claim 7: k^3 > min(T1, beta*) on the stated grid, on 2*10^5 log-uniform random points in a
      wider box, and the g -> 1 first-order expansion.
Run: python3 referee_zic_checks.py   (about 3-6 minutes on a laptop)
"""
import math
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import brentq, minimize, minimize_scalar, differential_evolution
from scipy.integrate import quad

C = lambda x: 0.5 * math.log1p(x)


# ---------------------------------------------------------------- S_SupGS (independent)
def polytope_max(lam, r1, r2, sm):
    """max R1 + lam R2 over {0<=R1<=r1, 0<=R2<=r2, R1+R2<=sm} by vertex enumeration."""
    V = [(0.0, 0.0), (min(r1, sm), 0.0), (0.0, min(r2, sm))]
    if 0 <= sm - r1 <= r2: V.append((r1, sm - r1))
    if 0 <= sm - r2 <= r1: V.append((sm - r2, r2))
    if r1 + r2 <= sm: V.append((r1, r2))
    return max(u + lam * v for u, v in V)


def sup_alpha(lam, al, P1, P2, g):
    p = al * P1
    return polytope_max(lam, C(P1), C(P2 / (1 + g * p)),
                        C(p) + C((P2 + g * (P1 - p)) / (1 + g * p)))


def S_supgs(lam, P1, P2, g, ngrid=4001):
    al = np.linspace(0, 1, ngrid)
    v = [sup_alpha(lam, a, P1, P2, g) for a in al]
    i = int(np.argmax(v)); best = v[i]
    lo, hi = al[max(i - 1, 0)], al[min(i + 1, ngrid - 1)]
    if hi > lo:
        r = minimize_scalar(lambda a: -sup_alpha(lam, a, P1, P2, g), bounds=(lo, hi),
                            method='bounded', options={'xatol': 1e-14})
        best = max(best, -r.fun)
    return best


# ---------------------------------------------------------------- corner quantities
def corners(P1, P2, g):
    k = (1 + g * P1) / (g * (1 + P1))
    S = 1 + g * P1 + P2
    T1 = k * (1 - g + P2) / P2
    x = P2 / (1 + g * P1)
    A = math.log1p(x) - (1 - g) * P2 / ((1 + g * P1) * S)
    c = g * P2 * (1 + P1) / ((1 + g * P1) * S)
    # psi(b) = b*A + log(1 - c*b); psi(0)=0, psi'(0) = A - c = log(1+x) - x/(1+x) > 0, psi concave.
    # Solve in u = log(1 - c*b) in (-inf, 0):  Psi(u) = (1 - e^u) A/c + u  (robust near b -> 1/c).
    AmC = math.log1p(x) - x / (1 + x)
    Psi = lambda u: -math.expm1(u) * A / c + u
    u_hi = -0.5 * AmC / A
    while Psi(u_hi) <= 0: u_hi *= 0.5
    u_lo = -(A / c) - 1.0
    u = brentq(Psi, u_lo, u_hi, xtol=1e-300, rtol=1e-15, maxiter=1000)
    bstar = -math.expm1(u) / c
    lam0 = 1 + max((-math.log(g) - (1 - g) / S) / (math.log1p(P2) - P2 / (1 + P2)),
                   (1 - g) * (1 + P2) / (g * P2))
    if g < 0.5:
        q = 4 * g * (1 - g) * P2
        lam1 = 1 + (1 + P2) * (1 - g) / (g * P2) * (1 + math.sqrt(1 + q)) ** 2 / q
    else:
        lam1 = 1 + (1 + P2) * (1 - g) / (g * P2) * (1 + math.sqrt(1 + P2)) ** 2 / P2
    lam2 = 1 + (1 + P2) * (1 - g) / (g * P2) * (1 + math.sqrt(1 + P2)) ** 2 / P2
    return dict(k=k, T1=T1, bstar=bstar, bS=min(T1, bstar), lam0=lam0, lam1=lam1, lam2=lam2,
                costaSup=(P2 + 1 - g) / (g * P2))


def section(t):
    print('\n' + '=' * 8 + ' ' + t)


rng = np.random.default_rng(20261213)

# ================================================================ R1
section('R1  Claim 1 (Sato support for lam <= k)')
# phi(tau) = 0.5[log(1+tau) - lam log(1+g tau)]; phi'(tau) has the sign of (1+g tau) - lam g (1+tau).
# (1+g tau)/(g(1+tau)) is decreasing in tau (g<1) with value k at tau=P1, so phi' >= 0 on [0,P1]
# iff lam <= k.  Numeric confirmation on a dense tau grid:
bad = 0
for _ in range(2000):
    P1 = float(np.exp(rng.uniform(np.log(1e-3), np.log(1e4)))); g = float(rng.uniform(1e-3, 1 - 1e-3))
    k = (1 + g * P1) / (g * (1 + P1)); tau = np.linspace(0, P1, 20001)
    lam = k * (1 - 1e-9)
    phi = 0.5 * (np.log1p(tau) - lam * np.log1p(g * tau))
    bad += int(np.argmax(phi) != len(tau) - 1 and phi.max() - phi[-1] > 1e-13)
    lam = k * (1 + 1e-6)
    dphi = 0.5 * (1 / (1 + P1) - lam * g / (1 + g * P1))
    bad += int(not dphi < 0)
print('  sign-test mismatches over 2000 random (P1,P2,g):', bad)

# ================================================================ R2
section('R2  Claim 2 (lam2 from GNN21 Thm 1)')
mx = 0.0
for _ in range(2000):
    P2 = float(np.exp(rng.uniform(np.log(1e-3), np.log(1e4)))); g = float(rng.uniform(1e-3, 1 - 1e-3))
    N1, N2, pw = 1.0, (1 - g) / g, P2 / g
    mu1 = (N2 / N1) / (1 - math.sqrt((N1 + N2) / (pw + N1 + N2))) ** 2
    lam2 = 1 + (1 + P2) * (1 - g) / (g * P2) * (1 + math.sqrt(1 + P2)) ** 2 / P2
    mx = max(mx, abs((1 + mu1) - lam2) / lam2)
print('  max rel. diff (1+mu1) vs printed lam2:', mx)
# mu1 is decreasing in the power E||X2||^2/n, so codes using less power need the noise-padding
# step written in the attempt (adding independent Gaussian noise to X2 raises only h(Y2)).
P2, g = 1.0, 0.5
f = lambda pw: ((1 - g) / g) / (1 - math.sqrt((1 / g) / (pw + 1 / g))) ** 2
print('  mu1 at power 0.5*P2/g, P2/g:', f(0.5 * P2 / g), f(P2 / g), '(decreasing in power)')

# ================================================================ R3
section('R3(i) Claim 4 converse-map identities, exact rationals')
fails = 0
for _ in range(500):
    g = Fr(int(rng.integers(1, 999)), 1000); P2 = Fr(int(rng.integers(1, 5000)), int(rng.integers(1, 500)))
    m = Fr(int(rng.integers(100, 5000)), 100); p = Fr(int(rng.integers(0, 5000)), 100)
    x = m * (1 + p)
    y = x + m * (1 - g) / g                 # definition m = g(y-x)/(1-g)
    ok = (y == m * (1 + g * p) / g) and (y + P2 * (y - x) / (1 - g) == m * (1 + g * p + P2) / g)
    ok = ok and ((y <= x / g) == (m <= x)) and ((y >= x + 1 / g - 1) == (m >= 1))
    fails += (not ok)
print('  identity failures:', fails, '/ 500')

section('R3(ii) random feasible (x,y) -> (R1,R2) in P_alpha')
worst = -1e9
for _ in range(100000):
    P1, P2 = np.exp(rng.uniform(np.log(1e-2), np.log(1e3), 2)); g = rng.uniform(0.01, 0.99)
    x = 1 + P1 * rng.uniform()
    ylo = x + 1 / g - 1; yhi = min(x / g, P1 + 1 / g)
    if yhi < ylo: continue
    y = ylo + (yhi - ylo) * rng.uniform()
    M3 = P1 + (1 + P2) / g
    z = min(M3, y + P2 * (y - x) / (1 - g)) * rng.uniform(0.5, 1.0) ** 0.1 if rng.uniform() < 0.3 else \
        min(M3, y + P2 * (y - x) / (1 - g))
    z = max(z, y)
    R1 = 0.5 * math.log(x); R2 = 0.5 * math.log(z / y)
    m = g * (y - x) / (1 - g); p = x / m - 1
    viol = max(R1 - C(P1), R2 - C(P2 / (1 + g * p)),
               R1 + R2 - (C(p) + C((P2 + g * (P1 - p)) / (1 + g * p))), -p, p - P1)
    worst = max(worst, viol)
print('  max constraint violation (should be <= ~1e-12):', worst)

section('R3(iii) three-point program vs achievable profile vs S_SupGS')
worst_conv = worst_ach = 0.0
for t in range(10):
    P1, P2 = np.exp(rng.uniform(np.log(0.1), np.log(30), 2)); g = rng.uniform(0.05, 0.95)
    M3 = P1 + (1 + P2) / g
    for lam in [0.7, 1.0, 1.3, 2.0, 3.5, 7.0, 15.0]:
        S = S_supgs(lam, P1, P2, g)
        def negF(u):
            s, w = u
            x = 1 + P1 * s; ylo = x + 1 / g - 1; yhi = min(x / g, P1 + 1 / g)
            y = ylo + w * max(yhi - ylo, 0)
            z = min(M3, y + P2 * (y - x) / (1 - g))
            return -(0.5 * math.log(x) + 0.5 * lam * math.log(z / y))
        r = differential_evolution(negF, [(0, 1), (0, 1)], tol=1e-13, seed=int(t * 100 + lam * 10),
                                   maxiter=3000, polish=True)
        prog = -r.fun
        # achievable: profile N(t) = min(m(p+t), P1+t), 0<=p<=P1, 1<=m<=(1+P1)/(1+p)
        def negA(u):
            p = P1 * u[0]; m = 1 + u[1] * ((1 + P1) / (1 + p) - 1)
            Nf = lambda tt: min(m * (p + tt), P1 + tt)
            return -(0.5 * math.log(Nf(1.0)) + 0.5 * lam * math.log(Nf((1 + P2) / g) / Nf(1 / g)))
        ra = differential_evolution(negA, [(0, 1), (0, 1)], tol=1e-13, seed=int(t * 100 + lam * 10) + 1,
                                    maxiter=3000, polish=True)
        ach = -ra.fun
        worst_conv = max(worst_conv, prog - S)
        worst_ach = max(worst_ach, abs(ach - S))
print('  max (program - S_SupGS)  [>0 would refute converse]:', worst_conv)
print('  max |achievable profile - S_SupGS|:', worst_ach)

section('R3(iv) n=1 non-Gaussian X1 with Gaussian X2 never beats S_SupGS')


def h_mix(pts, wts, var):
    """differential entropy (nats) of sum_i w_i N(pts_i, var) by adaptive quadrature."""
    pts = np.asarray(pts, float); wts = np.asarray(wts, float); sd = math.sqrt(var)
    def dens(y):
        return float(np.sum(wts * np.exp(-(y - pts) ** 2 / (2 * var)))) / math.sqrt(2 * math.pi * var)
    def integrand(y):
        d = dens(y)
        return -d * math.log(d) if d > 0 else 0.0
    lo, hi = pts.min() - 12 * sd, pts.max() + 12 * sd
    brk = sorted(set(np.round(np.linspace(lo, hi, 60), 12)))
    tot = 0.0
    for a_, b_ in zip(brk[:-1], brk[1:]):
        tot += quad(integrand, a_, b_, limit=200, epsabs=1e-13, epsrel=1e-12)[0]
    return tot


worst = -1e9; cnt = 0
for t in range(60):
    P1 = float(np.exp(rng.uniform(np.log(0.3), np.log(20)))); P2 = float(np.exp(rng.uniform(np.log(0.3), np.log(20))))
    g = float(rng.uniform(0.1, 0.9))
    M = int(rng.integers(2, 9))
    if rng.uniform() < 0.5:
        pts = np.arange(M) - (M - 1) / 2; wts = np.ones(M) / M; inner = 0.0
    else:
        pts = rng.normal(size=M); wts = rng.dirichlet(np.ones(M)); inner = float(rng.uniform(0, 0.8))
    pts = pts - np.dot(wts, pts)
    s2 = float(np.dot(wts, pts ** 2)); scale = math.sqrt((1 - inner) * P1 / s2) if s2 > 0 else 0
    pts = pts * scale; vin = inner * P1   # X1 = discrete part + N(0, vin): power P1 exactly
    h1 = h_mix(pts, wts, vin + 1.0); hy = h_mix(pts, wts, vin + 1 / g); hz = h_mix(pts, wts, vin + (1 + P2) / g)
    I1 = h1 - 0.5 * math.log(2 * math.pi * math.e)
    I2 = hz - hy
    for lam in [1.0, 1.5, 2.5, 5.0, 10.0]:
        val = I1 + lam * I2; S = S_supgs(lam, P1, P2, g, ngrid=2001)
        worst = max(worst, val - S); cnt += 1
print('  %d (input,lam) pairs; max (value - S_SupGS) [>1e-9 would refute]:' % cnt, worst)

section('R3(v) Hermite-3 consistency with Claim 4 (X2 Gaussian, c3 = 0)')
# Nair-Zhao ISIT'26 second-order coefficient (Proof of Thm 4) with c3=0, a3 chosen to cancel the
# first square: improvement possible iff  lam*rho2^3 > rho1^3 + (lam-1)*rhov'^3
# where rho1=aP/(aP+1), rho2=g aP/(g aP+1), rhov'=g aP/(1+g aP+P2), aP = alpha*P1.
# Claim 4 forbids any improvement at the Gaussian optimum alpha*(lam).
worst = -1e9
for _ in range(20000):
    P1, P2 = np.exp(rng.uniform(np.log(1e-2), np.log(1e4), 2)); g = rng.uniform(1e-3, 1 - 1e-3)
    q = corners(P1, P2, g)
    T1, Cs = q['T1'], q['costaSup']
    lam = rng.uniform(1.0, 1.5 * Cs)
    if lam <= T1: aP = P1
    elif lam >= Cs: continue       # alpha*=0: V1 absent, nothing to perturb along X1's private part
    else:
        # invert (6): lam = (P2+1-g)(g aP+1)/(g P2 (aP+1))
        aP = (lam * g * P2 - (P2 + 1 - g)) / ((P2 + 1 - g) * g - lam * g * P2)
        if not (0 < aP <= P1): continue
    r1 = aP / (aP + 1); r2 = g * aP / (g * aP + 1); rv = g * aP / (1 + g * aP + P2)
    worst = max(worst, (lam * r2 ** 3 - r1 ** 3 - (lam - 1) * rv ** 3) / max(r1 ** 3, 1e-300))
print('  max normalised gain coefficient (must be <= 0):', worst)

# ================================================================ R4
section('R4  Claim 5(a) concavity in P1 and 5(b) slopes of S_SupGS')
worst = -1e9
for _ in range(150):
    P2 = float(np.exp(rng.uniform(np.log(0.1), np.log(30)))); g = float(rng.uniform(0.03, 0.97))
    lam = float(rng.uniform(1, 12))
    P = np.exp(np.linspace(np.log(0.05), np.log(40), 25))
    for Pa, Pb in zip(P[:-2], P[2:]):
        for w in (0.25, 0.5):
            Pm = w * Pa + (1 - w) * Pb
            d = w * S_supgs(lam, Pa, P2, g, 2001) + (1 - w) * S_supgs(lam, Pb, P2, g, 2001) - S_supgs(lam, Pm, P2, g, 2001)
            worst = max(worst, d)
print('  max (chord - value), should be <= ~1e-10:', worst)
mxS = mxC = 0.0
for _ in range(40):
    P1, P2 = np.exp(rng.uniform(np.log(0.1), np.log(30), 2)); g = rng.uniform(0.05, 0.95)
    q = corners(P1, P2, g)
    sato = lambda lam: C(P1) + lam * C(P2 / (1 + g * P1))
    cost = lambda lam: C(g * P1 / (1 + P2)) + lam * C(P2)
    # largest lam with S = Sato value; smallest lam with S = Costa value (bisection, tol 1e-9 in value)
    lo, hi = 1.0, 50.0
    for _ in range(45):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if S_supgs(mid, P1, P2, g, 1001) <= sato(mid) + 1e-12 else (lo, mid)
    mxS = max(mxS, abs(lo - q['T1']) / q['T1'])
    lo, hi = 1.0, 1e4
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if S_supgs(mid, P1, P2, g, 1001) <= cost(mid) + 1e-12 else (mid, hi)
    mxC = max(mxC, abs(hi - q['costaSup']) / q['costaSup'])
print('  max rel. error Sato slope vs T1:', mxS, '; Costa slope vs (P2+1-g)/(gP2):', mxC)

# ================================================================ R5
section('R5  window table (catalog mu = 1/lam)')
print('  P1   P2   g     1/min(l1,l2)  1/lam0   1/bS(HK-GS)  1/k')
for P1, P2, g in [(1, 1, .25), (1, 1, .5), (2, 2, .5), (10, 10, .5), (10, 1, .3), (1, 4, .8), (100, 100, .1)]:
    q = corners(P1, P2, g)
    print('  %-4g %-4g %-5g %.4f        %.4f   %.4f       %.4f' % (P1, P2, g, 1 / min(q['lam1'], q['lam2']),
                                                                1 / q['lam0'], 1 / q['bS'], 1 / q['k']))

# ================================================================ R6
section('R6  ITA17 Thm 5: beta_Sato(HK-GS) = min(T1, beta*) by tangency test')


def f_beta(beta, Q1, Q2, g):
    """ITA'17 Sec. III-B f_beta (single-phase Gaussian superposition, beta>=1), exact in alpha:
    the alpha-derivative numerator is affine in alpha (Nair-Zhao'26 eq. (5)), so the max is at
    alpha in {0, 1, stationary point clipped to [0,1]}."""
    if Q1 < 0 or Q2 < 0: return -1e9
    def val(al):
        return 0.5 * math.log1p(g * Q1 + Q2) + 0.5 * beta * math.log((1 + g * al * Q1 + Q2) / (1 + g * al * Q1)) \
            + 0.5 * math.log((1 + al * Q1) / (1 + g * al * Q1 + Q2))
    cands = [0.0, 1.0]
    den = g * ((beta - 1) * Q2 - (1 - g))
    if Q1 > 0 and den != 0:
        st = (Q2 + 1 - g - beta * g * Q2) / den / Q1
        if 0 < st < 1: cands.append(st)
    return max(val(a_) for a_ in cands)


def max_excess(beta, P1, P2, g):
    f0 = C(P1) + beta * C(P2 / (1 + g * P1))   # Sato value
    h = 1e-6
    sat = lambda a, b: C(a) + beta * C(b / (1 + g * a))
    d1 = (sat(P1 + h, P2) - sat(P1 - h, P2)) / (2 * h); d2 = (sat(P1, P2 + h) - sat(P1, P2 - h)) / (2 * h)
    obj = lambda u: -(f_beta(beta, u[0], u[1], g) - d1 * (u[0] - P1) - d2 * (u[1] - P2) - f0)
    best = -1e9; pts = []
    for Q1 in np.concatenate([np.linspace(0, 4 * P1, 81), np.linspace(4 * P1, 60 * P1 + 60, 40)]):
        for Q2 in np.concatenate([np.linspace(0, 4 * P2, 81), np.linspace(4 * P2, 60 * P2 + 60, 40)]):
            v = -obj((Q1, Q2)); pts.append((v, Q1, Q2)); best = max(best, v)
    pts.sort(reverse=True)
    for v, Q1, Q2 in pts[:15]:
        r = minimize(obj, (Q1, Q2), method='Nelder-Mead', options={'xatol': 1e-10, 'fatol': 1e-15, 'maxiter': 4000})
        best = max(best, -r.fun)
    return best


for P1, P2, g in [(1, 1, .5), (2, 2, .5), (10, 1, .3), (1, 4, .8), (3, .5, .6)]:
    q = corners(P1, P2, g)
    lo, hi = max_excess(q['bS'] * (1 - 2e-3), P1, P2, g), max_excess(q['bS'] * (1 + 2e-3), P1, P2, g)
    print('  (%g,%g,%g) formula %.5f  excess at -0.2%%: %.2e   at +0.2%%: %.2e' % (P1, P2, g, q['bS'], lo, hi))

# ================================================================ R7
section('R7  Claim 7: k^3 vs beta_Sato(HK-GS)')
worst = (np.inf, None)
for P1 in np.exp(np.linspace(np.log(0.01), np.log(1e4), 50)):
    for P2 in np.exp(np.linspace(np.log(0.001), np.log(1e4), 50)):
        for g in np.linspace(0.005, 0.995, 50):
            q = corners(P1, P2, g)
            d = (q['k'] ** 3 - q['bS']) / q['k']
            if d < worst[0]: worst = (d, (P1, P2, g))
print('  stated grid: min (k^3 - bS)/k =', worst)
worst = (np.inf, None)
for _ in range(200000):
    P1 = float(np.exp(rng.uniform(np.log(1e-4), np.log(1e6)))); P2 = float(np.exp(rng.uniform(np.log(1e-5), np.log(1e6))))
    g = float(1 - np.exp(rng.uniform(np.log(1e-4), np.log(0.9999))))
    q = corners(P1, P2, g)
    if q['k'] - 1 < 1e-6 or P2 / (1 + g * P1) < 1e-6:
        continue   # beta* loses digits (A/c - 1 cancels) there: see referee_claim7_highprec.py
    d = (q['k'] ** 3 - q['bS']) / (q['k'] - 1)      # normalise by k-1 (all quantities -> 1 as k -> 1)
    if d < worst[0]: worst = (d, (P1, P2, g, q['k'], q['T1'], q['bstar']))
print('  wider random box (k-1 >= 1e-6 and P2/(1+gP1) >= 1e-6): min (k^3 - bS)/(k-1) =', worst[0], 'at', worst[1])
# g -> 1 first order: k = 1 + e/(1+P1) + O(e^2) with e = 1-g; beta* = 1 + gam*e + O(e^2)
for P1, P2 in [(0.1, 0.1), (1, 1), (10, 0.01), (1e3, 1e-3), (1e4, 1e4)]:
    e1, e2 = 1e-4, 2e-4
    b1, b2 = corners(P1, P2, 1 - e1)['bstar'], corners(P1, P2, 1 - e2)['bstar']
    gam = (4 * (b1 - 1) - (b2 - 1)) / (2 * e1)      # Richardson
    print('  P1=%g P2=%g: d beta*/de = %.6f, d k^3/de = %.6f, d T1/de = %.6f' %
          (P1, P2, gam, 3 / (1 + P1), 1 / (1 + P1) + 1 / P2))
print('\nDone.')
