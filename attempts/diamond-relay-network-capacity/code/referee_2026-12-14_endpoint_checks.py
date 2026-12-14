"""Independent referee checks (2026-12-14) for
attempts/diamond-relay-network-capacity/2026-12-13-claude-opus-5-5-endpoint-reduction.md

Symmetric noiseless-first-hop Gaussian diamond, rates in nats unless stated.
  f(r) = 1/2 ln(1+2P(1+r)),  g(r) = 1/2 ln(1+P(1-r^2)),  h(r) = 1/2 ln(1-r^2)
  R_CS(c) = max_r min{f, c+g, 2c},   G(c) = max_r min{f, c+g, 2c+h}  (SBK (32)-(35))
Parts:
  R1  exact/30-digit constants (Claim 1), symbolic identity (68) = c_th
  R2  symbolic slope identities for general r (Claim 2) and the sandwich argument
  R3  exact second-order coefficients at c_th (Claim 3) -- closed form via implicit differentiation
  R4  right endpoint: B - R_CS(B - d) = d/(1+A) + O(d^2)
  R5  random finite 'codes' (n=1 super-letter) over the Gaussian MAC: Claim 4 inequality,
      Shannon identity, and the (8)-(11) monotonicity steps of Claim 5(b)   [quadrature, 40 digits]
  R6  SBK Thm 3 Gaussian evaluation at r_cut: min_N of (67) >= R_CS (Claim 6), mpmath
  R7  wideband Lagrangian, centered binary laws, mpmath quadrature (Claim 7)
Requires sympy, mpmath, numpy, scipy.  Runtime ~1-2 min.
Nothing here is interval arithmetic; R1-R3 are symbolic/exact, the rest high-precision floating point.
"""
import sympy as sp
import mpmath as mp
import numpy as np
from scipy.optimize import minimize

mp.mp.dps = 40
print("=" * 78)
# ---------------------------------------------------------------- R1
r, P, c, e = sp.symbols('r P c epsilon', positive=True)
f = sp.log(1 + 2*P*(1 + r))/2
g = sp.log(1 + P*(1 - r**2))/2
h = sp.log(1 - r**2)/2
rth = (sp.sqrt(1 + 4*P**2) - 1)/(2*P)
print("R1. P(1-r_th^2) - r_th simplifies to:", sp.simplify(P*(1 - rth**2) - rth))
# SBK (68) at rho = r_th with P = r/(1-r^2):
Psub = r/(1 - r**2)
eq68 = sp.log((1 + 2*Psub*(1 + r))/(1 - r**2))/4
cth_r = sp.log(1/(1 - r))/2
print("    (68) - c_th (P=r/(1-r^2)) at r=1/7,1/3,3/5,9/10,99/100 (40 digits):",
      [sp.N((eq68 - cth_r).subs(r, sp.Rational(*q)), 40) for q in [(1, 7), (1, 3), (3, 5), (9, 10), (99, 100)]])
print("    (by hand: (1+2P(1+r))/(1-r^2) = 1/(1-r)^2 when P = r/(1-r^2))")
P1 = mp.mpf(1)
rt = (mp.sqrt(1 + 4*P1**2) - 1)/(2*P1)
cth = mp.log(1/(1 - rt))/2
print("    P=1: r_th =", mp.nstr(rt, 25), " c_th =", mp.nstr(cth/mp.log(2), 25), "bits;  B =",
      mp.nstr(mp.log(5)/2/mp.log(2), 25), "bits")
# value at c = 1/2 bit: covering = sum at 4(1-r^2) = 3+2r
r05 = (mp.sqrt(5) - 1)/4
val = mp.log(3 + 2*r05)/2/mp.log(2)
print("    c=1/2 bit: r =", mp.nstr(r05, 20), " value =", mp.nstr(val, 25), " closed form =",
      mp.nstr(mp.log((5 + mp.sqrt(5))/2)/2/mp.log(2), 25))
print("    individual bound slack: c+g =", mp.nstr(mp.mpf(1)/2 + mp.log(2 - r05**2)/2/mp.log(2), 15),
      " > value; and 0.5 < c_th:", 0.5 < cth/mp.log(2))
# ---------------------------------------------------------------- R2
fp, gp, hp = [sp.simplify(sp.diff(x, r).subs(P, Psub)) for x in (f, g, h)]
print("R2. f' =", sp.factor(fp), " g' =", sp.factor(gp), " h' =", sp.factor(hp))
print("    f'-2g'+h' =", sp.simplify(fp - 2*gp + hp))
print("    f'/(f'-g') =", sp.factor(sp.simplify(fp/(fp - gp))), ";  2f'/(f'-h') =",
      sp.factor(sp.simplify(2*fp/(fp - hp))), ";  (g'-h' crossing) 1+g'/(g'-h') =",
      sp.factor(sp.simplify(1 + gp/(gp - hp))))
# common direction: kappa with f' kappa = 1+g' kappa = 2+h' kappa
kap = (1 - r)/fp
print("    along dr/dc = (1-r)/f': d(c+g) =", sp.simplify(1 + gp*kap), " d(2c+h) =", sp.simplify(2 + hp*kap))
# ---------------------------------------------------------------- R3
# exact second derivatives in c of R_CS(c)=f(r1(c)) with f=c+g, and R_cov(c)=f(r2(c)) with f=2c+h.
def second_derivative(F, Gc):  # F(r) increasing, curve F(r) = Gc(r, c); returns d2/dc2 F(r(c)) at P=r/(1-r^2)
    F1, F2 = sp.diff(F, r), sp.diff(F, r, 2)
    Gr, Grr, Gcc_ = sp.diff(Gc, r), sp.diff(Gc, r, 2), sp.diff(Gc, c)
    # implicit: F(r)-Gc(r,c)=0 -> r' = Gc_c/(F1-Gr); r'' = (Grr - F2) r'^2 / (F1 - Gr)  (Gc linear in c)
    rp = Gcc_/(F1 - Gr)
    rpp = (Grr - F2)*rp**2/(F1 - Gr)
    return sp.simplify((F2*rp**2 + F1*rpp).subs(P, Psub))
d2cs = second_derivative(f, c + g)
d2cov = second_derivative(f, 2*c + h)
coef = sp.factor(sp.simplify((d2cs - d2cov)/2))
print("R3. R_CS''(c_th)  =", sp.factor(d2cs))
print("    R_cov''(c_th) =", sp.factor(d2cov))
print("    (R_CS - R_cov)''/2 = ", coef, "  [G = min(R_CS, R_cov) near c_th]")
rP1 = (sp.sqrt(5) - 1)/2
print("    at P=1 (r=(sqrt5-1)/2): coefficient =", sp.nsimplify(sp.simplify(coef.subs(r, rP1))),
      "=", sp.N(coef.subs(r, rP1), 20))
# sign on (0,1)
print("    coefficient >0 on r in (0,1)? samples:",
      [float(coef.subs(r, sp.Rational(k, 10))) for k in range(1, 10)])
# numeric confirmation at P=1, eps small (mpmath root finding)
def Rcs_mp(cc, PP):
    rr = mp.findroot(lambda x: mp.log(1 + 2*PP*(1 + x))/2 - cc - mp.log(1 + PP*(1 - x*x))/2, 0.7)
    return mp.log(1 + 2*PP*(1 + rr))/2
def Rcov_mp(cc, PP):
    rr = mp.findroot(lambda x: mp.log(1 + 2*PP*(1 + x))/2 - 2*cc - mp.log(1 - x*x)/2, 0.6)
    return mp.log(1 + 2*PP*(1 + rr))/2
for eps in ['0.01', '0.001', '0.0001']:
    ee = mp.mpf(eps)
    gap = Rcs_mp(cth + ee, P1) - min(Rcs_mp(cth + ee, P1), Rcov_mp(cth + ee, P1))
    gapL = Rcs_mp(cth - ee, P1) - min(Rcs_mp(cth - ee, P1), Rcov_mp(cth - ee, P1))
    print(f"    eps={eps}: (R_CS-G)/eps^2 right = {mp.nstr(gap/ee**2, 12)};  left = {mp.nstr(gapL/ee**2, 12)}")
# ---------------------------------------------------------------- R4
A = 1 + 4*P1; B = mp.log(A)/2
for d in ['1e-3', '1e-5', '1e-7']:
    dd = mp.mpf(d)
    rr = mp.findroot(lambda x: mp.log(1 + 2*P1*(1 + x))/2 - (B - dd) - mp.log(1 + P1*(1 - x*x))/2, 1 - dd)
    Rc = mp.log(1 + 2*P1*(1 + rr))/2
    print(f"R4. d={d}: (B-R_CS(B-d))/d = {mp.nstr((B - Rc)/dd, 15)}   1/(1+A) = {mp.nstr(1/(1 + A), 15)}")
# ---------------------------------------------------------------- R5
print("R5. random super-letter codes over Y = X1+X2+Z (one letter = one block)")
def gauss_mix_entropy(means, probs):   # h(sum_i p_i N(m_i,1)), nats
    means = [mp.mpf(m) for m in means]; probs = [mp.mpf(p) for p in probs]
    dens = lambda y: sum(p*mp.npdf(y, m, 1) for p, m in zip(probs, means))
    lo, hi = min(means) - 12, max(means) + 12
    pts = sorted(set([lo] + [m for m in means] + [hi]))
    return -mp.quad(lambda y: (lambda d: d*mp.log(d) if d > 0 else 0)(dens(y)), pts)
hZ = mp.log(2*mp.pi*mp.e)/2
rng = np.random.default_rng(14)
mp.mp.dps = 20
worst = []
for trial in range(6):
    k1, k2 = rng.integers(2, 4, size=2)
    W = rng.dirichlet(np.ones(k1*k2)*0.7).reshape(k1, k2)
    a1 = np.round(rng.normal(0, 1.3, k1), 3); a2 = np.round(rng.normal(0, 1.3, k2), 3)
    if trial % 2 == 0:  # make maps many-to-one
        a1[-1] = a1[0]; a2[-1] = a2[0]
    pW1, pW2 = W.sum(1), W.sum(0)
    H = lambda p: -sum(x*np.log(x) for x in np.ravel(p) if x > 0)
    # h(Y), h(Y|W2=j), h(Y|X2=x), h(Y|W1=i)
    hY = gauss_mix_entropy([a1[i] + a2[j] for i in range(k1) for j in range(k2)], W.ravel())
    I_WY = hY - hZ
    hY_given = lambda cond_pairs: sum(  # list of (prob, means, probs)
        pc*gauss_mix_entropy(ms, ps) for pc, ms, ps in cond_pairs)
    hY_W2 = hY_given([(pW2[j], [a1[i] + a2[j] for i in range(k1)], W[:, j]/pW2[j]) for j in range(k2)])
    hY_W1 = hY_given([(pW1[i], [a1[i] + a2[j] for j in range(k2)], W[i, :]/pW1[i]) for i in range(k1)])
    xs2 = sorted(set(a2)); xs1 = sorted(set(a1))
    def cond_X(xs, a, axis):
        out = []
        for x in xs:
            idx = [j for j in range(len(a)) if a[j] == x]
            Wx = W[:, idx].sum(1) if axis == 2 else W[idx, :].sum(0)
            px = Wx.sum()
            other = a1 if axis == 2 else a2
            out.append((px, [o + x for o in other], Wx/px))
        return out
    hY_X2 = hY_given(cond_X(xs2, a2, 2)); hY_X1 = hY_given(cond_X(xs1, a1, 1))
    H_W2_Y = H(pW2) - (hY - hY_W2); H_W1_Y = H(pW1) - (hY - hY_W1)
    I_X1_Y_X2 = hY_X2 - hZ; I_X2_Y_X1 = hY_X1 - hZ
    lhs, rhs = H_W2_Y, H(pW2) + I_X1_Y_X2 - I_WY          # Claim 4 with nR := I(W1W2;Y), eps=0
    lhs1, rhs1 = H_W1_Y, H(pW1) + I_X2_Y_X1 - I_WY
    # joint pmf of (X1,X2)
    PX = {}
    for i in range(k1):
        for j in range(k2):
            PX[(a1[i], a2[j])] = PX.get((a1[i], a2[j]), 0) + W[i, j]
    pX1 = {x: sum(v for (u, _), v in PX.items() if u == x) for x in xs1}
    pX2 = {x: sum(v for (_, u), v in PX.items() if u == x) for x in xs2}
    I_X1X2 = sum(v*np.log(v/(pX1[u]*pX2[w])) for (u, w), v in PX.items() if v > 0)
    I_W1W2 = H(pW1) + H(pW2) - H(W)
    # Shannon identity: I(X1;X2|Y) = I(X1;X2) - I(X1X2;Y) + I(X1;Y|X2) + I(X2;Y|X1)
    D = I_X1X2 - I_WY + I_X1_Y_X2 + I_X2_Y_X1
    I_W1_Y_W2 = hY_W2 - hZ
    print(f"   trial {trial}: Claim4 W2: {float(lhs):.6f} <= {float(rhs):.6f}; W1: {float(lhs1):.6f} <= {float(rhs1):.6f}; "
          f"D={float(D):.6f} in [0, {float(H_W1_Y + H_W2_Y):.6f}]; I(X1;X2)={I_X1X2:.5f}<=I(W1;W2)={I_W1W2:.5f}; "
          f"I(W1;Y|W2)={float(I_W1_Y_W2):.5f}<=I(X1;Y|X2)={float(I_X1_Y_X2):.5f}")
    worst.append(min(rhs - lhs, rhs1 - lhs1, D, H_W1_Y + H_W2_Y - D, I_W1W2 - I_X1X2, I_X1_Y_X2 - I_W1_Y_W2))
print("   minimum slack over all checked inequalities (should be >= -1e-12):", float(min(worst)))
mp.mp.dps = 40
# ---------------------------------------------------------------- R6
print("R6. SBK Thm 3, Gaussian (66)/(67) at r = r_cut: min over N of RHS(67) vs R_CS  (bits)")
for Cb in ['0.75', '0.85', '0.95', '1.05']:
    cc = mp.mpf(Cb)*mp.log(2)
    rr = mp.findroot(lambda x: mp.log(1 + 2*P1*(1 + x))/2 - cc - mp.log(1 + P1*(1 - x*x))/2, 0.8)
    Rc = mp.log(1 + 2*P1*(1 + rr))/2
    a = 1 + P1*(1 - rr**2)
    rhs67 = lambda N: mp.log((-N + mp.sqrt(N**2 + 4*mp.exp(4*cc)*(N + a)**2/(1 + N)))/2)/2  # nats, e-base version
    # (67) in base e: R <= 1/2 ln( (-N + sqrt(N^2 + 4 e^{2(C1+C2)} (1+N+..)^2/(1+N)))/2 )
    Ns = [mp.mpf(10)**(k/mp.mpf(20)) for k in range(-200, 201)]   # N in [1e-10, 1e10], N > 0
    m = min(rhs67(N) for N in Ns)
    print(f"   C={Cb}: R_CS={mp.nstr(Rc/mp.log(2), 14)}  RHS(67) at N=0: {mp.nstr(rhs67(mp.mpf(0))/mp.log(2), 14)}  "
          f"min over N>0 grid={mp.nstr(m/mp.log(2), 14)}  margin(N>0)={mp.nstr((m - Rc)/mp.log(2), 6)}")
# ---------------------------------------------------------------- R7
print("R7. wideband Lagrangian with centered binary laws, mpmath quadrature")
mp.mp.dps = 25
def I_sum_mp(s, p):   # I(S;S+Z) for discrete S
    dens = lambda y: sum(pi*mp.npdf(y, si, 1) for si, pi in zip(s, p))
    lo, hi = min(s) - 12, max(s) + 12
    hY = -mp.quad(lambda y: (lambda d: d*mp.log(d) if d > 0 else 0)(dens(y)), sorted(set([lo, hi] + list(s))))
    return hY - mp.log(2*mp.pi*mp.e)/2
def lag_binary(x, w):  # symbols {-q L, (1-q) L} per relay, symmetric 2x2 joint pmf
    q, L, b = x  # b in (0,1): P(both high) handled via parametrisation below
    q = 1/(1 + np.exp(-q)); L = abs(L);
    p_hi = q            # P(X_k = (1-q)L) = q, P(X_k = -qL) = 1-q: zero mean
    p11 = p_hi*(1/(1 + np.exp(-b)))            # P(hi,hi) <= p_hi
    p10 = p_hi - p11; p00 = 1 - 2*p_hi + p11
    if min(p11, p10, p00) <= 0: return 10.0
    lo_, hi_ = -q*L, (1 - q)*L
    e_ = p_hi*hi_**2 + (1 - p_hi)*lo_**2
    cov = p11*hi_*hi_ + 2*p10*hi_*lo_ + p00*lo_*lo_
    rr = cov/e_
    s = [2*hi_, hi_ + lo_, 2*lo_]; ps = [p11, 2*p10, p00]
    IX = sum(v*np.log(v/(pa*pb)) for v, pa, pb in [(p11, p_hi, p_hi), (p10, p_hi, 1 - p_hi), (p10, 1 - p_hi, p_hi), (p00, 1 - p_hi, 1 - p_hi)])
    J = float(I_sum_mp(s, ps)) - IX
    return -((1 - w)*(1 + rr) + w*J/(2*e_))
def G_gauss_mp(w):
    best = -1
    for k in range(1, 2000):
        rr = mp.mpf(k)/2000
        # u in [1,e] solves u(1-ln u) = 1-r^2: u = -(1-r^2)/W_0(-(1-r^2)/e)  (PRINCIPAL branch;
        # the W_{-1} branch printed in the 2026-12-12-gemini attempt gives the other root u<1)
        u = mp.re(-(1 - rr**2)/mp.lambertw(-(1 - rr**2)/mp.e, 0))
        assert 1 <= u <= mp.e + mp.mpf('1e-20') and abs(u*(1 - mp.log(u)) - (1 - rr**2)) < mp.mpf('1e-20')
        best = max(best, (1 - w)*(1 + rr) + w*(1 + rr)*(1 - mp.log(u))/2)
    return best
for w, x0 in [(0.6, (-1.0, 3.0, 0.5)), (0.7, (-2.0, 3.5, 0.0)), (0.8, (-3.0, 4.0, -0.5))]:
    best = None
    for jit in range(4):
        x = np.array(x0) + rng.normal(0, 0.5, 3)
        res = minimize(lag_binary, x, args=(w,), method='Nelder-Mead', options={'xatol': 1e-6, 'fatol': 1e-9, 'maxiter': 600})
        if best is None or res.fun < best.fun: best = res
    gg = G_gauss_mp(w); gc = 1/(2*w)
    print(f"   w={w}: binary={-best.fun:.6f}  Gaussian frontier={mp.nstr(gg, 8)}  cut-set={gc:.6f}  "
          f"gap closed={(-best.fun - float(gg))/(gc - float(gg)):.3f}")
