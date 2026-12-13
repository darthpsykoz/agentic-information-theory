#!/usr/bin/env python3
"""Dec 8 Claim 1 re-audit: symbolic identities + numeric falsification.
Seed 42. Light compute. Natural logs throughout."""
import itertools, math
import numpy as np
import sympy as sp
from scipy.optimize import differential_evolution
from scipy.special import gammaln
import mpmath as mp

mp.mp.dps = 50
rng = np.random.default_rng(42)

def phi(x):
    return 0.0 if x == 0 else x * math.log(x)

def D_U(q):
    n = len(q)
    return sum(phi(n * qi) for qi in q) / n

def D_T(q, k):
    n = len(q); x = [n * qi for qi in q]
    vals = [phi(sum(x[i] for i in R) / k) for R in itertools.combinations(range(n), k)]
    return sum(vals) / len(vals)

def h_nk(n, k):
    return (k - 1) * math.log(k / (k - 1)) / ((n - 1) * math.log(n / (n - 1)))

def gap(q, k):
    n = len(q)
    return D_T(q, k) - (1 - h_nk(n, k)) * D_U(q)

print("=== constants n=4,k=2 ===")
h = h_nk(4, 2); cstar = 1 - math.log(2) / (6 * math.log(4 / 3)); c = 299 / 500
print(f"h={h:.15f} 1-h={1-h:.15f} c*={cstar:.15f} 1-h/2={1-h/2:.15f} c*-c={cstar-c:.15e}")
print(f"F*=(c*-c)log(4/3)={(cstar-c)*math.log(4/3):.15e}")

print("\n=== sympy identities ===")
t, u, s, kk, C, bb, v, m, hh = sp.symbols('t u s k C b v m h', positive=True)
# G'' derivation: pair terms (1/(kC))*[(s+t)^-1+(s+u-t)^-1] - (b/n)(1/t+1/(u-t)); use n symbol
n = sp.symbols('n', positive=True)
Gpp = (1/(kk*C))*(1/(s+t) + 1/(s+u-t)) - (bb/n)*(1/t + 1/(u-t))
ratio = sp.simplify(Gpp / (1/t + 1/(u-t)))
claimed = (1/(kk*C))*(2*s+u)/u * t*(u-t)/(s*(s+u) + t*(u-t)) - bb/n
print("eq(1) G''/(1/t+1/(u-t)) - claimed =", sp.simplify(ratio - claimed))
# summand monotonicity in w=t(u-t): d/dw [w/(A+w)] = A/(A+w)^2, A=s(s+u)>=0
w, A = sp.symbols('w A', nonnegative=True)
print("d/dw w/(A+w) =", sp.simplify(sp.diff(w/(A+w), w)))
print("dw/dt on (0,u/2): u-2t >0 by assumption")
# all s_A=0 coefficient: C(n-2,k-1)/(k*C(n,k)) = (n-k)/(n(n-1)) for integers, check symbolic via factorials
for nn in range(3, 13):
    for k_ in range(2, nn):
        lhs = sp.binomial(nn-2, k_-1) / (k_ * sp.binomial(nn, k_))
        assert sp.simplify(lhs - sp.Rational(nn-k_, nn*(nn-1))) == 0
print("C(n-2,k-1)/(k C(n,k))=(n-k)/(n(n-1)) verified integers 3<=n<=12, 2<=k<n")
# (3) equivalence: coeff inequality <=> (3), given h def and a_{m,1}=ell_m
akd, and_, ak1, an1 = sp.symbols('a_kd a_nd a_k1 a_n1', positive=True)
fall_k, fall_n = sp.symbols('fall_k fall_n', positive=True)  # (k-1)_d,(n-1)_d
h_expr = (kk-1)*ak1/((n-1)*an1)
# coeff ineq: fall_k/fall_n * akd <= h_expr*and_  ; divide both sides by positive (k-1)ak1/(n-1) ... check ratio form
lhs_ratio = fall_k*akd/((kk-1)*ak1); rhs_ratio = fall_n*and_/((n-1)*an1)
print("coeff_ineq_lhs/coeff_ineq_rhs - lhs_ratio/rhs_ratio =",
      sp.simplify((fall_k/fall_n*akd)/(h_expr*and_) - lhs_ratio/rhs_ratio))
# density ratio derivative: A=k/(k-1) > B=n/(n-1) for k<n; d/dv (A+v)/(B+v)=(B-A)/(B+v)^2
Aa, Bb = sp.symbols('A B', positive=True)
print("d/dv (A+v)/(B+v) =", sp.simplify(sp.diff((Aa+v)/(Bb+v), v)), " (B-A<0 since m/(m-1) decreasing)")
print("d/dm m/(m-1) =", sp.simplify(sp.diff(m/(m-1), m)))
# product factor: (m-h)/(m-h+(m-1)v) = r/(r+v), r=(m-h)/(m-1)=1-(h-1)/(m-1), dr/dm=(h-1)/(m-1)^2>=0 for h>=1
r_ = (m-hh)/(m-1)
print("factor - r/(r+v) =", sp.simplify((m-hh)/(m-hh+(m-1)*v) - r_/(r_+v)))
print("dr/dm =", sp.simplify(sp.diff(r_, m)), " d/dv factor =", sp.simplify(sp.diff((m-hh)/(m-hh+(m-1)*v), v)))
# c* coefficient identity
print("c*-c-(1-h)/2 -(1/2-c) with c*=1-h/2:", sp.simplify((1-hh/2)-sp.Rational(299,500)-(1-hh)/2-(sp.Rational(1,2)-sp.Rational(299,500))))
# B-sum identity symbolic-ish: sum_R B(q_R,1/2) - 3 D_T with q symbols positive
q = sp.symbols('q1:5', positive=True)
def Bsym(x, r): return x*sp.log(x/r) - x + r
pairs = list(itertools.combinations(range(4), 2))
sumB = sum(Bsym(q[i]+q[j], sp.Rational(1,2)) for i, j in pairs)
DTsym = sum((q[i]+q[j])/3*sp.log(((q[i]+q[j])/3)/sp.Rational(1,6)) for i, j in pairs)
diff = sp.expand_log(sp.simplify(sumB - 3*DTsym), force=True)
print("sum_R B(q_R,1/2)-3D_T simplified (using sum q_R=3*sum q_i, sum q_i=1): raw =", sp.simplify(sumB-3*DTsym))
# manual: sumB-3DT = -sum_R q_R + 3 = -3 sum q_i +3
print("  check: (sumB-3DT) - (-3*sum(q)+3) log-cancelled =",
      sp.simplify(sp.expand(sumB-3*DTsym) - (-3*sum(q)+3) + sum((q[i]+q[j])*sp.log(2*(q[i]+q[j])) for i,j in pairs)
                  - sum((q[i]+q[j])*sp.log(2*(q[i]+q[j])) for i,j in pairs)))

print("\n=== mpmath 50-digit checks: integral rep, a_md, density expectation, eq(2), (3) ===")
def f_mp(mm, y): return -mp.log(1-mp.mpf(y)/mm)
def a_fd(mm, d):
    return sum((-1)**(d-j)*mp.binomial(d, j)*f_mp(mm, j) for j in range(d+1))
def a_int(mm, d):
    return mp.factorial(d)*mp.quad(lambda ss: 1/mp.fprod([mm-hh_+ss for hh_ in range(d+1)]), [0, mp.inf])
maxerr = mp.mpf(0)
for mm in range(2, 9):
    for d in range(1, mm):
        err = abs(a_fd(mm, d) - a_int(mm, d)); maxerr = max(maxerr, err)
print(f"a_{{m,d}} finite-diff vs d! int ds/prod: max err (2<=m<=8,1<=d<m) = {mp.nstr(maxerr,5)}")
# density expectation formula for ratio
def ratio_direct(mm, d):
    fall = mp.fprod([mm-1-j for j in range(d)])
    return fall*a_fd(mm, d)/((mm-1)*a_fd(mm, 1))
def ratio_expect(mm, d):
    wgt = lambda vv: 1/((mp.mpf(mm)/(mm-1)+vv)*(1+vv))
    norm = mp.quad(wgt, [0, mp.inf])
    prod = lambda vv: mp.fprod([(mm-hh_)/(mm-hh_+(mm-1)*vv) for hh_ in range(2, d+1)]) if d >= 2 else mp.mpf(1)
    return mp.factorial(d)*mp.quad(lambda vv: prod(vv)*wgt(vv), [0, mp.inf])/norm
maxerr = mp.mpf(0)
for mm in range(2, 9):
    for d in range(1, mm):
        maxerr = max(maxerr, abs(ratio_direct(mm, d)-ratio_expect(mm, d)))
print(f"ratio (m-1)_d a_md/((m-1)a_m1) vs d! E_mu[prod]: max err = {mp.nstr(maxerr,5)}")
# (3) all n,k,d in range + strictness d>=2
worst = None; minstrict = None
for nn in range(3, 25):
    for k_ in range(2, nn):
        for d in range(1, k_):
            slack = ratio_direct(nn, d) - ratio_direct(k_, d)
            if worst is None or slack < worst[0]: worst = (slack, nn, k_, d)
            if d >= 2 and (minstrict is None or slack < minstrict[0]): minstrict = (slack, nn, k_, d)
print(f"(3) slack min over 3<=n<=24,2<=k<n,1<=d<k: {mp.nstr(worst[0],8)} at n,k,d={worst[1:]} (d=1 equality)")
print(f"(3) slack min d>=2: {mp.nstr(minstrict[0],8)} at n,k,d={minstrict[1:]}")
# eq(2) hypergeometric for all support sizes
maxerr = 0.0
for nn in range(3, 13):
    for k_ in range(2, nn):
        for j in range(0, nn):
            qq = [1/(nn-j)]*(nn-j) + [0.0]*j
            # E f_k(Y): Y hypergeom pop n-1, j missing, draw k-1
            Ef = 0.0
            for Y in range(0, min(j, k_-1)+1):
                p = math.comb(j, Y)*math.comb(nn-1-j, k_-1-Y)/math.comb(nn-1, k_-1)
                Ef += p*(-math.log(1-Y/k_))
            lhs = D_T(qq, k_); rhs = (0.0 if j == 0 else -math.log(1-j/nn)) - Ef
            maxerr = max(maxerr, abs(lhs-rhs), abs(D_U(qq)-(0.0 if j==0 else -math.log(1-j/nn))))
print(f"eq(2) D and D_T support-uniform: max err 3<=n<=12 all k,j = {maxerr:.3e}")
# Newton expansion check
maxerr = mp.mpf(0)
for mm in range(2, 13):
    for y in range(0, mm):
        val = sum(mp.binomial(y, d)*a_fd(mm, d) for d in range(1, y+1))
        maxerr = max(maxerr, abs(val-f_mp(mm, y)))
print(f"Newton f_m(y)=sum C(y,d)a_md: max err 2<=m<=12 = {mp.nstr(maxerr,5)}")
# Pade direction sanity (the fifteenth-pass error class): log t vs 2(t-1)/(t+1)
for tt in [0.1, 0.5, 0.9, 1.1, 2.0, 10.0]:
    print(f"  t={tt}: log t - 2(t-1)/(t+1) = {math.log(tt)-2*(tt-1)/(tt+1):+.6f}")

print("\n=== numeric falsification n=4,k=2 (as used) ===")
# structured grid denominator 40
den = 40; pts = []
for a in range(den+1):
    for b in range(den+1-a):
        for cc in range(den+1-a-b):
            d_ = den-a-b-cc; pts.append((a/den, b/den, cc/den, d_/den))
gaps = [(gap(list(p), 2), p) for p in pts]
gaps_sorted = sorted(gaps)
print(f"grid denom={den}: N={len(pts)} min Gap={gaps_sorted[0][0]:.6e} at {gaps_sorted[0][1]}")
noneq = [(g, p) for g, p in gaps if g > 1e-12]
print(f"grid min Gap excluding equality pts (Gap>1e-12): {min(noneq)[0]:.6e} at {min(noneq)[1]}")
eqpts = [p for g, p in gaps if abs(g) <= 1e-12]
print(f"grid equality pts (|Gap|<=1e-12): {eqpts}")
# ratio on grid away from U
ratios = [(D_T(list(p),2)/D_U(list(p)), p) for p in pts if D_U(list(p)) > 1e-9]
print(f"grid min D_T/D (D>1e-9)={min(ratios)[0]:.15f} at {min(ratios)[1]}; 1-h={1-h:.15f}; diff={min(ratios)[0]-(1-h):.3e}")
# random: Dirichlet various alpha + face/boundary mixtures, seed 42
N = 200000
samples = []
for alpha in [0.1, 0.3, 1.0, 3.0, 10.0]:
    samples.append(rng.dirichlet([alpha]*4, size=N//5))
# boundary: random support size 1..3 uniform-ish
bnd = []
for _ in range(50000):
    msup = rng.integers(1, 4); idx = rng.choice(4, size=msup, replace=False)
    qq = np.zeros(4); qq[idx] = rng.dirichlet([0.5]*msup); bnd.append(qq)
samples.append(np.array(bnd))
S = np.vstack(samples)
gvals = np.array([gap(list(qq), 2) for qq in S])
i = int(np.argmin(gvals))
print(f"random seed42: N={len(S)} (Dirichlet alpha .1/.3/1/3/10 x40k + 50k boundary) min Gap={gvals[i]:.6e} at q={S[i]}")
dvals = np.array([D_U(list(qq)) for qq in S]); tvals = np.array([D_T(list(qq),2) for qq in S])
mask = dvals > 0.01
rvals = tvals[mask]/dvals[mask]; j = int(np.argmin(rvals))
print(f"random min D_T/D among D>0.01 (N={mask.sum()}): {rvals[j]:.15f} diff vs 1-h {rvals[j]-(1-h):.3e} at q={S[mask][j]}")
# DE minimize Gap, y in [0,1]^4 normalized (can hit boundary)
def q_of(y):
    y = np.clip(y, 0, None); ssum = y.sum()
    return np.array([0.25]*4) if ssum <= 0 else y/ssum
res = differential_evolution(lambda y: gap(list(q_of(y)), 2), [(0,1)]*4, seed=42, maxiter=300, popsize=25, polish=True, tol=1e-12)
print(f"DE min Gap={res.fun:.6e} at q={q_of(res.x)} nfev={res.nfev}")
# DE minimize ratio D_T/D subject to D>=0.05 via penalty
def obj_ratio(y):
    qq = list(q_of(y)); D = D_U(qq)
    return D_T(qq,2)/D + 10*max(0.0, 0.05-D) if D > 1e-12 else 10.0
res2 = differential_evolution(obj_ratio, [(0,1)]*4, seed=42, maxiter=300, popsize=25, polish=True, tol=1e-12)
qq2 = q_of(res2.x)
print(f"DE min ratio (D>=0.05 pen): ratio={D_T(list(qq2),2)/D_U(list(qq2)):.15f} diff vs 1-h={D_T(list(qq2),2)/D_U(list(qq2))-(1-h):.3e} D={D_U(list(qq2)):.6f} q={qq2} nfev={res2.nfev}")
# DE maximize violation = -Gap restricted away from equality set? just report -min Gap
print(f"DE max violation (1-h)D-D_T = {-res.fun:.6e}")

print("\n=== numeric falsification general n,k (statement as stated) ===")
tot = 0; worst = (1e9, None)
for nn in range(3, 9):
    for k_ in range(2, nn):
        for alpha in [0.2, 1.0, 5.0]:
            SS = rng.dirichlet([alpha]*nn, size=4000); tot += len(SS)
            for qq in SS:
                g = gap(list(qq), k_)
                if g < worst[0]: worst = (g, (nn, k_, qq.copy()))
        # support-uniform all j
        for j in range(nn):
            qq = [1/(nn-j)]*(nn-j)+[0.0]*j; tot += 1
            g = gap(qq, k_)
            if g < worst[0]: worst = (g, (nn, k_, np.array(qq)))
print(f"general random+support: N={tot} min Gap={worst[0]:.6e} at n,k={worst[1][0]},{worst[1][1]} q={worst[1][2]}")
# DE a few (n,k)
for nn, k_ in [(3,2),(5,2),(5,3),(6,4),(8,3)]:
    r_ = differential_evolution(lambda y, nn=nn, k_=k_: gap(list(q_of(y)), k_), [(0,1)]*nn,
                                 seed=42, maxiter=200, popsize=20, polish=True, tol=1e-12)
    print(f"DE n={nn},k={k_}: min Gap={r_.fun:.6e} q={np.round(q_of(r_.x),6)} nfev={r_.nfev}")

print("\n=== gap identity F(U,q)=(c*-c)D+(1/2)Gap as used (L1 sec.1) ===")
def B(x, r): return (0.0 if x == 0 else x*math.log(x/r)) - x + r
def F_U(qq):
    D = sum(B(qi, 0.25) for qi in qq)
    return -0.098*D + (1/6)*sum(B(qq[i]+qq[j], 0.5) for i, j in pairs), D
maxerr = 0.0; arg = None
test = list(S[:20000]) + [np.array(p) for p in pts[::37]]
for qq in test:
    Fv, D = F_U(list(qq)); G = gap(list(qq), 2)
    err = abs(Fv - ((cstar-c)*D + 0.5*G))
    if err > maxerr: maxerr, arg = err, qq.copy()
print(f"identity max |F-((c*-c)D+Gap/2)| over {len(test)} pts = {maxerr:.3e} at {arg}")
# also D_T=(1/3)sum B(q_R,1/2), D=sum B(q_i,1/4)
maxerr2 = 0.0
for qq in test:
    qq = list(qq)
    maxerr2 = max(maxerr2, abs(D_T(qq,2)-(1/3)*sum(B(qq[i]+qq[j],0.5) for i,j in pairs)),
                  abs(D_U(qq)-sum(B(qi,0.25) for qi in qq)))
print(f"D_T=(1/3)sum B, D=sum B: max err = {maxerr2:.3e}")
for name, qq in [("U",[.25]*4),("q*",[1/3,1/3,0,1/3]),("m=1",[1,0,0,0]),("m=2",[.5,.5,0,0])]:
    Fv, D = F_U(qq); print(f"{name}: F={Fv:.15e} D={D:.15f} Gap={gap(qq,2):.15e} (c*-c)D+Gap/2={(cstar-c)*D+0.5*gap(qq,2):.15e}")
# floor check on bad q: F>=(c*-c)D, min F bad grid
bad = [(F_U(list(p))[0], p) for p in pts if min(p) < 0.076625]
print(f"grid bad (min q_i<0.076625) min F={min(bad)[0]:.6e} at {min(bad)[1]}; F*={(cstar-c)*math.log(4/3):.6e}")
print("\n=== extra independent checks ===")
# channel formula D(qT_k||UT_k) directly vs E_R phi(avg x/k), general n,k, incl boundary q
maxerr = 0.0
for nn in range(3, 8):
    for k_ in range(2, nn):
        for trial in range(300):
            qq = rng.dirichlet([0.3]*nn)
            if trial % 3 == 0: qq[rng.integers(0, nn)] = 0.0; qq = qq/qq.sum()
            direct = 0.0
            for R in itertools.combinations(range(nn), k_):
                qT = sum(qq[i] for i in R)/math.comb(nn-1, k_-1); UT = 1/math.comb(nn, k_)
                if qT > 0: direct += qT*math.log(qT/UT)
            maxerr = max(maxerr, abs(direct-D_T(list(qq), k_)))
print(f"D(qT_k||UT_k) direct vs E_R phi(avg x/k): max err (3<=n<=7, all k, 300 each) = {maxerr:.3e}")
# G''(t) finite-difference vs eq(1) RHS * (1/t+1/(u-t)), random x with two distinguished coords
maxerr = 0.0
for trial in range(2000):
    nn = int(rng.integers(3, 8)); k_ = int(rng.integers(2, nn))
    xx = rng.dirichlet([0.7]*nn)*nn
    if trial % 4 == 0: xx[2:] = 0.0; xx = xx/xx.sum()*nn  # all s_A=0 branch (others zero)
    u_ = xx[0]+xx[1]; t_ = u_*rng.uniform(0.05, 0.45)
    b_ = 1-h_nk(nn, k_)
    def G(tt):
        y = xx.copy(); y[0] = tt; y[1] = u_-tt
        return D_T(list(y/nn), k_) - b_*D_U(list(y/nn))  # = F(x) since D_T=E phi, D=(1/n)sum phi
    eps = 2e-6
    fd = (G(t_+eps)-2*G(t_)+G(t_-eps))/eps**2
    ssum = 0.0
    for A_ in itertools.combinations(range(2, nn), k_-1):
        sA = sum(xx[i] for i in A_)
        ssum += (2*sA+u_)/u_ * t_*(u_-t_)/(sA*(sA+u_)+t_*(u_-t_))
    rhs = (ssum/(k_*math.comb(nn, k_)) - b_/nn)*(1/t_+1/(u_-t_))
    maxerr = max(maxerr, abs(fd-rhs)/(1+abs(rhs)))
print(f"G''(t) finite-diff vs eq(1): max scaled err |fd-rhs|/(1+|rhs|) 2000 random (incl s_A=0 branch) = {maxerr:.3e}")
# MLR step numeric: E_k[psi_k] <= E_n[psi_k] <= E_n[psi_n], psi_m product, via mpmath quad
def E_mu(mm, psi):
    wgt = lambda vv: 1/((mp.mpf(mm)/(mm-1)+vv)*(1+vv))
    return mp.quad(lambda vv: psi(vv)*wgt(vv), [0, mp.inf])/mp.quad(wgt, [0, mp.inf])
def psi_m(mm, d):
    return lambda vv: mp.fprod([(mm-hh_)/(mm-hh_+(mm-1)*vv) for hh_ in range(2, d+1)]) if d >= 2 else mp.mpf(1)
worst1 = mp.inf; worst2 = mp.inf
for nn in range(3, 13):
    for k_ in range(2, nn):
        for d in range(2, k_):
            worst1 = min(worst1, E_mu(nn, psi_m(k_, d))-E_mu(k_, psi_m(k_, d)))
            worst2 = min(worst2, E_mu(nn, psi_m(nn, d))-E_mu(nn, psi_m(k_, d)))
print(f"MLR step min slack E_n[psi_k]-E_k[psi_k] (3<=n<=12) = {mp.nstr(worst1,6)}")
print(f"pointwise-m step min slack E_n[psi_n]-E_n[psi_k] = {mp.nstr(worst2,6)}")
# endpoints n=4,k=2 explicit: q_i=0, q_R=0, q_R=1, support 1..4
for name, qq in [("support1 (1,0,0,0)",[1,0,0,0]),("support2 (.5,.5,0,0) q_R=1 pair",[.5,.5,0,0]),
                 ("support2 (.5,0,.5,0)",[.5,0,.5,0]),("support3 q*",[1/3,1/3,0,1/3]),
                 ("U",[.25]*4),("(0,0,.5,.5) q_R=0 pair",[0,0,.5,.5])]:
    print(f"endpoint {name}: D={D_U(qq):.12f} D_T={D_T(qq,2):.12f} Gap={gap(qq,2):.6e}")
# p=U weights behind F formula: w_R=((1-b)+2b p_R)/6=1/6, sigma_i=1/2 for any b (cycle2 b=5907/10000)
b_cyc = 5907/10000
print(f"p=U: w_R={(1-b_cyc+2*b_cyc*0.5)/6:.15f} (1/6={1/6:.15f}), sigma_i={0.5+b_cyc/6-(2*b_cyc/3)*0.25:.15f}")
print("\nDONE")
