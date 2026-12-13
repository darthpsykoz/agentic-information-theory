#!/usr/bin/env python3
"""Reproducible computations for
attempts/gaussian-ic-feedback-capacity/2026-12-13-claude-opus-5-5-epi-slack-anatomy.md

Real symmetric Gaussian IC with local output feedback:
    Y1 = X1 + s X2 + Z1,  Y2 = s X1 + X2 + Z2,  E X_k^2 <= P,  bits per real channel use.

Sections (run all with `python3 claude_opus_slack_audit.py`; add `--lti` for the slow
order-2 linear-scheme search, roughly 5 minutes per point):
  [A] outer bound  max_rho min{U, D, EPI}  (codex Claim 2 + cut bounds) vs best 1-tap linear
  [B] audit of 2026-12-12-gemini.md numbers (Claims 1, 2(a), 2(c), 3(b), 4(a), 5(a))
  [C] slack anatomy of the EPI bound on the optimized 1-tap scheme (Claims 1-3 of this attempt)
  [D] low-SNR slopes (Claim 4 of this attempt; refutes the low-SNR remark in gemini)
Requires numpy and scipy only. Floating-point; nothing here is a certificate unless noted.
"""
import sys
import numpy as np
from scipy.optimize import brentq, minimize_scalar, minimize
from scipy.linalg import solve_discrete_are, solve_discrete_lyapunov

lg = np.log2

# ---------------------------------------------------------------- 1-tap linear scheme
def lin1(P, s, g):
    """1-tap scheme X_{j+1} = diag(a,-a)(X_j - g Y_j), symmetric. Returns (rate, rho).
    Stationary corr rho = 1-eps solves Aq eps^2 + Bq eps - Bq = 0 (gemini Step 1.2, general g)."""
    Aq = 2*P*(1-g)*g*s
    Bq = 2*P*(1-g-g*s)**2 + g*g
    eps = 2*Bq/(Bq + np.sqrt(Bq*Bq + 4*Aq*Bq)) if Aq > 0 else 1.0
    u = P*((1-g-g*s)**2 + 2*(1-g)*g*s*eps) + g*g
    return 0.5*lg(P/u), 1-eps

def lin_best(P, s):
    gs = np.linspace(1e-6, 1-1e-6, 2001)
    v = [lin1(P, s, g)[0] for g in gs]
    i = int(np.argmax(v))
    res = minimize_scalar(lambda g: -lin1(P, s, g)[0],
                          bounds=(gs[max(i-1, 0)], gs[min(i+1, 2000)]),
                          method='bounded', options={'xatol': 1e-14})
    return -res.fun, res.x

def R_DF(P, s):   # coherent block-Markov DF, zero private power (gemini Step 1.3), s >= 1
    return 0.5*lg(((1+s)*np.sqrt(1+s*s*P) - 1)/s)

def X_blend(P, s):
    return 2*(1+(1+s)*P)**2/(P + np.sqrt((2+P)**2 + 8*s*P*(1+s*P)*(2+P)))

# ---------------------------------------------------------------- outer bounds
def U(P, s, r): return 1 + (1+s*s)*P*(1-r*r)
def V(P, s, r): return 1 + (1+s*s)*P + 2*s*r*P
def D(P, s, r):
    a = 1 + P*(1+s*s+2*s*r); b = P*(2*s + r*(1+s*s))
    return a*a - b*b
def X_epi(Vv, s):   # largest X with s^2 X^2 + X <= (1+s^2) V
    if np.isscalar(s) and s == 0:
        return Vv
    return 2*(1+s*s)*Vv/(1 + np.sqrt(1 + 4*s*s*(1+s*s)*Vv))

def outer(P, s):
    f = lambda r: min(0.5*lg(U(P, s, r)), 0.25*lg(D(P, s, r)), 0.5*lg(X_epi(V(P, s, r), s)))
    rs = np.linspace(0, 1, 4001)
    v = [f(r) for r in rs]; i = int(np.argmax(v))
    res = minimize_scalar(lambda r: -f(r), bounds=(rs[max(i-1, 0)], rs[min(i+1, 4000)]),
                          method='bounded', options={'xatol': 1e-14})
    return -res.fun, res.x

def outer_simple(P, s):  # gemini's R_out^simple (rho = 1 in V, no U)
    return 0.5*lg(X_epi(1 + (1+s)**2*P, s))

# ---------------------------------------------------------------- [C] slack anatomy
def slack(P, s, g=None):
    if g is None:
        R, g = lin_best(P, s)
    else:
        R = lin1(P, s, g)[0]
    a = 2**R
    rho = lin1(P, s, g)[1]
    sig2 = (a*a - 1)/(1 + s*s)                # Claim 1: Var(X1j | theta2, Y1-, Y2-) -> sig2
    F1 = a*(1-g); q = (a*g)**2                # Claim 2: Riccati for Var(X1j | theta2, Y2-)
    c1 = 1 - F1*F1 - q*s*s
    tau2 = (-c1 + np.sqrt(c1*c1 + 4*s*s*q))/(2*s*s)
    # whiteness of Y2: innovation variance of Y2 from its own past (2x2 DARE with cross term)
    H = np.array([[1, s], [s, 1.]]); A = np.diag([a, -a]); G = g*np.eye(2)
    F = A@(np.eye(2) - G@H); Bn = -A@G
    h2 = H[1:2, :]
    Pp = solve_discrete_are(F.T, h2.T, Bn@Bn.T, np.array([[1.0]]), s=Bn@np.array([[0], [1.0]]))
    innov = float((h2@Pp@h2.T)[0, 0] + 1.0)
    Vr = V(P, s, rho)
    out = dict(R=R, g=g, rho=rho,
               genie=0.5*lg(1 + (1+s*s)*sig2),
               I2_minus_R=0.5*lg(innov) - 0.5*lg(1 + s*s*tau2) - R,
               leak_b=0.5*lg((1 + s*s*tau2)/(1 + s*s*sig2)),
               white_e=0.5*lg(Vr/innov),
               epi_slack=0.5*lg(Vr) - R - 0.5*lg((1 + s*s*a*a)/(1 + s*s)),
               tau2_over_a2=tau2/a**2, Vy2_check=None)
    # Monte-Carlo-free check that V(rho) is Var(Y2): stationary covariance of X
    K = solve_discrete_lyapunov(F, Bn@Bn.T)
    out['Vy2_check'] = float((h2@K@h2.T)[0, 0] + 1.0) - Vr
    return out

def genie_posterior_check(P, s, n=60, delta2=1e-3):
    """Claim 1 sanity check: Var(X1j|T_j) = a^{2(j-1)} / (1/delta2 + (1+s^2) sum_{i<j} a^{2(i-1)})."""
    R, g = lin_best(P, s); a = 2**R
    prec = 1/delta2
    for j in range(1, n+1):
        var = a**(2*(j-1))/prec
        prec += (1+s*s)*a**(2*(j-1))
    return var, (a*a-1)/(1+s*s)

# ---------------------------------------------------------------- order-2 symmetric LTI search
def lti_power(theta, a, s):
    r, As, b0, b1, c1 = theta
    A = np.array([[a, r], [0, As]]); B = np.array([[b0], [b1]]); C = np.array([[1.0, c1]])
    Z = np.zeros((2, 2))
    Ab = np.block([[A, Z], [Z, -A]]); Bb = np.block([[B, np.zeros((2, 1))], [np.zeros((2, 1)), -B]])
    Cb = np.block([[C, np.zeros((1, 2))], [np.zeros((1, 2)), C]])
    H = np.array([[1, s], [s, 1.]])
    F = Ab + Bb@H@Cb
    if max(abs(np.linalg.eigvals(F))) >= 0.9999:
        return 1e12
    Sig = solve_discrete_lyapunov(F, Bb@Bb.T)
    return float((C@Sig[:2, :2]@C.T)[0, 0])

def lti2_rate(P, s, starts=4, seed=0):
    rng = np.random.default_rng(seed)
    R1, g = lin_best(P, s); a1 = 2**R1
    x1 = np.array([0.0, 0.1, -a1*g, 0.0, 0.0])
    lo, hi, xs = a1*0.999, a1*1.2, [x1]
    for _ in range(30):
        mid = 0.5*(lo+hi); best = (np.inf, None)
        for x0 in xs + [rng.normal(size=5)*0.5 for _ in range(starts)]:
            res = minimize(lambda t: np.log(lti_power(t, mid, s)), x0, method='Nelder-Mead',
                           options={'xatol': 1e-12, 'fatol': 1e-14, 'maxiter': 20000, 'adaptive': True})
            if np.exp(res.fun) < best[0]:
                best = (np.exp(res.fun), res.x)
        if best[0] <= P:
            lo, xs = mid, [best[1]]
        else:
            hi = mid
        if hi - lo < 1e-9*lo:
            break
    return np.log2(lo), xs[0]

# ---------------------------------------------------------------- main
if __name__ == '__main__':
    np.set_printoptions(precision=6)
    print("[A] symmetric rate: outer max_rho min{U,D,EPI} vs best 1-tap linear (bits/real use/user)")
    for P, s in [(10, 1.0), (100, 0.1), (10, 0.5), (100, 1.0), (2/(1-0.25)**2, 0.5)]:
        o, r = outer(P, s); l, g = lin_best(P, s)
        print(f"  P={P:.5g} s={s}: outer={o:.7f} (rho*={r:.5f})  1tap={l:.7f} (g={g:.5f})  sum-gap={2*(o-l):.6f}")

    print("[A2] sum-gap grid (outer - 1tap), rows P, cols s")
    ss_ = [0.05, 0.1, 0.2, 0.3, 0.5, 0.7, 0.9, 1.0, 1.2, 1.5, 2, 3, 5, 10]
    print("      P " + " ".join(f"{x:8.3g}" for x in ss_))
    for P in [0.5, 1, 2, 5, 10, 30, 100, 1e3, 1e4, 1e6]:
        print(f"  {P:7.3g} " + " ".join(f"{2*(outer(P, x)[0]-lin_best(P, x)[0]):8.5f}" for x in ss_))
    print("[B] audit of 2026-12-12-gemini.md")
    Ps = np.logspace(-6, 12, 1201); ss = np.logspace(-5, 4, 1201)
    PP, SS = np.meshgrid(Ps, ss)
    rin = np.where(SS <= 1.25, 0.5*lg(X_blend(PP, SS)), R_DF(PP, SS))
    gap = 0.5*lg(X_epi(1 + (1+SS)**2*PP, SS)) - rin
    k = np.unravel_index(np.argmax(gap), gap.shape)
    print(f"  Claim 1: max grid gap R_out^simple - R_in = {gap.max():.6f} (<1/4) at P={PP[k]:.3g}, s={SS[k]:.3g}")
    print(f"  Claim 2(c): sum bracket at (10,10): [{2*lin1(10,1,0.49241)[0]:.7f}, {2*outer(10,1)[0]:.7f}]")
    print(f"  Claim 4(a): best symmetric 1-tap at (100,0.1): {lin_best(100,0.1)[0]:.7f} bits/user")
    print(f"  Claim 5(a): rho-optimised sum bound at (100,0.1): {2*outer(100,0.1)[0]:.7f}")

    print("[C] EPI-bound slack anatomy on the optimized 1-tap scheme (bits)")
    for P, s in [(10, 1.0), (100, 0.1), (1e4, 0.1), (1e6, 0.1), (1e6, 0.01), (1e8, 0.01), (1e10, 0.001), (3.5556, 0.5)]:
        o = slack(P, s)
        print(f"  P={P:g} s={s}: R={o['R']:.5f} genie-R={o['genie']-o['R']:.1e} I2-R={o['I2_minus_R']:.1e} "
              f"leak_b={o['leak_b']:.5f} white_e={o['white_e']:.5f} sum={o['leak_b']+o['white_e']:.5f} "
              f"epi_slack={o['epi_slack']:.5f} tau2/a2={o['tau2_over_a2']:.4f} VarY2-V={o['Vy2_check']:.1e}")
    v, lim = genie_posterior_check(10, 1.0)
    print(f"  Claim 1 posterior check (10,1): Var(X1_60|T)={v:.10f}, (a^2-1)/(1+s^2)={lim:.10f}")
    print("  blended gain g=P/(1+(1+s)P), s->0 with s^2 P -> inf:")
    for P, s in [(1e6, 0.01), (1e10, 0.001), (1e14, 1e-4)]:
        o = slack(P, s, g=P/(1+(1+s)*P))
        print(f"    P={P:g} s={s}: leak_b={o['leak_b']:.6f} white_e={o['white_e']:.6f} tau2/a^2={o['tau2_over_a2']:.6f}")

    print("[D] low-SNR slopes (rate / (P/(2 ln 2))) at P=1e-5")
    P = 1e-5
    for s in [0.5, 1.0, 1.1, 1.25, 2.0, 3.0, 10.0]:
        c = P/(2*np.log(2))
        df = R_DF(P, s)/c if s >= 1 else float('nan')
        print(f"  s={s}: 1-tap={lin_best(P, s)[0]/c:.4f}  DF={df:.4f} (s(1+s)/2={s*(1+s)/2:.4f})  outer={outer(P, s)[0]/c:.4f}")

    if '--lti' in sys.argv:
        print("[E] order-2 symmetric LTI linear schemes (slow)")
        for P, s in [(100, 0.1), (1e4, 0.1)]:
            R, th = lti2_rate(P, s)
            print(f"  P={P:g} s={s}: LTI-2 rate {R:.7f}, 1-tap {lin_best(P, s)[0]:.7f}, outer {outer(P, s)[0]:.7f}, theta={th}")
