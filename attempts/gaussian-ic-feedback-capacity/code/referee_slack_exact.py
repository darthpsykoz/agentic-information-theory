#!/usr/bin/env python3
"""Independent referee check of Claims 1-3 of
attempts/gaussian-ic-feedback-capacity/2026-12-13-claude-opus-5-5-epi-slack-anatomy.md

Method (independent of the attempt's code): every random variable of a one-tap linear
feedback scheme is a linear form in the base vector (theta1, theta2, Z1_1..n, Z2_1..n),
which has diagonal covariance.  Conditional variances are computed by exact Gram-Schmidt
projection in that metric, in mpmath at 80 digits, over a finite horizon n.  Nothing uses
the Riccati / DARE / closed-form expressions of the attempt; those are only compared at the end.

Scheme (general, not necessarily symmetric):
  Y1 = X1 + s X2 + Z1,  Y2 = t X1 + X2 + Z2,
  X_{k,j+1} = a_k (X_{k,j} - g_k Y_{k,j}),  X_{k,1} = theta_k ~ N(0, d2).
a_k is chosen (by bisection, using a high-precision Lyapunov iteration of the stationary
covariance) so that the stationary power equals P_k -- an independent re-derivation of the
power constraint rather than the gemini/attempt closed form.

Prints, for each test point, at the horizon j = n:
  genie   = 1/2 log2(1+(1+t^2) Var(X1j | th2, Y1^{j-1}, Y2^{j-1}))       vs log2|a1|
  leak    = 1/2 log2 Var(Y2j|th2,Y2^-) / Var(Y2j|th2,Y1^-,Y2^-)            vs Lambda_b closed form
  I2      = 1/2 log2 Var(Y2j|Y2^-) / Var(Y2j|th2,Y2^-)                      vs log2|a2|
  white   = 1/2 log2 Var(Y2j) / Var(Y2j|Y2^-)
  slack   = 1/2 log2 V2 - R2 - f_t(R1)  (EPI-bound slack, V2 = stationary Var(Y2))
and the identity slack = leak + white (+ I2 - R2).
"""
import mpmath as mp

import os
mp.mp.dps = int(os.environ.get('DPS', '80'))   # need dps >> n*log10(a^2) for long horizons
LOG2 = mp.log(2)
def lg(x): return mp.log(x) / LOG2


def stationary_power(a1, a2, g1, g2, s, t, iters=4000):
    """Stationary second moments of (X1, X2) for the closed loop, by iterating the
    covariance recursion S <- F S F^T + B B^T (F stable is checked)."""
    F = mp.matrix([[a1*(1-g1), -a1*g1*s], [-a2*g2*t, a2*(1-g2)]])
    B = mp.matrix([[-a1*g1, 0], [0, -a2*g2]])
    ev = mp.eig(F)[0]
    if max(abs(e) for e in ev) >= 1:
        return None
    S = mp.zeros(2, 2)
    BB = B*B.T
    for _ in range(iters):
        Sn = F*S*F.T + BB
        if mp.norm(Sn - S) < mp.mpf(10)**(-60):
            S = Sn
            break
        S = Sn
    return S


def a_for_power(P, g, s, sym_sign=-1):
    """Symmetric case: a1 = a, a2 = sym_sign*a, g1=g2=g, s=t. Find a with stationary power P."""
    lo, hi = mp.mpf(1), mp.mpf(1)
    while True:
        S = stationary_power(hi, sym_sign*hi, g, g, s, s)
        if S is None or S[0, 0] > P:
            break
        lo, hi = hi, hi*2
    for _ in range(200):
        mid = (lo+hi)/2
        S = stationary_power(mid, sym_sign*mid, g, g, s, s)
        if S is not None and S[0, 0] <= P:
            lo = mid
        else:
            hi = mid
    return lo, stationary_power(lo, sym_sign*lo, g, g, s, s)


class Proj:
    """Incremental orthogonal projection in R^dim with diagonal metric w."""
    def __init__(self, w):
        self.w, self.basis = w, []
    def ip(self, u, v):
        return mp.fsum(u[i]*v[i]*self.w[i] for i in range(len(u)))
    def resid(self, v):
        r = list(v)
        for e in self.basis:
            c = self.ip(r, e)
            r = [r[i]-c*e[i] for i in range(len(r))]
        return r
    def cvar(self, v):
        r = self.resid(v)
        return self.ip(r, r)
    def add(self, v):
        r = self.resid(v)
        nr = mp.sqrt(self.ip(r, r))
        if nr > mp.mpf(10)**(-(mp.mp.dps-10)):
            self.basis.append([x/nr for x in r])


def run(P, s, g, n=40, d2=mp.mpf(1)):
    P, s, g = mp.mpf(P), mp.mpf(s), mp.mpf(g)
    t = s
    a, Sst = a_for_power(P, g, s)
    a1, a2, g1, g2 = a, -a, g, g
    dim = 2 + 2*n
    w = [d2, d2] + [mp.mpf(1)]*(2*n)
    def e(i):
        v = [mp.mpf(0)]*dim; v[i] = mp.mpf(1); return v
    def add(u, v, c=1): return [u[i]+c*v[i] for i in range(dim)]
    def sc(c, u): return [c*x for x in u]
    X1, X2 = e(0), e(1)
    J = Proj(w)                     # (th2, Y1^-, Y2^-)
    K = Proj(w)                     # (th2, Y2^-)
    L = Proj(w)                     # (Y2^-)
    J.add(e(1)); K.add(e(1))
    out = None
    for j in range(1, n+1):
        Z1, Z2 = e(2+(j-1)), e(2+n+(j-1))
        Y1 = add(add(X1, X2, s), Z1)
        Y2 = add(add(sc(t, X1), X2), Z2)
        if j == n:
            v_T = J.cvar(X1)
            vY2_T = J.cvar(Y2)
            vY2_K = K.cvar(Y2)
            vY2_L = L.cvar(Y2)
            vY2 = Proj(w).cvar(Y2)
            vX1_K = K.cvar(X1)
            out = dict(a=a, v_T=v_T, vY2_T=vY2_T, vY2_K=vY2_K, vY2_L=vY2_L, vY2=vY2, vX1_K=vX1_K)
        J.add(Y1); J.add(Y2); K.add(Y2); L.add(Y2)
        X1 = sc(a1, add(X1, Y1, -g1))
        X2 = sc(a2, add(X2, Y2, -g2))
    # closed forms of the attempt
    sig2 = (a*a-1)/(1+t*t)
    F1 = a*(1-g); q = (a*g)**2
    c1 = 1-F1*F1-q*t*t
    tau2 = (-c1+mp.sqrt(c1*c1+4*t*t*q))/(2*t*t)
    R = lg(abs(a))
    fR = lg((1+t*t*a*a)/(1+t*t))/2
    o = out
    genie = lg(1+(1+t*t)*o['v_T'])/2
    leak = lg(o['vY2_K']/o['vY2_T'])/2
    I2 = lg(o['vY2_L']/o['vY2_K'])/2
    white = lg(o['vY2']/o['vY2_L'])/2
    V2 = 1 + t*t*Sst[0, 0] + Sst[1, 1] + 2*t*Sst[0, 1]
    slack = lg(V2)/2 - R - fR
    rho = Sst[0, 1]/Sst[0, 0]
    print(f"P={mp.nstr(P,6)} s={mp.nstr(s,6)} g={mp.nstr(g,8)} n={n}: a^2={mp.nstr(a*a,12)} R=log2 a={mp.nstr(R,12)} rho={mp.nstr(rho,10)}")
    print(f"   genie-R          = {mp.nstr(genie-R,5)}   [Var(X1|T)={mp.nstr(o['v_T'],12)} vs sigma^2={mp.nstr(sig2,12)}]")
    print(f"   Var(X1|th2,Y2^-) = {mp.nstr(o['vX1_K'],12)} vs tau^2 (Riccati root) = {mp.nstr(tau2,12)}")
    lamb = lg((1+t*t*tau2)/(1+t*t*sig2))/2
    print(f"   leak             = {mp.nstr(leak,12)} vs Lambda_b closed form = {mp.nstr(lamb,12)}")
    print(f"   I2-R             = {mp.nstr(I2-R,5)};  white = {mp.nstr(white,12)}")
    print(f"   V2 - Var(Y2_n)   = {mp.nstr(V2-o['vY2'],5)}")
    print(f"   EPI slack = {mp.nstr(slack,12)}; leak+white+(I2-R) = {mp.nstr(leak+white+(I2-R),12)}")
    return dict(R=R, leak=leak, white=white, slack=slack, rho=rho)


def lambda_b_blend(P, s):
    """Closed-form Lambda_b for the blended gain (attempt Claim 3), high precision, using the
    gemini closed form a^2 = X_blend (re-derived independently in referee_lowsnr_and_limits.py)."""
    P, s = mp.mpf(P), mp.mpf(s)
    g = P/(1+(1+s)*P)
    a2 = 2*(1+(1+s)*P)**2/(P+mp.sqrt((2+P)**2+8*s*P*(1+s*P)*(2+P)))
    a = mp.sqrt(a2)
    sig2 = (a2-1)/(1+s*s)
    F1 = a*(1-g); q = a2*g*g
    c1 = 1-F1*F1-q*s*s
    tau2 = (-c1+mp.sqrt(c1*c1+4*s*s*q))/(2*s*s)
    return lg((1+s*s*tau2)/(1+s*s*sig2))/2, tau2/a2, s*s*a2


if __name__ == '__main__':
    import sys
    if len(sys.argv) == 5:   # single case: P s g n  (used for the slowly mixing non-optimised gains)
        run(sys.argv[1], sys.argv[2], mp.mpf(sys.argv[3]), n=int(sys.argv[4]))
        sys.exit(0)
    print("[1] finite-horizon exact Gaussian projections vs the attempt's closed forms")
    # optimised gains from the attempt's [A] output, plus the blended gain and an arbitrary gain
    for P, s, g in [(10, 1, '0.49241'), (100, '0.1', '0.91838'), (100, '0.1', '0.5'),
                    (1e4, '0.1', '0.9'), ('3.5555555555555556', '0.5', '0.6153846153846154')]:
        run(P, s, mp.mpf(g), n=40)
    print("[2] blended gain g=P/(1+(1+s)P) along s = P^(-1/3) (so s->0, s^2 P = P^(1/3) -> inf)")
    for k in [6, 12, 24, 48, 96]:
        P = mp.mpf(10)**k; s = P**(-mp.mpf(1)/3)
        lb, r, s2a2 = lambda_b_blend(P, s)
        print(f"   P=1e{k}: Lambda_b={mp.nstr(lb,15)}  tau^2/a^2={mp.nstr(r,15)}  s^2a^2={mp.nstr(s2a2,6)}  0.5-Lambda_b={mp.nstr(0.5-lb,4)}")
    print("[3] per-user gap R_out^simple - R_blend along the same path (-> 1/4?)")
    for k in [6, 12, 24, 48, 96]:
        P = mp.mpf(10)**k; s = P**(-mp.mpf(1)/3)
        V = 1+(1+s)**2*P
        Xe = 2*(1+s*s)*V/(1+mp.sqrt(1+4*s*s*(1+s*s)*V))
        Xb = 2*(1+(1+s)*P)**2/(P+mp.sqrt((2+P)**2+8*s*P*(1+s*P)*(2+P)))
        print(f"   P=1e{k}: gap = {mp.nstr(lg(Xe/Xb)/2, 15)}")
