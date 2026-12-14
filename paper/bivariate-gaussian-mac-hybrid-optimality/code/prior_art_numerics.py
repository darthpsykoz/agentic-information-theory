"""Floating-point evaluation (numpy/scipy; NOT certified) of the published bounds that the
manuscript compares against, at the benchmark P/N = 5, rho = 1/2, sigma^2 = 1 (Table I), and of
the SNR thresholds of Table II.

Bounds evaluated (equation numbers refer to Lapidoth--Tinguely, IEEE T-IT 56(6), 2010):
  * LT Cor. IV.1 outer bound            sqrt((1-rho^2)N/(2P(1+rho)+N))
  * LT Cor. IV.2 separation             sqrt(N(N+2P(1-rho^2)))/(2P+N)
  * LT Cor. IV.3 uncoded distortion     (P(1-rho^2)+N)/(2P(1+rho)+N)
  * LT Cor. IV.4 vector quantizer       optimized over the rate R
  * LT Cor. IV.7 superposition scheme   optimized over (alpha, R), formulas as printed on p. 2725
  * best SYMMETRIC linear-Gaussian hybrid code analysed with Minero-Lim-Kim Theorem 1
        U_i = sqrt(q) S_i + W_i,  X_i = c S_i + d W_i,  c^2 + d^2 <= P,
    optimized over (q, c, d) by multi-start SLSQP (sum and individual conditions, non-strict)
  * the exact value D* = F(t*) = 1/sqrt(22) + 1/132 of the manuscript's Theorem 3.
Thresholds (Table II): LT uncoded threshold rho/(1-rho^2); the root p_unc of T^2 = aC/b
(uncoded optimality limit of the manuscript's Corollary 1); p_q = 2/((1+rho)^2(1-rho)) - 1/2.

Run: python3 prior_art_numerics.py > prior_art_numerics_output.txt   (about 1 minute)
"""
import numpy as np
from scipy.optimize import minimize, brentq, minimize_scalar

P, N, rho = 5.0, 1.0, 0.5
a, b = 1 + rho, 1 - rho


def lt_iv1(P, rho):
    return np.sqrt((1 - rho**2)*N/(2*P*(1 + rho) + N))


def lt_iv2(P, rho):
    return np.sqrt(N*(N + 2*P*(1 - rho**2)))/(2*P + N)


def lt_iv3(P, rho):
    return (P*(1 - rho**2) + N)/(2*P*(1 + rho) + N)


def lt_iv4(P, rho):
    def rate_slack(R):
        x = 2**(-2*R); rt = rho*(1 - x)
        return 0.25*np.log2((2*P*(1 + rt) + N)/(N*(1 - rt**2))) - R
    Rmax = brentq(rate_slack, 1e-9, 20)
    def D(R):
        x = 2**(-2*R)
        return x*(1 - rho**2*(1 - x))/(1 - rho**2*(1 - x)**2)
    # D is decreasing in R on the feasible set; scan to be safe
    Rs = np.linspace(1e-6, Rmax*(1 - 1e-12), 20001)
    return min(D(R) for R in Rs)


def lt_iv7_value(alpha, R, P, rho, s2=1.0):
    x = 2**(-2*R); k1 = s2*(1 - x)
    num = P - alpha**2*s2*x
    if num < 0:
        return None
    beta = np.sqrt(num/(s2*(1 - x))) - alpha
    rt = rho*(1 - x)
    k2 = s2*rho*(1 - x)**2
    k3 = (alpha + beta + alpha*rho)*k1 + beta*k2
    c1, c2 = k1, rho*k1
    c3 = (alpha*s2 + beta*k1)*(1 + rho)
    k4 = 2*alpha*c3 + 2*beta*k3 + N
    K = np.array([[k1, k2, k3], [k2, k1, k3], [k3, k3, k4]])
    cvec = np.array([c1, c2, c3])
    D = s2 - cvec @ np.linalg.solve(K, cvec)
    nu1 = s2*x*(1 - rho*rt)/(1 - rt**2)
    nu3 = s2*rho*x**2/(1 - rt**2)
    betap = alpha*(1 + rho*x*(1 - rt)/(1 - rt**2)) + beta
    Np = 2*alpha**2*(nu1 + nu3) + N
    slack = 0.25*np.log2((2*betap**2*k1*(1 + rt) + Np)/(Np*(1 - rt**2))) - R
    return D, slack


def lt_iv7(P, rho):
    best = (np.inf, None)
    for R in np.linspace(0.02, 3.0, 300):
        amax = np.sqrt(P/2**(-2*R))
        for al in np.linspace(0, amax, 300):
            out = lt_iv7_value(al, R, P, rho)
            if out is None:
                continue
            D, s = out
            if s >= 0 and D < best[0]:
                best = (D, (al, R))
    # local refinement
    al0, R0 = best[1]
    def obj(z):
        out = lt_iv7_value(z[0], z[1], P, rho)
        return 1e3 if out is None else out[0]
    cons = [{'type': 'ineq', 'fun': lambda z: (lt_iv7_value(z[0], z[1], P, rho) or (0, -1))[1]}]
    res = minimize(obj, [al0, R0], constraints=cons, method='SLSQP',
                   bounds=[(0, None), (1e-4, 5)], options={'ftol': 1e-15, 'maxiter': 500})
    if res.success and lt_iv7_value(*res.x, P, rho)[1] >= -1e-12:
        return min(best[0], res.fun), res.x
    return best[0], best[1]


# ---- generic Gaussian evaluation of a linear hybrid code; basis (S1,S2,W1,W2,Z) ----
def evaluate(q1, c1, d1, q2, c2, d2, r):
    Sig = np.diag([1., 1, 1, 1, 1]); Sig[0, 1] = Sig[1, 0] = r
    U1 = np.array([np.sqrt(q1), 0, 1, 0, 0]); U2 = np.array([0, np.sqrt(q2), 0, 1, 0])
    Y = np.array([c1, c2, d1, d2, 1.]); S1 = np.array([1., 0, 0, 0, 0]); S2 = np.array([0, 1., 0, 0, 0])
    def cc(X, O):
        X, O = np.atleast_2d(X), np.atleast_2d(O)
        Sxo = X @ Sig @ O.T
        return X @ Sig @ X.T - Sxo @ np.linalg.solve(O @ Sig @ O.T, Sxo.T)
    D1 = cc(S1, [U1, U2, Y])[0, 0]; D2 = cc(S2, [U1, U2, Y])[0, 0]
    sumslack = -np.log(np.linalg.det(cc([U1, U2], [Y])))          # >= 0 needed
    i1 = -np.log(cc(U1, [U2, Y])[0, 0]); i2 = -np.log(cc(U2, [U1, Y])[0, 0])
    return D1, D2, sumslack, i1, i2


def best_symmetric(P, r, starts=60, seed=1):
    rng = np.random.default_rng(seed)
    def obj(z):
        q, c, d = z
        return evaluate(q, c, d, q, c, d, r)[0]
    cons = [{'type': 'ineq', 'fun': lambda z: P - z[1]**2 - z[2]**2},
            {'type': 'ineq', 'fun': lambda z: evaluate(z[0], z[1], z[2], z[0], z[1], z[2], r)[2]},
            {'type': 'ineq', 'fun': lambda z: evaluate(z[0], z[1], z[2], z[0], z[1], z[2], r)[3]}]
    best = (np.inf, None)
    for _ in range(starts):
        z0 = [rng.uniform(0.01, 5), rng.uniform(0, np.sqrt(P)), rng.uniform(-1, 1)*np.sqrt(P)]
        try:
            res = minimize(obj, z0, constraints=cons, method='SLSQP', bounds=[(1e-9, 50), (-5, 5), (-5, 5)],
                           options={'ftol': 1e-15, 'maxiter': 1000})
        except Exception:
            continue
        z = res.x
        e = evaluate(z[0], z[1], z[2], z[0], z[1], z[2], r)
        if min(e[2], e[3]) > -1e-10 and z[1]**2 + z[2]**2 <= P + 1e-10 and e[0] < best[0]:
            best = (e[0], z)
    return best


def Fstar(P, r):
    a, b = 1 + r, 1 - r; C = a*(1 + 2*P); T = 1 + 2*a*P
    if T**2 <= a*C/b:
        return (1 + a*b*P)/T
    return np.sqrt(a*b/C) + b*r/(2*C)


if __name__ == "__main__":
    print("Benchmark P/N = 5, rho = 1/2, sigma^2 = N = 1  (floating point)")
    print("  LT Cor IV.1 outer bound          : %.10f" % lt_iv1(P, rho))
    print("  LT Cor IV.3 uncoded              : %.10f" % lt_iv3(P, rho))
    print("  LT Cor IV.2 separation           : %.10f" % lt_iv2(P, rho))
    print("  LT Cor IV.4 vector quantizer     : %.10f" % lt_iv4(P, rho))
    v7, arg7 = lt_iv7(P, rho)
    print("  LT Cor IV.7 superposition        : %.10f   (alpha, R) = %s" % (v7, np.round(arg7, 6)))
    vs, zs = best_symmetric(P, rho)
    print("  best symmetric hybrid (MLK)      : %.10f   (q, c, d) = %s" % (vs, np.round(zs, 6)))
    ex = 1/np.sqrt(22) + 1/132
    print("  exact D* = 1/sqrt(22) + 1/132    : %.10f" % ex)
    print("  F(t*) (outer bound, this paper)  : %.10f" % Fstar(P, rho))
    print("  gap symmetric-hybrid minus D*    : %.3e" % (vs - ex))
    print("  gap LT Cor IV.7 minus D*         : %.3e" % (v7 - ex))
    print()
    print("Thresholds: rho, LT rho/(1-rho^2), p_unc (T^2 = aC/b), p_q = 2/((1+rho)^2(1-rho)) - 1/2")
    for r in [0.01, 0.1, 0.25, 0.3, 0.5, 0.7, 0.75, 0.9]:
        a_, b_ = 1 + r, 1 - r
        g = lambda p: (1 + 2*a_*p)**2 - a_*a_*(1 + 2*p)/b_
        pu = brentq(g, 1e-12, 1e4)
        print("  %.2f  %.5f  %.5f  %.5f" % (r, r/(1 - r*r), pu, 2/(a_*a_*b_) - 0.5))
    print("  check: p_unc(1/2) = (1+sqrt(15))/6 =", (1 + np.sqrt(15))/6)
    print()
    print("Uncoded vs best symmetric hybrid just above p_unc(1/2) = 0.8121639 (rho = 1/2):")
    for pv in [0.80, 0.8125, 0.815, 0.82, 0.85, 0.9, 1.0]:
        vs_, zs_ = best_symmetric(pv, 0.5, starts=40)
        un = lt_iv3(pv, 0.5)
        print("  p=%.4f  uncoded=%.10f  best symmetric=%.10f  diff=%+.3e  F(t*)=%.10f" % (pv, un, vs_, vs_ - un, Fstar(pv, 0.5)))
