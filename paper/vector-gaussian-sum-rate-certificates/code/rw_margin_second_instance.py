"""Second instance of Example 1: margin over the boundary portion settled by Rahman-Wagner.

Instance (d1 = 2, d2 = 1, source already in the coordinates of Rahman-Wagner 2012, Sec. 6):
    Sigma = [[1,0,rho],[0,1,0],[rho,0,1]],  rho^2 = 19/20,
    D1 = [[1/2, 3/10], [3/10, 4/5]]  (coupling b = 3/10),   D2 = 2/5.

What the script does (rates in nats):
  1. EXACT (rational): 0 < D1 <= Sigma_11, D2 <= 1, phi_1(D1) > D2 and det(phi_2(D2) - D1) < 0,
     i.e. (D1, D2) is in the Wang-Chen regime D_3; the (2,2) entry of D1 is <= 1 and b != 0, so the
     portion settled by Rahman-Wagner Lemma 6(c) is empty (same argument as for the first instance).
  2. Gaussian Berger-Tung minimum sum rate R_BT.  For helper precision b2 the problem in encoder 1's
     error covariance X = Cov(X_1 | U_1, U_2) is convex (max log det X subject to X <= S_11(b2),
     X <= D1, and the scalar constraint E_22 <= D2, which is linear in X_aa); an outer golden-section
     search over b2 gives the minimum.  The resulting point (b2, X) is rounded to rationals, shrunk
     slightly, and its feasibility is checked EXACTLY; its sum rate, evaluated in 50-digit decimal
     arithmetic, is a certified UPPER bound on R_BT (and hence on R_sum).  A second, independent
     solver (convex-concave procedure on the full program, as in example_d3.py) cross-checks R_BT.
  3. Rahman-Wagner Lemma 6(a) portion (modelled as in referee2/rw_positioning.py): for helper rate r
     the one-helper optimum of encoder 1 is X*(r) = S^{1/2} U min(Lam, I) U^T S^{1/2}, where
     S^{-1/2} D1 S^{-1/2} = U Lam U^T (Hadamard's inequality shows this is the unique max-det matrix
     below both S = S_11(r) and D1), with rate R1(r) = -1/2 sum log min(lam_i, 1).  R2* is the least r
     at which X*(r) also meets D2; the least sum rate on the settled portion is
     V_a = min_{r >= R2*} [R1(r) + r].  All of this is closed form and is evaluated in 50-digit
     arithmetic.  R1 is nonincreasing in r (S_11(r) decreases), which gives a grid LOWER bound on V_a
     given R2* >= r_lo.  The only step that is not certified is that X*(r) violates D2 for every
     r < r_lo: this is checked on a grid of spacing 1e-4 and by bisection, not by interval arithmetic.
Output: rw_margin_second_instance.out.  This is a numerical illustration of positioning against
prior work; no theorem of the paper depends on it.
Usage: python3 rw_margin_second_instance.py
"""
from fractions import Fraction as Fr
from decimal import Decimal as Dm, getcontext
import numpy as np, cvxpy as cp, warnings, os, sys
warnings.filterwarnings('ignore')
getcontext().prec = 50

RHO2 = Fr(19, 20); A11, B12, C22 = Fr(1, 2), Fr(3, 10), Fr(4, 5); D2 = Fr(2, 5)

def psd2(m):  # exact test for a symmetric 2x2 rational matrix [[p,q],[q,r]] >= 0
    p, q, r = m
    return p >= 0 and r >= 0 and p * r - q * q >= 0

# ---------- 1. exact regime checks ----------
def exact_checks():
    a, b, c, d, rs = A11, B12, C22, D2, RHO2
    ok = {}
    ok['D1 > 0'] = a > 0 and a * c - b * b > 0
    ok['D1 <= Sigma_11 = I'] = psd2((1 - a, -b, 1 - c))
    ok['0 < D2 <= 1'] = 0 < d <= 1
    phi1 = 1 - rs * (1 - a)
    ok['phi1(D1) = %s > D2' % phi1] = phi1 > d
    M = (1 - rs * (1 - d) - a, -b, 1 - c)
    det = M[0] * M[2] - M[1] ** 2
    ok['det(phi2(D2) - D1) = %s < 0 (indefinite)' % det] = det < 0
    ok['Lemma 6(c) vacuous: (2,2) entry of D1 <= 1 and b != 0'] = c <= 1 and b != 0
    return ok

# ---------- 2. R_BT ----------
def inner(b2, xcon=True):
    rs = float(RHO2); v = 1 / (1 + b2); sa = 1 - rs + rs * v
    S = np.diag([sa, 1.0]); D1 = np.array([[float(A11), float(B12)], [float(B12), float(C22)]])
    X = cp.Variable((2, 2), PSD=True)
    cons = [S - X >> 0, D1 - X >> 0]
    if xcon: cons.append(v - rs * v ** 2 * (sa - X[0, 0]) / sa ** 2 <= float(D2))
    p = cp.Problem(cp.Maximize(cp.log_det(X)), cons)
    p.solve(solver='CLARABEL', tol_gap_abs=1e-12, tol_gap_rel=1e-12, tol_feas=1e-12)
    return 0.5 * np.log(1 + b2) + 0.5 * np.log(sa) - 0.5 * p.value, X.value

def golden(f, lo, hi, n=80):
    g = (np.sqrt(5) - 1) / 2; x1 = hi - g * (hi - lo); x2 = lo + g * (hi - lo); f1 = f(x1); f2 = f(x2)
    for _ in range(n):
        if f1 < f2: hi, x2, f2 = x2, x1, f1; x1 = hi - g * (hi - lo); f1 = f(x1)
        else: lo, x1, f1 = x1, x2, f2; x2 = lo + g * (hi - lo); f2 = f(x2)
    return (lo + hi) / 2

def rbt_upper():
    grid = np.linspace(0.0, 4.0, 81); vals = [inner(b)[0] for b in grid]; i = int(np.argmin(vals))
    b2 = golden(lambda b: inner(b)[0], grid[max(i - 1, 0)], grid[min(i + 1, 80)])
    val, X = inner(b2)
    # rationalise and certify feasibility exactly
    b2q = Fr(b2).limit_denominator(10 ** 12)
    shrink = Fr(1) - Fr(1, 10 ** 9)
    Xq = [Fr(float(X[0, 0])).limit_denominator(10 ** 14) * shrink,
          Fr(float((X[0, 1] + X[1, 0]) / 2)).limit_denominator(10 ** 14) * shrink,
          Fr(float(X[1, 1])).limit_denominator(10 ** 14) * shrink]
    v = 1 / (1 + b2q); sa = 1 - RHO2 + RHO2 * v
    feas = {'X > 0': Xq[0] > 0 and Xq[0] * Xq[2] - Xq[1] ** 2 > 0,
            'X <= S_11(b2)': psd2((sa - Xq[0], -Xq[1], 1 - Xq[2])),
            'X <= D1': psd2((A11 - Xq[0], B12 - Xq[1], C22 - Xq[2])),
            'E_22 <= D2': v - RHO2 * v * v * (sa - Xq[0]) / (sa * sa) <= D2}
    detX = Xq[0] * Xq[2] - Xq[1] ** 2
    dm = lambda q: Dm(q.numerator) / Dm(q.denominator)
    ub = (dm(1 + b2q).ln() + dm(sa).ln() - dm(detX).ln()) / 2
    rhelper = dm(1 + b2q).ln() / 2
    return val, ub, feas, rhelper, b2q

def rbt_dca():
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from example_d3 import best
    rho = float(RHO2) ** 0.5
    S = np.array([[1, 0, rho], [0, 1, 0], [rho, 0, 1.0]])
    D1 = np.array([[float(A11), float(B12)], [float(B12), float(C22)]])
    (B, f), fs = best(S, 2, D1, np.array([[float(D2)]]), 20, np.random.default_rng(2))
    return f / 2, fs.max() / 2 - f / 2, B

# ---------- 3. Rahman-Wagner Lemma 6(a) portion, closed form in 50 digits ----------
def onehelper(r):
    r = Dm(r); rs = Dm(RHO2.numerator) / Dm(RHO2.denominator)
    v = (-2 * r).exp(); sa = 1 - rs + rs * v
    a, b, c, d = [Dm(q.numerator) / Dm(q.denominator) for q in (A11, B12, C22, D2)]
    # D' = S^{-1/2} D1 S^{-1/2}, S = diag(sa, 1)
    p, q, s_ = a / sa, b / sa.sqrt(), c
    tr, dt = p + s_, p * s_ - q * q
    disc = ((p - s_) ** 2 + 4 * q * q).sqrt()
    l1, l2 = (tr - disc) / 2, (tr + disc) / 2
    m1, m2 = min(l1, Dm(1)), min(l2, Dm(1))
    # unit eigenvector u1 of D' for l1 (q != 0 here)
    u = (q, l1 - p); nu = (u[0] ** 2 + u[1] ** 2).sqrt(); u = (u[0] / nu, u[1] / nu)
    # X' = m1 u1 u1^T + m2 u2 u2^T, u2 = (-u1_2, u1_1);  X_aa = sa * X'_aa
    xaa_p = m1 * u[0] ** 2 + m2 * u[1] ** 2
    xaa = sa * xaa_p
    R1 = -(m1.ln() + m2.ln()) / 2
    E22 = v - rs * v * v * (sa - xaa) / (sa * sa)
    return R1, E22 - d

def main():
    out = []
    P = lambda *x: (print(*x), out.append(' '.join(str(y) for y in x)))
    P('Instance: rho^2 = 19/20, D1 = [[1/2,3/10],[3/10,4/5]], D2 = 2/5')
    for k, v in exact_checks().items(): P('  exact:', k, '->', v)
    val, ub, feas, rh, b2q = rbt_upper()
    for k, v in feas.items(): P('  exact feasibility of rational BT point:', k, '->', v)
    P('R_BT (inner convex + golden section)      = %.12f' % val)
    P('R_BT certified upper bound (50 digits)    = %s' % str(ub)[:22])
    P('helper rate I(X2;U2) at this point        = %s' % str(rh)[:14], ' (b2 = %.9f)' % float(b2q))
    fd, spread, B = rbt_dca()
    P('R_BT by DCA on the full program           = %.12f (spread over 20 starts %.1e); B2 = %.6f'
      % (fd, spread, B[2, 2]))
    detD1 = A11 * C22 - B12 ** 2
    P('without the D2 constraint: 1/2 log(1/|D1|) = %.6f ; without D1: 1/2 log(1/D2) = %.6f (both < R_BT)'
      % (0.5 * np.log(1 / float(detD1)), 0.5 * np.log(1 / float(D2))))
    # R2* : grid sign check then bisection
    h = Dm('0.0001'); r = Dm(0); first = None
    while r <= 2:
        if onehelper(r)[1] <= 0: first = r; break
        r += h
    lo, hi = first - h, first
    for _ in range(120):
        m = (lo + hi) / 2
        if onehelper(m)[1] <= 0: hi = m
        else: lo = m
    P('grid (step 1e-4): one-helper optimum violates D2 at every grid r < %s' % str(first))
    P('R2* in [%s, %s]' % (str(lo)[:20], str(hi)[:20]))
    R1s = onehelper(hi)[0]; P('R1(R2*) + R2*                             = %s' % str(R1s + hi)[:22])
    # lower bound on V_a = min_{r >= R2*} R1(r) + r using monotonicity of R1, grid step 1e-4 up to r = 2
    g = [lo + k * Dm('0.0001') for k in range(int((2 - lo) / Dm('0.0001')) + 2)]
    R1g = [onehelper(x)[0] for x in g]
    lb = min(R1g[j + 1] + g[j] for j in range(len(g) - 1))
    lb = min(lb, g[-1])  # for r >= 2: R1 + r >= 2
    vbest = min(R1g[j] + g[j] for j in range(1, len(g)))
    P('V_a = min_{r>=R2*} R1(r)+r  ~ %s ; grid lower bound (given R2* >= r_lo) = %s'
      % (str(min(vbest, R1s + hi))[:22], str(lb)[:22]))
    P('margin  V_a - R_BT >= lower bound - certified upper bound = %s' % str(lb - ub)[:14])
    P('margin  (point estimate)                  = %s' % str(min(vbest, R1s + hi) - ub)[:14])
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rw_margin_second_instance.out'), 'w').write('\n'.join(out) + '\n')

if __name__ == '__main__':
    main()
