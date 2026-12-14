"""High-precision (mpmath, 50 digits) evaluation of the asymmetric hybrid scheme of
the asymmetric hybrid scheme of the manuscript (Section IV, Theorem 2), by direct Gaussian covariance
algebra (independent of the symbolic reductions in symbolic_scheme_quartic.py).

For each (r,u) it builds  U_i = sqrt(q_i) S_i + W_i,  X_i = c S_i + d_i W_i,  Y = X_1+X_2+Z
and reports: MMSE of A=(S1+S2)/sqrt2, B=(S1-S2)/sqrt2 given (U1,U2,Y); their cross term;
det Cov(U1,U2|Y) (MLK sum condition is det <= 1); Var(U_i|U_j,Y) (individual conditions
are < 1); the two powers.  It compares (d_A+d_B)/2 with F(t*) = sqrt(ab/C) + br/(2C).
Run:  python3 -m pip install mpmath ; python3 numeric_scheme_mpmath.py
"""
import mpmath as mp
mp.mp.dps = 50

def scheme_from_ru(r, u):
    r, u = mp.mpf(r), mp.mpf(u); a, b = 1 + r, 1 - r
    C = b*u**2/a; p = (C/a - 1)/2; ts = C/(r + u); J = ts; v = (J - 1)/2
    c = mp.sqrt(b*u**2*(u - 1)/(2*a**2*(r + u))); H = C - r*J
    K0 = ((u - 1)/a + 2*v/b)/2; gam = ((u - 1)/a - 2*v/b)/2
    sig = 2*a*c*(r + u)/(b*u**2); disc = sig**2 - 4*gam
    g1, g2 = (sig + mp.sqrt(disc))/2, (sig - mp.sqrt(disc))/2
    q1, q2 = K0 - g1**2, K0 - g2**2
    d1, d2 = (c - g1)/mp.sqrt(q1), (c - g2)/mp.sqrt(q2)
    return dict(r=r, u=u, a=a, b=b, p=p, C=C, J=J, v=v, c=c, H=H, q1=q1, q2=q2, d1=d1, d2=d2, g1=g1, g2=g2)

def scheme_from_pr(p, r):
    p, r = mp.mpf(p), mp.mpf(r); a, b = 1 + r, 1 - r
    return scheme_from_ru(r, mp.sqrt(a*a*(1 + 2*p)/b))

def evaluate(r, q1, c1, d1, q2, c2, d2):
    """Gaussian covariance evaluation; basis (S1,S2,W1,W2,Z)."""
    Sig = mp.matrix([[1, r, 0, 0, 0], [r, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]])
    def row(*x): return mp.matrix([list(x)])
    U1 = row(mp.sqrt(q1), 0, 1, 0, 0); U2 = row(0, mp.sqrt(q2), 0, 1, 0)
    Y = row(c1, c2, d1, d2, 1)
    s2 = 1/mp.sqrt(2); A = row(s2, s2, 0, 0, 0); B = row(s2, -s2, 0, 0, 0)
    def stack(rows):
        M = mp.matrix(len(rows), 5)
        for i, R in enumerate(rows):
            for j in range(5): M[i, j] = R[0, j]
        return M
    def condcov(X, Obs):
        Xm, Om = stack(X), stack(Obs)
        Sxo = Xm*Sig*Om.T
        return Xm*Sig*Xm.T - Sxo*mp.inverse(Om*Sig*Om.T)*Sxo.T
    E = condcov([A, B], [U1, U2, Y])
    return dict(dA=E[0, 0], dB=E[1, 1], cross=E[0, 1],
                sumdet=mp.det(condcov([U1, U2], [Y])),
                ind1=condcov([U1], [U2, Y])[0, 0], ind2=condcov([U2], [U1, Y])[0, 0],
                p1=c1**2 + d1**2, p2=c2**2 + d2**2, H=(Y*Sig*Y.T)[0, 0])

def F(S): return (S['a']*S['J']/S['H'] + S['b']/S['J'])/2

if __name__ == "__main__":
    # ---- the catalog test case rho = 1/2, P/N = 5 ----
    S = scheme_from_pr(5, mp.mpf(1)/2)
    e = evaluate(S['r'], S['q1'], S['c'], S['d1'], S['q2'], S['c'], S['d2'])
    print("Test case P/N=5, rho=1/2")
    for k in ('c', 'q1', 'q2', 'd1', 'd2', 'g1', 'g2', 'v', 'J', 'H'):
        print(f"  {k:3s} = {mp.nstr(S[k], 25)}")
    for k, val in e.items():
        print(f"  {k:6s} = {mp.nstr(val, 25)}")
    D = (e['dA'] + e['dB'])/2
    exact = 1/mp.sqrt(22) + mp.mpf(1)/132
    print("  (d_A+d_B)/2        =", mp.nstr(D, 40))
    print("  1/sqrt(22)+1/132   =", mp.nstr(exact, 40))
    print("  average power      =", mp.nstr((e['p1'] + e['p2'])/2, 40))
    assert abs(D - exact) < mp.mpf(10)**-40 and abs(e['sumdet'] - 1) < mp.mpf(10)**-40
    assert e['ind1'] < 1 and e['ind2'] < 1 and abs((e['p1'] + e['p2'])/2 - 5) < mp.mpf(10)**-40

    # ---- strictly feasible auxiliary component for the mixing argument (symmetric VQ, q=1/2) ----
    q = mp.mpf(1)/2; p = mp.mpf(5); d = mp.sqrt(p/(1 + q)); cc = mp.sqrt(q)*d   # X = sqrt(p/(1+q)) U
    e1 = evaluate(mp.mpf(1)/2, q, cc, d, q, cc, d)
    print("VQ component (q=1/2): logdet Cov(U|Y) =", mp.nstr(mp.log(e1['sumdet']), 10),
          " log Var(U1|U2,Y) =", mp.nstr(mp.log(e1['ind1']), 10), " power =", mp.nstr(e1['p1'], 10))
    assert e1['sumdet'] < 1 and e1['ind1'] < 1

    # ---- grid over the region b*u > 2 ----
    worst = dict(cross=0, sum=0, Dgap=0, ind=-1e9, pw=0)
    n = 0
    for k in range(1, 40):
        r = mp.mpf(k)/40; b = 1 - r
        for fac in [1 + mp.mpf(10)**-6, 1 + mp.mpf(10)**-3, mp.mpf('1.01'), mp.mpf('1.1'), mp.mpf('1.3'),
                    mp.mpf('1.7'), mp.mpf('2.5'), 4, 8, 20, 100, 1000, 10**5]:
            S = scheme_from_ru(r, 2/b*fac)
            assert S['q1'] > 0 and S['q2'] > 0
            e = evaluate(r, S['q1'], S['c'], S['d1'], S['q2'], S['c'], S['d2'])
            n += 1
            worst['cross'] = max(worst['cross'], abs(e['cross']))
            worst['sum'] = max(worst['sum'], abs(e['sumdet'] - 1))
            worst['Dgap'] = max(worst['Dgap'], abs((e['dA'] + e['dB'])/2 - F(S)))
            worst['ind'] = max(worst['ind'], e['ind1'] - 1, e['ind2'] - 1)
            worst['pw'] = max(worst['pw'], abs((e['p1'] + e['p2'])/2 - S['p']))
    print(f"grid of {n} points with b*u>2:", {k: mp.nstr(x, 6) for k, x in worst.items()})
    print("(ind = max_i Var(U_i|U_j,Y) - 1 must be < 0)")
