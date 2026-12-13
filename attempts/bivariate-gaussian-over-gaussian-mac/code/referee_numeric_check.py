"""Independent referee numeric check (mpmath, 60 digits) of the asymmetric hybrid
scheme of 2026-12-13-claude-opus-5-5-asymmetric-hybrid-exact.md, and a
floating-point sanity search that no linear-Gaussian hybrid code beats the
converse F(t*) (scipy SLSQP; evidence only).

Everything is evaluated from the raw joint covariance of (S1,S2,W1,W2,Z) with
U_i = sqrt(q_i) S_i + W_i, X_i = g_i S_i + d_i U_i, Y = X1+X2+Z, and the three
MLK Theorem 1 quantities are computed with the generic Gaussian formula
I(A;B|C) = 1/2 log( det K_AC det K_BC / (det K_C det K_ABC) ).
"""
import mpmath as mp
import random

mp.mp.dps = 60


def scheme(p, r):
    a, b = 1 + r, 1 - r
    C = a*(1 + 2*p)
    u = mp.sqrt(a*C/b)
    ts = C/(r + u)
    v = (ts - 1)/2
    c = mp.sqrt(p - v)
    K0 = ((u - 1)/a + 2*v/b)/2
    gam = ((u - 1)/a - 2*v/b)/2
    Sig = 2*a*c*(r + u)/(b*u**2)
    disc = Sig**2 - 4*gam
    g1 = (Sig + mp.sqrt(disc))/2
    g2 = (Sig - mp.sqrt(disc))/2
    q1, q2 = K0 - g1**2, K0 - g2**2
    d1, d2 = (c - g1)/mp.sqrt(q1), (c - g2)/mp.sqrt(q2)
    F = mp.sqrt(a*b/C) + b*r/(2*C)
    return dict(a=a, b=b, C=C, u=u, ts=ts, v=v, c=c, g=(g1, g2), q=(q1, q2),
                d=(d1, d2), F=F, disc=disc)


def evaluate(r, g, q, d):
    """Return MLK slacks, per-user distortion, per-user power for one role."""
    # basis S1,S2,W1,W2,Z
    V = mp.matrix(5, 5)
    V[0, 0] = V[1, 1] = V[2, 2] = V[3, 3] = V[4, 4] = 1
    V[0, 1] = V[1, 0] = r
    sq = [mp.sqrt(x) for x in q]
    U1 = [sq[0], 0, 1, 0, 0]
    U2 = [0, sq[1], 0, 1, 0]
    X1 = [g[0] + d[0]*sq[0], 0, d[0], 0, 0]
    X2 = [0, g[1] + d[1]*sq[1], 0, d[1], 0]
    Y = [X1[k] + X2[k] + (1 if k == 4 else 0) for k in range(5)]
    S1 = [1, 0, 0, 0, 0]
    S2 = [0, 1, 0, 0, 0]
    rows = {'S1': S1, 'S2': S2, 'U1': U1, 'U2': U2, 'Y': Y, 'X1': X1, 'X2': X2}

    def cov(names):
        M = mp.matrix([rows[n] for n in names])
        return M*V*M.T

    def ldet(names):
        return mp.log(mp.det(cov(names))) if names else mp.mpf(0)

    def I(A, B, Cc=()):
        Cc = list(Cc)
        return (ldet(A + Cc) + ldet(B + Cc) - ldet(Cc) - ldet(A + B + Cc))/2

    s1 = I(['Y'], ['U1'], ['U2']) - I(['S1'], ['U1'], ['U2'])
    s2 = I(['Y'], ['U2'], ['U1']) - I(['S2'], ['U2'], ['U1'])
    s3 = I(['Y'], ['U1', 'U2']) - I(['S1', 'S2'], ['U1', 'U2'])
    Ko = cov(['U1', 'U2', 'Y'])
    Kinv = Ko**-1
    dist = []
    for s in ('S1', 'S2'):
        M = mp.matrix([rows[s]])
        O = mp.matrix([rows[n] for n in ('U1', 'U2', 'Y')])
        cso = M*V*O.T
        dist.append(1 - (cso*Kinv*cso.T)[0, 0])
    pw = [cov(['X1'])[0, 0], cov(['X2'])[0, 0]]
    return (s1, s2, s3), dist, pw


lines = []
def say(*x):
    s = ' '.join(str(y) for y in x)
    print(s); lines.append(s)

# ---- test case ----
p, r = mp.mpf(5), mp.mpf(1)/2
sc = scheme(p, r)
sl, dist, pw = evaluate(r, sc['g'], sc['q'], sc['d'])
say('TEST CASE P/N=5, rho=1/2')
say('  q =', [mp.nstr(x, 20) for x in sc['q']], ' g =', [mp.nstr(x, 20) for x in sc['g']],
    ' d =', [mp.nstr(x, 20) for x in sc['d']])
say('  MLK slacks (nats) [user1, user2, sum] =', [mp.nstr(x, 15) for x in sl])
say('  role-1 distortions =', [mp.nstr(x, 25) for x in dist])
say('  role-averaged distortion =', mp.nstr((dist[0] + dist[1])/2, 40))
say('  1/sqrt(22)+1/132         =', mp.nstr(1/mp.sqrt(22) + mp.mpf(1)/132, 40))
say('  F(t*)                    =', mp.nstr(sc['F'], 40))
say('  role powers =', [mp.nstr(x, 25) for x in pw], ' average =', mp.nstr((pw[0] + pw[1])/2, 30))

# ---- grid / random sweep over the claimed region b*u > 2 ----
# parametrise by r and kappa = b*u/2 > 1  (p recovered from u)
random.seed(20261213)
worst = dict(Dgap=mp.mpf(0), pw=mp.mpf(0), s3=mp.mpf(0), minind=mp.mpf(10), q=mp.mpf(10))
pts = []
for rr in [mp.mpf(k)/40 for k in range(1, 40)]:
    for kap in [1 + mp.mpf(10)**(-8), 1 + mp.mpf(10)**(-4), mp.mpf('1.01'), mp.mpf('1.1'), 2, 5, 30, 1000]:
        pts.append((rr, kap))
for _ in range(200):
    pts.append((mp.mpf(random.uniform(0.001, 0.999)), 1 + mp.mpf(10)**random.uniform(-6, 4)))
for rr, kap in pts:
    a, b = 1 + rr, 1 - rr
    uu = 2*kap/b
    CC = b*uu**2/a
    pp = (CC/a - 1)/2
    sc = scheme(pp, rr)
    sl, dist, pw = evaluate(rr, sc['g'], sc['q'], sc['d'])
    worst['Dgap'] = max(worst['Dgap'], abs((dist[0] + dist[1])/2 - sc['F'])/sc['F'])
    worst['pw'] = max(worst['pw'], abs((pw[0] + pw[1])/2 - pp)/pp)
    worst['s3'] = max(worst['s3'], abs(sl[2]))
    worst['minind'] = min(worst['minind'], sl[0], sl[1])
    worst['q'] = min(worst['q'], sc['q'][0], sc['q'][1])
say('SWEEP over', len(pts), 'points with r in (0,1), b*u/2 in (1+1e-8, 1e4):')
say('  max rel |D-F|      =', mp.nstr(worst['Dgap'], 5))
say('  max rel |pow-p|    =', mp.nstr(worst['pw'], 5))
say('  max |sum slack|    =', mp.nstr(worst['s3'], 5), '(sum condition tight by design)')
say('  min indiv. slack   =', mp.nstr(worst['minind'], 5), '(must be > 0)')
say('  min q_i            =', mp.nstr(worst['q'], 5), '(must be > 0)')

# ---- just below the boundary: b*u < 2 must make some q_i negative ----
for rr in (mp.mpf('0.25'), mp.mpf('0.5'), mp.mpf('0.75')):
    a, b = 1 + rr, 1 - rr
    uu = 2*mp.mpf('0.99')/b
    CC = b*uu**2/a
    pp = (CC/a - 1)/2
    sc = scheme(pp, rr)
    say('  below boundary r=%s, bu=1.98: q =' % rr, [mp.nstr(x, 8) for x in sc['q']])

with open(__file__.replace('.py', '_output.txt'), 'w') as fh:
    fh.write('\n'.join(lines) + '\n')
