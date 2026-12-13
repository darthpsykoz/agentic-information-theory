"""Independent referee check (exact algebra) of the asymmetric Gaussian hybrid scheme in
attempts/bivariate-gaussian-over-gaussian-mac/2026-12-13-claude-opus-5-5-asymmetric-hybrid-exact.md.

Written from scratch by the referee; it does NOT reuse the attempt's reductions
(no quartic, no m-parametrisation).  It takes only the *definition* of the scheme
(attempt Claim 3) and recomputes every property from the raw joint covariance of
    (S1, S2, N1, N2, Z),   U~_i = S_i + N_i  (Var N_i = 1/q_i),
    X_i = c S_i + e_i N_i,  e_i = c - g_i   (equivalently X_i = g_i S_i + e_i U~_i),
    Y = X1 + X2 + Z,  Var Z = 1,  Var S_i = 1,  Cov(S1,S2) = r.
U~_i is the attempt's U_i / sqrt(q_i); every MLK condition is scale free.

Exact arithmetic is done in the algebra  Q(r,u)[c,g] / (c^2 - c0^2, g^2 - Sigma g + gamma)
with basis {1, c, g, cg}, Sigma = s0*c.  The second root is g2 = Sigma - g.  An
identity proved in this algebra holds for both labelings of the roots.

To avoid 1/q_i, the observation covariance K = Cov(U~1,U~2,Y) is congruence-scaled by
D = diag(q1, q2, q1 q2):  K' = D K D  (polynomial entries).  Then, up to POSITIVE
factors (powers of q1,q2, which are > 0 on the region, see (0)):
  sum-rate slack     K_YY - q1 q2 det K      ~  q1 q2 K'_33 - det K'
  user-1 slack       detK_{U2,Y} - q1 det K  ~  q1 det K'_{23} - det K'
  user-2 slack       detK_{U1,Y} - q2 det K  ~  q2 det K'_{13} - det K'
(MLK user-1 condition: Var(U~1|U~2,Y) < Var(U~1|S1) = 1/q1, etc.)

Sign analysis: substitute r = t/(1+t), u = (2+w)(1+t) (i.e. b*u = 2+w); the claimed
region 0<r<1, b*u>2 is exactly t>0, w>0.  A polynomial with all coefficients of
one sign in (t,w) is sign-definite there.
"""
import sympy as sp

r, u, t, w = sp.symbols('r u t w', positive=True)
Kf = sp.QQ.frac_field(r, u)

a, b = 1 + r, 1 - r
C = b*u**2/a                     # u^2 = aC/b
p = (C/a - 1)/2
tstar = C/(r + u)
v = (tstar - 1)/2
c0sq = sp.cancel(p - v)
K0 = sp.cancel(((u - 1)/a + 2*v/b)/2)
gam = sp.cancel(((u - 1)/a - 2*v/b)/2)
s0 = sp.cancel(2*a*(r + u)/(b*u**2))          # Sigma = s0 * c
Frat = sp.cancel(a/u + b*r/(2*C))             # F(t*)

E = lambda x: Kf.from_sympy(sp.sympify(x))
C0, G, S0, KK0, P2 = E(c0sq), E(gam), E(s0), E(K0), E(2*p)


class Alg:
    """element x0 + x1 c + x2 g + x3 cg"""
    __slots__ = ('x',)

    def __init__(self, x0=0, x1=0, x2=0, x3=0):
        self.x = [z if not isinstance(z, (int, sp.Basic)) else E(z) for z in (x0, x1, x2, x3)]

    def __add__(s, o):
        o = lift(o); return Alg(*[s.x[i] + o.x[i] for i in range(4)])
    __radd__ = __add__

    def __neg__(s):
        return Alg(*[-z for z in s.x])

    def __sub__(s, o):
        return s + (-lift(o))

    def __rsub__(s, o):
        return lift(o) - s

    def __mul__(s, o):
        o = lift(o)
        A, B = s.x, o.x
        z = [Kf.zero]*4
        # products of basis elements e_i e_j expressed in basis
        # 1=0, c=1, g=2, cg=3
        tab = {
            (0, 0): [(0, Kf.one)], (0, 1): [(1, Kf.one)], (0, 2): [(2, Kf.one)], (0, 3): [(3, Kf.one)],
            (1, 1): [(0, C0)], (1, 2): [(3, Kf.one)], (1, 3): [(2, C0)],
            (2, 2): [(3, S0), (0, -G)],            # g^2 = s0 c g - gamma
            (2, 3): [(2, S0*C0), (1, -G)],         # c g^2 = s0 C0 g - gamma c
            (3, 3): [(3, C0*S0), (0, -C0*G)],      # c^2 g^2 = C0 (s0 c g - gamma)
        }
        for i in range(4):
            if A[i] == Kf.zero:
                continue
            for j in range(4):
                if B[j] == Kf.zero:
                    continue
                key = (i, j) if (i, j) in tab else (j, i)
                for k, f in tab[key]:
                    z[k] += A[i]*B[j]*f
        return Alg(*z)
    __rmul__ = __mul__

    def is_zero(s):
        return all(z == Kf.zero for z in s.x)

    def scalar(s):
        """return sympy rational function if element lies in Q(r,u), else None"""
        if any(z != Kf.zero for z in s.x[1:]):
            return None
        return sp.factor(Kf.to_sympy(s.x[0]))


def lift(o):
    return o if isinstance(o, Alg) else Alg(o)


one = Alg(1)
cc = Alg(0, 1)
g1 = Alg(0, 0, 1)
g2 = Alg(0, S0, -1)                      # Sigma - g
q1 = KK0 - g1*g1
q2 = KK0 - g2*g2
e1, e2 = cc - g1, cc - g2
aa = E(a); rr = E(r)

# K' = D K D with D = diag(q1, q2, q1 q2)
k11 = q1*q1 + q1
k22 = q2*q2 + q2
k12 = rr*q1*q2
k13 = (aa*cc*q1 + e1)*q1*q2          # q1 * (c a + e1/q1) * q1 q2
k23 = (aa*cc*q2 + e2)*q1*q2
# H = 2 a c^2 + e1^2/q1 + e2^2/q2 + 1 ; k33 = (q1 q2)^2 H
k33 = q1*q2*(q1*q2*(2*aa*cc*cc + 1) + e1*e1*q2 + e2*e2*q1)

def det3(m11, m12, m13, m22, m23, m33):
    return (m11*(m22*m33 - m23*m23) - m12*(m12*m33 - m23*m13) + m13*(m12*m23 - m22*m13))

detKp = det3(k11, k12, k13, k22, k23, k33)
det23 = k22*k33 - k23*k23
det13 = k11*k33 - k13*k13

lines = []
def say(*x):
    s = ' '.join(str(y) for y in x)
    print(s, flush=True); lines.append(s)

say('scheme constants: c0^2 =', sp.factor(c0sq), '; K0 =', sp.factor(K0), '; gamma =', sp.factor(gam),
    '; Sigma/c =', sp.factor(s0))
say('gamma closed form check:', sp.simplify(gam - r*(2*r + (3 - r)*u)/(2*a*b*(r + u))) == 0)

# (0) discriminant, q1+q2, q1 q2
disc = sp.factor(sp.cancel(s0**2*c0sq - 4*gam))
say('(0) Sigma^2-4gamma =', disc)
qsum = (q1 + q2).scalar(); qprod = (q1*q2).scalar()
say('    q1+q2 =', qsum)
say('    q1*q2 =', qprod)

# (1) power identity: q1 q2 (2c^2 - 2p) + e1^2 q2 + e2^2 q1 == 0
pw = q1*q2*(2*cc*cc - P2) + e1*e1*q2 + e2*e2*q1
say('(1) power identity p1+p2 = 2p holds exactly:', pw.is_zero())

# (2) sum-rate equality
sr = q1*q2*k33 - detKp
say('(2) sum-rate condition holds with equality (K_YY = q1 q2 det K):', sr.is_zero())

# (3) H = C - r t*  (received power)
Hq = q1*q2*(2*aa*cc*cc + 1) + e1*e1*q2 + e2*e2*q1 - E(C - r*tstar)*q1*q2
say('(3) H = C - r t* exactly:', Hq.is_zero())

# (4) distortion: tr(err cov) = 2 F(t*)
# Sigma_SO' = Sigma_SO D ; rows (S1),(S2)
s11, s12, s13 = q1, rr*q2, aa*cc*q1*q2
s21, s22, s23 = rr*q1, q2, aa*cc*q1*q2
# adjugate of symmetric K'
A11 = k22*k33 - k23*k23; A22 = k11*k33 - k13*k13; A33 = k11*k22 - k12*k12
A12 = -(k12*k33 - k13*k23); A13 = k12*k23 - k13*k22; A23 = -(k11*k23 - k12*k13)
def quad(x1, x2, x3):
    return (x1*(A11*x1 + A12*x2 + A13*x3) + x2*(A12*x1 + A22*x2 + A23*x3)
            + x3*(A13*x1 + A23*x2 + A33*x3))
trq = quad(s11, s12, s13) + quad(s21, s22, s23)
dist = (E(2) - E(2*Frat))*detKp - trq
say('(4) tr(posterior error) = 2F(t*) exactly:', dist.is_zero())
# individual distortions D1, D2 separately
d1q = (E(1) - E(Frat))*detKp - quad(s11, s12, s13)
say('    D1 = F(t*) for the unswapped role as well:', d1q.is_zero())

# (5) individual conditions
n1 = q1*det23 - detKp
n2 = q2*det13 - detKp
ssum = (n1 + n2).scalar()
sprod = (n1*n2).scalar()
say('(5) n1+n2 in Q(r,u):', ssum is not None, ' n1*n2 in Q(r,u):', sprod is not None)
say('    n1+n2 =', ssum)
say('    n1*n2 =', sprod)


def sign_report(expr, label):
    e = sp.factor(sp.cancel(expr.subs(r, t/(1 + t)).subs(u, (2 + w)*(1 + t))))
    nn, dd = sp.fraction(e)
    rep = []
    for part, nm in ((nn, 'num'), (dd, 'den')):
        const, facs = sp.factor_list(sp.expand(part))
        info = ['const=%s' % const]
        for fac, mult in facs:
            P = sp.Poly(sp.expand(fac), t, w)
            cs = P.coeffs()
            sgn = 'all+' if all(x > 0 for x in cs) else ('all-' if all(x < 0 for x in cs) else 'MIXED')
            s = str(fac)
            info.append('(%s)^%d:%s' % (s if len(s) < 70 else '<deg %d, %d terms>' % (P.total_degree(), len(cs)), mult, sgn))
        rep.append(nm + ': ' + ', '.join(info))
    say('   [%s] with r=t/(1+t), b*u=2+w:' % label)
    for x in rep:
        say('      ' + x)
    return e

sign_report(disc, 'Sigma^2-4gamma')
sign_report(qsum, 'q1+q2')
sign_report(qprod, 'q1*q2')
sign_report(ssum, 'n1+n2')
# n1*n2: the full (t,w) factorisation is slow; instead verify the closed form exactly
Qf = r**2 + r*u**2 + r*u + r - u**2 + u          # = -(b u^2 - a u - a r) < 0 for b*u >= 2
closed = (u - 1)**5*(2 - b*u)**9*Qf**7/(4*u**8*b**12*a**16*(r + u)**2)
say('    n1*n2 equals (u-1)^5 (2-bu)^9 Q^7 / (4 u^8 b^12 a^16 (r+u)^2):', sp.cancel(sprod - closed) == 0)
say('    sign: (2-bu)^9 < 0 and Q^7 < 0 for b*u > 2 (Q<0: b u^2-a u-a r = 2-r-r^2>0 at u=2/b and increasing for u>a/(2b)), so n1*n2 > 0')

with open(__file__.replace('.py', '_output.txt'), 'w') as fh:
    fh.write('\n'.join(lines) + '\n')
