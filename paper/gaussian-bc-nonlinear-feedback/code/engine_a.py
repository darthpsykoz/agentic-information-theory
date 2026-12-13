"""Engine A: exact moment-based lower bound for the three-phase nonlinear feedback scheme
(Section III of the paper) on the two-user Gaussian BC with feedback.

Everything is computed under the TRUE law of the scheme: Y = X + Z with X a
polynomial in (U1, U2, Z).  No likelihood expansion is used.

Lower bound (mismatched posterior + ln cosh y <= y^2/2 - y^4/12 + y^6/45):
   I(U_k; Y_k^n) >= s E[U_k F_k] - s^2 E[F_k^2]/2 + s^4 E[F_k^4]/12 - s^6 E[F_k^6]/45
for every real s, where F_k is any function of Y_k^n.

Number type NT is Fraction (exact certificate) or float (exploration).
Method: phases 0 and 1 are linear recursions propagated exactly; an exact 2x2 LDL step reduces the
noise to 8 independent Gaussians with rational variances; E[F^4], E[F^6] and the last-letter energy
are evaluated via a product Hermite basis and orthogonality.
"""
from fractions import Fraction
import sys, itertools, math

NG = 8  # reduced Gaussians: eta1, eta2, W1, xi1, xi2, W2, Z1n, Z2n


class P:
    """Sparse polynomial in u1,u2 (Rademacher, exponent mod 2) and NG Gaussians."""
    __slots__ = ("t",)

    def __init__(self, t=None):
        self.t = t if t is not None else {}

    @staticmethod
    def const(c):
        return P({(0, 0) + (0,) * NG: c}) if c else P()

    @staticmethod
    def var(kind, j=None, c=1):
        if kind == "u1":
            k = (1, 0) + (0,) * NG
        elif kind == "u2":
            k = (0, 1) + (0,) * NG
        else:
            e = [0] * NG
            e[j] = 1
            k = (0, 0) + tuple(e)
        return P({k: c})

    def __add__(self, o):
        r = dict(self.t)
        for k, v in o.t.items():
            w = r.get(k, 0) + v
            if w:
                r[k] = w
            elif k in r:
                del r[k]
        return P(r)

    def __sub__(self, o):
        return self + o.scale(-1)

    def scale(self, c):
        if not c:
            return P()
        return P({k: v * c for k, v in self.t.items()})

    def __mul__(self, o):
        r = {}
        for ka, va in self.t.items():
            for kb, vb in o.t.items():
                k = ((ka[0] + kb[0]) & 1, (ka[1] + kb[1]) & 1) + tuple(
                    a + b for a, b in zip(ka[2:], kb[2:]))
                r[k] = r.get(k, 0) + va * vb
        return P({k: v for k, v in r.items() if v})


def dfact(m):  # (m-1)!! for even m, moment E xi^m of std normal
    r = 1
    for j in range(m - 1, 0, -2):
        r *= j
    return r


def E1(p, var):
    """E[p] exactly."""
    tot = 0
    for k, v in p.t.items():
        if k[0] or k[1]:
            continue
        m = v
        for j, e in enumerate(k[2:]):
            if e & 1:
                m = 0
                break
            if e:
                m = m * dfact(e) * var[j] ** (e // 2)
        tot += m
    return tot


_hc = {}


def herm_coef(m):
    """xi^m = sum_k c_{m,k} He_k(xi)."""
    if m not in _hc:
        out = {}
        for k in range(m % 2, m + 1, 2):
            j = (m - k) // 2
            out[k] = math.factorial(m) // (math.factorial(k) * math.factorial(j) * 2 ** j)
        _hc[m] = out
    return _hc[m]


def E2(p, var):
    """E[p^2] exactly via Hermite orthogonality."""
    acc = {}
    for k, v in p.t.items():
        lists = []
        for j, e in enumerate(k[2:]):
            hc = herm_coef(e)
            lists.append([(kk, c * var[j] ** ((e - kk) // 2)) for kk, c in hc.items()])
        for combo in itertools.product(*lists):
            key = (k[0], k[1]) + tuple(c[0] for c in combo)
            w = v
            for c in combo:
                w = w * c[1]
            acc[key] = acc.get(key, 0) + w
    tot = 0
    for key, w in acc.items():
        if not w:
            continue
        nrm = 1
        for j, kk in enumerate(key[2:]):
            if kk:
                nrm = nrm * math.factorial(kk) * var[j] ** kk
        tot += w * w * nrm
    return tot


def ldl2(A, B, C):
    """Gaussian pair (G1,G2) with cov [[A,B],[B,C]] -> G1=e1, G2=t e1 + e2."""
    if A == 0:
        return 0, 0, C  # G1 == 0 a.s.; G2 = e2
    t = B / A
    return A, t, C - B * B / A


def build(prm, NT):
    R0, R1 = prm["R0"], prm["R1"]
    s1, s2 = NT(prm["s1sq"]), NT(prm["s2sq"])  # noise variances
    a1, a2 = 1 / s1, 1 / s2
    eps = NT(prm["eps"])
    c0, c1, r1, r2, z = (NT(prm[k]) for k in ("c0", "c1", "rho1", "rho2", "zeta"))

    # ---- phase 0: X_i = -eps c0 U2 - eps^2 a2 c0^2 sum_{j<i} (X_j + Z2_j), basis [U2, Z2_1..Z2_R0]
    E_ph0 = NT(0)
    cum = [NT(0)] * (R0 + 1)  # running sum of Y2 as linear form
    sumX = [NT(0)] * (R0 + 1)
    for i in range(R0):
        X = [v * (-eps * eps * NT(prm.get("k0", a2 * c0 * c0))) for v in cum]
        X[0] += -eps * c0
        E_ph0 += X[0] ** 2 + s2 * sum(v * v for v in X[1:])
        sumX = [a + b for a, b in zip(sumX, X)]
        cum = [a + b for a, b in zip(cum, X)]
        cum[1 + i] += 1
    S20_U, p = cum[0], cum[1:]
    S10_U, q = sumX[0], sumX[1:]
    A, t, C = ldl2(s2 * sum(x * x for x in p), s2 * sum(x * y for x, y in zip(p, q)),
                   s2 * sum(y * y for y in q))
    var = [A, C, NT(R0) * s1]  # eta1, eta2, W1
    u1, u2 = P.var("u1", c=NT(1)), P.var("u2", c=NT(1))
    g = [P.var("g", j, NT(1)) for j in range(NG)]
    S20 = u2.scale(S20_U) + g[0]
    S10 = u2.scale(S10_U) + g[0].scale(t) + g[1] + g[2]
    ES10sq = E1(S10 * S10, var + [NT(1)] * 5)
    EU2S10 = S10_U

    # ---- phase 1: X_i = eps c1 U1 - eps^2 a1 c1^2 sum_{j<i}(X_j+Z1_j) - eps^2 zeta V, V = U1 U2 S10
    # basis [U1, V, Z1_1..Z1_R1]
    E_ph1 = NT(0)
    cum = [NT(0)] * (R1 + 2)
    sumX = [NT(0)] * (R1 + 2)
    for i in range(R1):
        X = [v * (-eps * eps * NT(prm.get("k1", a1 * c1 * c1))) for v in cum]
        X[0] += eps * c1
        X[1] += -eps * eps * z
        # E[X^2] with E[U1 V] = E[U2 S10] = S10_U, E[V^2]=E[S10^2], Z1 indep
        E_ph1 += X[0] ** 2 + X[1] ** 2 * ES10sq + 2 * X[0] * X[1] * EU2S10 + s1 * sum(v * v for v in X[2:])
        sumX = [a + b for a, b in zip(sumX, X)]
        cum = [a + b for a, b in zip(cum, X)]
        cum[2 + i] += 1
    S11_U, S11_V, pp = cum[0], cum[1], cum[2:]
    S21_U, S21_V, qq = sumX[0], sumX[1], sumX[2:]
    A1, t1, C1 = ldl2(s1 * sum(x * x for x in pp), s1 * sum(x * y for x, y in zip(pp, qq)),
                      s1 * sum(y * y for y in qq))
    var += [A1, C1, NT(R1) * s2, s1, s2]
    V = u1 * u2 * S10
    S11 = u1.scale(S11_U) + V.scale(S11_V) + g[3]
    S21 = u1.scale(S21_U) + V.scale(S21_V) + g[3].scale(t1) + g[4] + g[5]

    # ---- phase 2 (single letter)
    Xn = (u1 * S10).scale(-eps * r1) + (u2 * S21).scale(eps * r2) \
        + (S10 * S11).scale(eps * eps * NT(prm.get("m1", a1 * r1 * c1))) + (S21 * S20).scale(eps * eps * NT(prm.get("m2", a2 * r2 * c0)))
    Y1n = Xn + g[6]
    Y2n = Xn + g[7]
    E_ph2 = E2(Xn, var)
    F1 = S11.scale(a1 * c1) - (S10 * Y1n).scale(a1 * r1)
    F2 = S20.scale(-a2 * c0) + (S21 * Y2n).scale(a2 * r2)
    return dict(var=var, F1=F1, F2=F2, u1=u1, u2=u2, E=E_ph0 + E_ph1 + E_ph2,
                E_parts=(E_ph0, E_ph1, E_ph2), a1=a1, a2=a2, s1=s1, s2=s2)


def moments(F, u, var, need6=True):
    m1 = E1(u * F, var)
    F2 = F * F
    m2 = E1(F2, var)
    m4 = E2(F2, var)
    m6 = E2(F2 * F, var) if need6 else None
    return m1, m2, m4, m6


def lb(m, s):
    m1, m2, m4, m6 = m
    return s * m1 - s ** 2 * m2 / 2 + s ** 4 * m4 / 12 - s ** 6 * m6 / 45


if __name__ == "__main__":
    pass
