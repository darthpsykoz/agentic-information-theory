"""Referee's INDEPENDENT exact recomputation of the moment certificate of
2026-12-13-claude-opus-5-5-moment-certificate.md (does NOT import cert.py).

Method (different from cert.py, which uses an LDL reduction to 8 independent Gaussians and a
Hermite-orthogonality routine):
  * condition on (u1,u2) in {+-1}^2 (each prob 1/4);
  * simulate phases 0 and 1 letter by letter as AFFINE forms in the 4R original noise variables
    (Z1_i, Z2_i, i < 2R), exactly in Fractions, directly from the scheme as written in the
    attempt file (Approach section);
  * the four sums (S20, S10, S11, S21) are then jointly Gaussian given u: exact mean vector and
    exact 4x4 covariance; Z1n, Z2n are independent N(0, s1), N(0, s2);
  * X_n, F_1, F_2 are polynomials in the centred 6-vector h = G - mu; every moment E[h^alpha] is
    computed by the Isserlis recursion, in exact integer arithmetic after scaling.
Prints exact B_k = s m1 - s^2 m2/2 + s^4 m4/12 - s^6 m6/45, E, and the sign of W_lb - E/2.
"""
from fractions import Fraction as Fr
from math import lcm
import sys, time

NV = 6  # h0=S20, h1=S10, h2=S11, h3=S21, h4=Z1n, h5=Z2n (centred)


def padd(a, b, cb=1):
    r = dict(a)
    for k, v in b.items():
        w = r.get(k, 0) + cb * v
        if w:
            r[k] = w
        else:
            r.pop(k, None)
    return r


def pmul(a, b):
    r = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            r[k] = r.get(k, 0) + va * vb
    return {k: v for k, v in r.items() if v}


def pscale(a, c):
    return {k: v * c for k, v in a.items()} if c else {}


def pconst(c):
    return {(0,) * NV: c} if c else {}


def pvar(j, mu=0):
    e = [0] * NV
    e[j] = 1
    d = {tuple(e): Fr(1)}
    if mu:
        d[(0,) * NV] = mu
    return d


def to_int(p):
    L = 1
    for v in p.values():
        L = lcm(L, Fr(v).denominator)
    return {k: int(v * L) for k, v in p.items()}, L


class GaussMoments:
    """E[h^alpha] for centred Gaussian h with covariance Sig = Sint / dS (exact)."""

    def __init__(self, Sig):
        dS = 1
        for row in Sig:
            for v in row:
                dS = lcm(dS, Fr(v).denominator)
        self.S = [[int(Fr(v) * dS) for v in row] for row in Sig]
        self.dS = dS
        self.memo = {(0,) * NV: 1}

    def mint(self, a):
        """Integer M with E[h^a] = M / dS^(|a|/2)."""
        if a in self.memo:
            return self.memo[a]
        if sum(a) % 2:
            return 0
        i = next(j for j, e in enumerate(a) if e)
        b = list(a)
        b[i] -= 1
        tot = 0
        for j in range(NV):
            if b[j] and self.S[i][j]:
                c = list(b)
                c[j] -= 1
                tot += self.S[i][j] * b[j] * self.mint(tuple(c))
        self.memo[a] = tot
        return tot

    def E(self, pint, L):
        bydeg = {}
        for k, v in pint.items():
            d = sum(k)
            if d % 2:
                continue
            m = self.mint(k)
            if m:
                bydeg[d] = bydeg.get(d, 0) + v * m
        return sum(Fr(v, L * self.dS ** (d // 2)) for d, v in bydeg.items())


def run(prm, s_1, s_2, verbose=True):
    sys.setrecursionlimit(100000)
    R0, R1 = prm["R0"], prm["R1"]
    v1, v2 = Fr(prm["s1sq"]), Fr(prm["s2sq"])
    a1, a2 = 1 / v1, 1 / v2
    eps = Fr(prm["eps"])
    c0, c1, r1, r2, z = (Fr(prm[k]) for k in ("c0", "c1", "rho1", "rho2", "zeta"))
    k0, k1 = a2 * c0 * c0, a1 * c1 * c1
    m1c, m2c = a1 * r1 * c1, a2 * r2 * c0
    T = R0 + R1
    nz = 2 * T  # Z1_0..Z1_{T-1}, Z2_0..Z2_{T-1}
    var = [v1] * T + [v2] * T
    tot = {"E": Fr(0), "m": [[Fr(0)] * 4, [Fr(0)] * 4], "Eparts": [Fr(0)] * 3, "Eu": {}}
    for u1 in (1, -1):
        for u2 in (1, -1):
            # affine forms: list [const, coef_0..coef_{nz-1}]
            zero = [Fr(0)] * (nz + 1)
            Y1, Y2 = [], []
            E0 = E1 = Fr(0)
            for i in range(T):
                if i < R0:
                    acc = list(zero)
                    for j in range(i):
                        acc = [x + y for x, y in zip(acc, Y2[j])]
                    X = [-eps * eps * k0 * x for x in acc]
                    X[0] += -eps * c0 * u2
                else:
                    acc = list(zero)
                    for j in range(R0, i):
                        acc = [x + y for x, y in zip(acc, Y1[j])]
                    S10f = list(zero)
                    for j in range(R0):
                        S10f = [x + y for x, y in zip(S10f, Y1[j])]
                    X = [-eps * eps * k1 * x - eps * eps * z * u1 * u2 * s for x, s in zip(acc, S10f)]
                    X[0] += eps * c1 * u1
                en = X[0] ** 2 + sum(var[t] * X[1 + t] ** 2 for t in range(nz))
                if i < R0:
                    E0 += en
                else:
                    E1 += en
                y1 = list(X); y1[1 + i] += 1
                y2 = list(X); y2[1 + T + i] += 1
                Y1.append(y1); Y2.append(y2)

            def ssum(Y, lo, hi):
                acc = list(zero)
                for j in range(lo, hi):
                    acc = [x + y for x, y in zip(acc, Y[j])]
                return acc
            forms = [ssum(Y2, 0, R0), ssum(Y1, 0, R0), ssum(Y1, R0, T), ssum(Y2, R0, T)]
            mu = [f[0] for f in forms]
            Sig = [[Fr(0)] * NV for _ in range(NV)]
            for a in range(4):
                for b in range(4):
                    Sig[a][b] = sum(var[t] * forms[a][1 + t] * forms[b][1 + t] for t in range(nz))
            Sig[4][4] = v1
            Sig[5][5] = v2
            GM = GaussMoments(Sig)
            S20, S10, S11, S21 = (pvar(j, mu[j]) for j in range(4))
            Z1n, Z2n = pvar(4), pvar(5)
            Xn = padd(padd(pscale(S10, -eps * r1 * u1), pscale(S21, eps * r2 * u2)),
                      padd(pscale(pmul(S10, S11), eps * eps * m1c), pscale(pmul(S21, S20), eps * eps * m2c)))
            F1 = padd(pscale(S11, a1 * c1), pscale(pmul(S10, padd(Xn, Z1n)), -a1 * r1))
            F2 = padd(pscale(S20, -a2 * c0), pscale(pmul(S21, padd(Xn, Z2n)), a2 * r2))
            Ex = GM.E(*to_int(pmul(Xn, Xn)))
            E2 = Ex
            Eu = E0 + E1 + E2
            tot["Eu"][(u1, u2)] = Eu
            tot["E"] += Eu / 4
            tot["Eparts"] = [p + q / 4 for p, q in zip(tot["Eparts"], (E0, E1, E2))]
            for kk, (F, u) in enumerate(((F1, u1), (F2, u2))):
                Fi, L = to_int(F)
                F2i = pmul(Fi, Fi)
                F4i = pmul(F2i, F2i)
                F6i = pmul(F4i, F2i)
                ms = [u * GM.E(Fi, L), GM.E(F2i, L * L), GM.E(F4i, L ** 4), GM.E(F6i, L ** 6)]
                tot["m"][kk] = [p + q / 4 for p, q in zip(tot["m"][kk], ms)]
    B = []
    for kk, s in enumerate((Fr(s_1), Fr(s_2))):
        m1, m2, m4, m6 = tot["m"][kk]
        B.append(s * m1 - s ** 2 * m2 / 2 + s ** 4 * m4 / 12 - s ** 6 * m6 / 45)
    W = v1 * B[0] + v2 * B[1]
    E = tot["E"]
    tot.update(B=B, W=W)
    if verbose:
        n = T + 1
        print("  energy by (u1,u2):", {k: float(v) for k, v in tot["Eu"].items()},
              " all equal:", len(set(tot["Eu"].values())) == 1)
        print("  E exact ~ %.12f  (parts %s)" % (float(E), [float(x) for x in tot["Eparts"]]))
        for kk in range(2):
            print("  rx%d moments E[uF],E[F^2],E[F^4],E[F^6] ~" % (kk + 1), [float(x) for x in tot["m"][kk]])
            print("  B%d ~ %.12f" % (kk + 1, float(B[kk])))
        print("  W_lb - E/2 > 0 exactly:", W - E / 2 > 0, " value ~ %.6e" % float(W - E / 2))
        print("  W_lb/E ~ %.10f   P0=E/n ~ %.6e" % (float(W / E), float(E / n)))
    return tot


if __name__ == "__main__":
    # parameters transcribed by hand from run_certificates.py (CERTS)
    CERTS = {
        "R20sym": (dict(R0=20, R1=20, s1sq=1, s2sq=1, c0=Fr(921, 911), c1=1, rho1=Fr(218, 537),
                        rho2=Fr(218, 537), zeta=Fr(85, 664), eps=Fr(27, 545)), Fr(17, 331), Fr(25, 489)),
        "R40sym": (dict(R0=40, R1=40, s1sq=1, s2sq=1, c0=Fr(1011, 1000), c1=1, rho1=Fr(110, 279),
                        rho2=Fr(110, 279), zeta=Fr(17, 145), eps=Fr(12, 323)), Fr(31, 802), Fr(1, 26)),
        "R20_s1_s4": (dict(R0=20, R1=20, s1sq=1, s2sq=4, c0=Fr(307, 212), c1=1, rho1=Fr(118, 325),
                           rho2=Fr(251, 900), zeta=Fr(57, 830), eps=Fr(39, 724)), Fr(53, 947), Fr(43, 783)),
        "R20_s4_s1": (dict(R0=20, R1=20, s1sq=4, s2sq=1, c0=Fr(301, 422), c1=1, rho1=Fr(53, 249),
                           rho2=Fr(117, 415), zeta=Fr(31, 601), eps=Fr(31, 402)), Fr(41, 519), Fr(2, 25)),
    }
    for lab in sys.argv[1:] or ["R20sym"]:
        t = time.time()
        print("==", lab)
        prm, s1, s2 = CERTS[lab]
        run(prm, s1, s2)
        print("  time %.1fs" % (time.time() - t))
