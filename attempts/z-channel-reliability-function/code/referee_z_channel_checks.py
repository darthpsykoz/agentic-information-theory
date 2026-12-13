"""Independent referee checks for
attempts/z-channel-reliability-function/2026-12-12-claude-opus-5-5-shadow-composition-ceiling.md

Run:  python3 referee_z_channel_checks.py      (numpy + scipy only; well under a minute)

Sections
  R1  Claim 1 by brute force over ALL outputs y in {0,1}^n (independent of the
      attempt's enumeration): exact ML error with random tie-breaking vs the shadow
      identity, in exact rational arithmetic; pair inequality for ML and for
      arbitrary (random, non-ML) decoders; subcode lemma of Claim 3.
  R2  Claim 2: derivative identity R_cr = t (central difference at high precision via
      Decimal), E_ex closed form, global supporting line E_0*(rho) <= a-(1-rho)t on a
      fine (rho,Q) grid, and the Csiszar-Korner constant-composition expurgated
      exponent maximised over the composition (uniform should win).
  R3  Claim 4: rigorous localisation of the sign change of R_1(z)-t(z) on (0,1)
      by monotone enclosures (R_1 and t are both decreasing in z) with 60-digit
      Decimal endpoint evaluation, plus analytic tails z<=0.01 and z>=0.981.
  R4  Claim 3 edge case: an explicit family showing the weight-class statement
      needs |C'_n| -> infinity (weight class {0^n}).
"""
import itertools, math, random
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
import numpy as np
from scipy.optimize import brentq

getcontext().prec = 60


# ------------------------------------------------------------------ R1
def lik(y, x, p):
    """Z-channel likelihood W^n(y|x), y,x tuples of 0/1; p = P(1->0)."""
    v = F(1)
    for yi, xi in zip(y, x):
        if xi == 0:
            if yi == 1:
                return F(0)
        else:
            v *= (1 - p) if yi == 1 else p
    return v


def error_probs(C, p, decoder):
    n = len(C[0]); Pe = [F(0)] * len(C)
    for y in itertools.product((0, 1), repeat=n):
        L = [lik(y, x, p) for x in C]
        if max(L) == 0:
            continue
        g = decoder(L)
        for i, l in enumerate(L):
            if l and i != g:
                Pe[i] += l
    return Pe


def sectionR1(trials=60, seed=12345):
    rnd = random.Random(seed)
    nid = 0; npair = 0; nsub = 0
    for _ in range(trials):
        n = rnd.randint(3, 8); w = rnd.randint(1, n - 1)
        p = F(rnd.randint(1, 19), 20)
        allw = [tuple(1 if i in s else 0 for i in range(n)) for s in itertools.combinations(range(n), w)]
        M = rnd.randint(2, min(len(allw), 10))
        C = rnd.sample(allw, M)
        ml_rand = lambda L: rnd.choice([i for i, l in enumerate(L) if l == max(L)])
        Pe = error_probs(C, p, ml_rand)
        # shadow identity, exact
        rhs = F(0)
        for k in range(w + 1):
            sh = set()
            for x in C:
                sup = [i for i in range(n) if x[i]]
                for T in itertools.combinations(sup, k):
                    sh.add(T)
            rhs += p ** (w - k) * (1 - p) ** k * (M * math.comb(w, k) - len(sh))
        assert sum(Pe) == rhs, (C, p)
        nid += 1
        # pair inequality, ML and an arbitrary random decoder
        anyd = lambda L: rnd.choice([i for i, l in enumerate(L) if l > 0] + [rnd.randrange(len(L))])
        for P in (Pe, error_probs(C, p, anyd)):
            for i in range(M):
                for j in range(i + 1, M):
                    d = sum(a != b for a, b in zip(C[i], C[j]))
                    assert P[i] + P[j] >= p ** (d // 2)
                    npair += 1
        # subcode lemma: optimal (ML) total error of a subcode <= total error of the
        # full code's ML decoder restricted to the subcode
        S = rnd.sample(range(M), rnd.randint(2, M))
        Psub = error_probs([C[i] for i in S], p, lambda L: L.index(max(L)))
        assert sum(Psub) <= sum(Pe[i] for i in S)
        nsub += 1
    print(f"R1: shadow identity exact (Fractions) on {nid} random constant-weight codes, random ML tie-breaks; "
          f"pair inequality on {npair} (pair,decoder) cases incl. non-ML decoders; subcode lemma {nsub} cases.")


# ------------------------------------------------------------------ R2
def h(x):
    x = np.clip(x, 1e-300, 1 - 1e-16)
    return -(x * np.log2(x) + (1 - x) * np.log2(1 - x))


def Dln(x): return D(x).ln()


def Dh(x):
    x = D(x); return -(x * x.ln() + (1 - x) * (1 - x).ln()) / D(2).ln()


def E0_dec(rho, Q1, p):
    rho = D(rho); Q1 = D(Q1); p = D(p); s = 1 / (1 + rho)
    y0 = ((1 - Q1) + Q1 * (s * p.ln()).exp())
    val = (((1 + rho) * y0.ln()).exp() + ((1 + rho) * Q1.ln()).exp() * (1 - p))
    return -val.ln() / D(2).ln()


def sectionR2():
    for zs in ('0.05', '0.2', '0.5', '0.8', '0.95'):
        z = D(zs); p = z * z; q = z / (1 + z)
        t = 1 - (1 + z) * Dh(q) / 2
        eps = D('1e-20')
        der = (E0_dec(1 + eps, '0.5', p) - E0_dec(1 - eps, '0.5', p)) / (2 * eps)
        assert abs(der - t) < D('1e-30')
    print("R2: dE0(rho,1/2)/drho at rho=1 equals t to < 1e-30 (Decimal) at z=0.05,0.2,0.5,0.8,0.95")
    # global supporting line, fine grid (rho in [0,1], Q in (0,1))
    worst = -1e9
    Qg = np.linspace(1e-4, 1 - 1e-4, 4001)
    for z in np.linspace(0.02, 0.98, 49):
        p = z * z; q = z / (1 + z); a = 1 - np.log2(1 + z); t = 1 - (1 + z) * h(q) / 2
        for rho in np.linspace(0, 1, 401):
            s = 1 / (1 + rho)
            e0 = -np.log2(((1 - Qg) + Qg * p ** s) ** (1 + rho) + Qg ** (1 + rho) * (1 - p))
            worst = max(worst, float(np.max(e0)) - (a - (1 - rho) * t))
    print(f"R2: max over 49 z x 401 rho x 4001 Q of E0(rho,Q) - [a-(1-rho)t] = {worst:.2e} (should be <= 0)")
    # E_ex closed form vs brute-force sup over rho>=1 and Q
    dev = 0.0
    for z in (0.1, 0.4, 0.7, 0.9):
        b = -np.log2(z); q = z / (1 + z); S = 1 - h(q)
        for R in np.linspace(0.002, S, 7):
            rr = np.exp(np.linspace(0, np.log(3000), 6000))
            best = -1e9
            for Q1 in np.linspace(0.05, 0.95, 91):
                Ex = -rr * np.log2(1 - 2 * Q1 * (1 - Q1) * (1 - z ** (1 / rr)))
                best = max(best, float(np.max(Ex - rr * R)))
            dgv = brentq(lambda x: h(x) - (1 - R), 1e-15, 0.5)
            dev = max(dev, abs(best - b * dgv))
    print(f"R2: |sup_(rho>=1,Q) [Ex - rho R] - b*dGV(R)| <= {dev:.1e} on R in (0,S], z in 0.1,0.4,0.7,0.9 "
          f"(grid error only at R near 0 where rho* -> infinity)")
    # Csiszar-Korner constant-composition expurgated exponent:
    # E(R,w) = min_{tau: I(tau,w) <= R} 2 tau b + I - R, tau = P(0,1) = P(1,0) in [0, min(w,1-w)]
    def ck(R, w, b):
        tau = np.linspace(0, min(w, 1 - w), 20001)[1:]
        P = np.stack([1 - w - tau, tau, tau, w - tau])
        P = np.clip(P, 1e-300, 1)
        H = -(P * np.log2(P)).sum(0)
        I = 2 * h(w) - H
        val = np.where(I <= R + 1e-12, 2 * tau * b + I - R, np.inf)
        return float(np.min(val))
    rows = []
    for z in (0.2, 0.5, 0.8):
        b = -np.log2(z); q = z / (1 + z); S = 1 - h(q)
        for R in (0.05 * S, S / 2, S, (S + 1 - (1 + z) * h(q) / 2) / 2):
            ws = np.linspace(0.05, 0.5, 91)
            vals = [ck(R, w, b) for w in ws]
            k = int(np.argmax(vals))
            dgv = brentq(lambda x: h(x) - (1 - R), 1e-15, 0.5)
            eex = b * dgv if R <= S else 1 - np.log2(1 + z) - R
            rows.append(f"z={z},R={R:.4f}: argmax w={ws[k]:.3f}, max={vals[k]:.4f}, Gallager E_ex closed form={eex:.4f}")
    print("R2: CK constant-composition expurgated, maximised over composition:\n    " + "\n    ".join(rows))


# ------------------------------------------------------------------ R3
def R1_D(z):
    z = D(z); q = z / (1 + z); return Dh(D('0.5') - (q * (1 - q)).sqrt())


def t_D(z):
    z = D(z); q = z / (1 + z); return 1 - (1 + z) * Dh(q) / 2


def sectionR3():
    # analytic tails (see referee file):  z <= 0.01 : R_1 > t ;  z >= 0.981 : R_1 < t
    # (a) small z: need ln(1/z)(1-4z) > 4(1+z) at z = 0.01 (LHS decreasing, RHS increasing in z)
    z = D('0.01'); assert (1 / z).ln() * (1 - 4 * z) > 4 * (1 + z)
    # (b) z near 1: x=(1-z)/(1+z) <= 0.0096 at z>=0.981; need (x/2)(1+x)log2(2e/x^2) < 1, increasing in x
    x = (1 - D('0.981')) / (1 + D('0.981'))
    assert x / 2 * (1 + x) * (2 * D(1).exp() / (x * x)).ln() / D(2).ln() < 1
    # (c) monotone-enclosure subdivision on [0.01, 0.981]: R_1 and t are both
    # decreasing in z, so on [z0,z1]:  R_1(z1)-t(z0) <= f <= R_1(z0)-t(z1).
    TOL = D('1e-50')            # >> accumulated rounding (<1e-55)
    stack = [(D('0.01'), D('0.981'))]; pos = []; neg = []; unresolved = []
    while stack:
        z0, z1 = stack.pop()
        lo = R1_D(z1) - t_D(z0); hi = R1_D(z0) - t_D(z1)
        if lo > TOL:
            pos.append((z0, z1))
        elif hi < -TOL:
            neg.append((z0, z1))
        elif z1 - z0 < D('1e-13'):
            unresolved.append((z0, z1))
        else:
            m = (z0 + z1) / 2; stack += [(z0, m), (m, z1)]
    zp = max(b for a, b in pos); zn = min(a for a, b in neg)
    assert all(b <= zn for a, b in pos) and all(a >= zp for a, b in neg)
    print(f"R3: rigorous: R_1>t on (0,{float(zp):.13f}], R_1<t on [{float(zn):.13f},1); "
          f"{len(pos)}+{len(neg)} boxes, unresolved width {float(zn-zp):.1e}; "
          f"p* in [{float(zp*zp):.12f},{float(zn*zn):.12f}]")
    print(f"R3: spot values R_1-t: z=0.0747 -> {float(R1_D('0.0747')-t_D('0.0747')):.4e}, "
          f"z=0.0748 -> {float(R1_D('0.0748')-t_D('0.0748')):.4e}")


# ------------------------------------------------------------------ R4
def sectionR4():
    # C_n = (balanced constant-weight code of rate R achieving E) U {0^n}.
    # Adding 0^n raises each codeword's error by at most p^{n/2} = z^n (exponent b >= E),
    # so the exponent is unchanged; the weight class {0^n} has omega = 0, R' = 0, and the
    # attempt's inequality 2b*omega(1-omega) >= E-(R-R') would read 0 >= E - R.
    for p in (0.1, 0.25, 0.5):
        z = math.sqrt(p); b = -math.log2(z); R = 0.05
        E = b * brentq(lambda x: h(x) - (1 - R), 1e-15, 0.5)
        print(f"R4: p={p}: R={R}, E=b*dGV(R)={E:.4f} > R={R}: weight class {{0^n}} violates Claim 3 as literally stated "
              f"(needs |C'_n| -> infinity); exponent of added term b={b:.4f} >= E")


if __name__ == "__main__":
    sectionR1(); sectionR2(); sectionR3(); sectionR4()
