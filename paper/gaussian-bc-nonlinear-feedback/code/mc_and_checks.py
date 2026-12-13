"""Floating-point sanity checks (floating point; NOT part of any certificate).
 (A) Monte Carlo of the R40sym / R20sym schemes simulated letter by letter in the original
     2n-noise form (no reduction): energy, the four moments of F_k, and the mismatched bound
     E[U T] - E ln cosh T (T = s F) which the polynomial bound B_k lower-bounds.
 (B) grid check of ln cosh y <= y^2/2 - y^4/12 + y^6/45.
 (C) C_LF,sum(P0) from the closed form (Proposition 1) log2 t, (t+1)^2(t-1) = 2 P t, versus
     P0/(2 ln 2) and the certified sum rate.
Usage: python3 mc_and_checks.py [N_samples]   (default 1_000_000; ~2-4 min)"""
import sys, math, numpy as np
from fractions import Fraction as Fr

CERTS = {
    "R20sym": (dict(R0=20, R1=20, s1sq=1, s2sq=1, c0=921/911, c1=1, rho1=218/537, rho2=218/537,
                    zeta=85/664, eps=27/545), 17/331, 25/489, 0.028587119266, 0.028818176039, 0.114576243861),
    "R40sym": (dict(R0=40, R1=40, s1sq=1, s2sq=1, c0=1011/1000, c1=1, rho1=110/279, rho2=110/279,
                    zeta=17/145, eps=12/323), 31/802, 1/26, 0.031831073687, 0.032082716934, 0.127496109674),
}


def sim(prm, N, rng):
    R0, R1 = prm["R0"], prm["R1"]; v1, v2 = prm["s1sq"], prm["s2sq"]; a1, a2 = 1 / v1, 1 / v2
    eps, c0, c1, r1, r2, z = (prm[k] for k in ("eps", "c0", "c1", "rho1", "rho2", "zeta"))
    U1 = rng.choice([-1., 1.], N); U2 = rng.choice([-1., 1.], N)
    S20 = np.zeros(N); S10 = np.zeros(N); S11 = np.zeros(N); S21 = np.zeros(N); en = np.zeros(N)
    for i in range(R0):                      # phase 0: uses receiver-2 feedback only
        X = -eps * c0 * U2 - eps ** 2 * a2 * c0 ** 2 * S20
        en += X * X
        S10 += X + math.sqrt(v1) * rng.standard_normal(N)
        S20 += X + math.sqrt(v2) * rng.standard_normal(N)
    for i in range(R1):                      # phase 1: receiver-1 feedback + XOR term
        X = eps * c1 * U1 - eps ** 2 * a1 * c1 ** 2 * S11 - eps ** 2 * z * U1 * U2 * S10
        en += X * X
        S11 += X + math.sqrt(v1) * rng.standard_normal(N)
        S21 += X + math.sqrt(v2) * rng.standard_normal(N)
    X = eps * (-r1 * U1 * S10 + r2 * U2 * S21) + eps ** 2 * (a1 * r1 * c1 * S10 * S11 + a2 * r2 * c0 * S21 * S20)
    en += X * X
    Y1 = X + math.sqrt(v1) * rng.standard_normal(N); Y2 = X + math.sqrt(v2) * rng.standard_normal(N)
    F1 = a1 * (c1 * S11 - r1 * S10 * Y1)     # function of receiver 1's outputs only
    F2 = a2 * (-c0 * S20 + r2 * S21 * Y2)    # function of receiver 2's outputs only
    return en, (U1, F1), (U2, F2)


def mstat(x):
    return x.mean(), x.std() / math.sqrt(len(x))


def lncosh(x):
    ax = np.abs(x)
    return ax + np.log1p(np.exp(-2 * ax)) - math.log(2)


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
    rng = np.random.default_rng(20261213)
    print("(A) Monte Carlo, N =", N)
    for lab, (prm, s1, s2, B1, B2, E) in CERTS.items():
        acc = {k: [] for k in ("en", "m1a", "m2a", "m4a", "m6a", "ga", "m1b", "m2b", "m4b", "m6b", "gb")}
        for _ in range(N // 250_000):
            en, (U1, F1), (U2, F2) = sim(prm, 250_000, rng)
            acc["en"].append(en)
            for tag, U, F, s in (("a", U1, F1, s1), ("b", U2, F2, s2)):
                acc["m1" + tag].append(U * F); acc["m2" + tag].append(F ** 2)
                acc["m4" + tag].append(F ** 4); acc["m6" + tag].append(F ** 6)
                acc["g" + tag].append(U * s * F - lncosh(s * F))
        st = {k: mstat(np.concatenate(v)) for k, v in acc.items()}
        n = prm["R0"] + prm["R1"] + 1
        print(f" {lab}: energy MC {st['en'][0]:.6f} +- {st['en'][1]:.6f} (exact {E:.6f}, z={(st['en'][0]-E)/st['en'][1]:+.2f})")
        for tag, s, Bx in (("a", s1, B1), ("b", s2, B2)):
            m = [st[k + tag][0] for k in ("m1", "m2", "m4", "m6")]
            Bmc = s * m[0] - s ** 2 * m[1] / 2 + s ** 4 * m[2] / 12 - s ** 6 * m[3] / 45
            print(f"   rx{'1' if tag=='a' else '2'}: moments MC {[round(x,4) for x in m]}; "
                  f"poly bound from MC moments {Bmc:.6f} (exact {Bx:.6f}); "
                  f"E[UT]-E lncosh T = {st['g'+tag][0]:.6f} +- {st['g'+tag][1]:.6f}")
    print("(B) ln cosh grid check")
    y = np.linspace(-60, 60, 2_000_001)
    d = y ** 2 / 2 - y ** 4 / 12 + y ** 6 / 45 - lncosh(y)
    print("   min over [-60,60] of RHS-LHS:", d.min(), "(>= -1e-12 expected; near 0 only at y=0)")
    print("(C) linear-feedback sum rate at P0 (closed form, bits)")
    for lab, E, n, W_over_E in (("R40sym", 0.127496109674, 81, 0.501299), ("R20sym", 0.114576243861, 41, 0.501022)):
        P = E / n
        lo, hi = 1.0, 2.0
        for _ in range(200):
            t = (lo + hi) / 2
            if (t + 1) ** 2 * (t - 1) - 2 * P * t > 0:
                hi = t
            else:
                lo = t
        clf = math.log2(lo)
        cert = W_over_E * P / math.log(2)
        print(f"   {lab}: P0={P:.6e}  C_LF,sum={clf:.6e}  P0/(2ln2)={P/(2*math.log(2)):.6e}  "
              f"certified sum>={cert:.6e}  ratio={cert/clf:.5f}")
