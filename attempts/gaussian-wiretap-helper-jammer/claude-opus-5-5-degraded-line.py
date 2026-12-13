"""Numerics for attempts/gaussian-wiretap-helper-jammer/2026-12-12-claude-opus-5-5-degraded-line.md.

Normalized model (Eve's output divided by g):
    Y = X + (1+d) J + N,      E = X + J + tau N',    N, N' ~ N(0,1),
    J = (g_H/g) X_H,  Q = (g_H/g)^2 P_H,  tau^2 = 1/g^2,  d = g h_H / g_H - 1,
    S = P + Q,  V = P Q / S.
All rates in nats.  Run:  python3 claude-opus-5-5-degraded-line.py   (about 10 s)

lower(d)  : Tang-Liu-Spasojevic-Poor rate (helper sends a Gaussian codeword of
            rate C(Q/tau^2), Bob decodes it), valid for 1/tau <= |1+d| <= sqrt((1+P)/tau^2).
u_fix(d)  : linear-estimator Sato bound at the d=0 optimal coupling rho=1/tau and
            estimator k=(1+S)/(S+tau^2).
u_opt(d)  : the same bound minimized over (k, rho)  (= Tang et al. Lemma 3).
miso(d)   : Liu-Shamai covariance-constrained MISO bound, 1/2 sum log+ of the
            generalized eigenvalues of (I + a a^T, I + b b^T).
"""
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize


def phi(x, d, P, Q, t2):
    k, r = x
    t = np.sqrt(t2)
    if abs(r) >= 1:
        return 1e9
    v = (1 - k) ** 2 * P + (1 + d - k) ** 2 * Q + 1 - 2 * k * r * t + k * k * t2
    return 0.5 * np.log(v / (1 - r * r))


def u_opt(d, P, Q, t2):
    """min over (k, rho) of phi, rho = tanh(z), multi-start Nelder-Mead."""
    S = P + Q
    starts = [((S + 1) / (S + t2), np.arctanh(min(1 / np.sqrt(t2), 0.999)))]
    starts += [(0.5, z) for z in np.linspace(-3, 3, 7)]
    best = np.inf
    for x0 in starts:
        res = minimize(lambda x: phi([x[0], np.tanh(x[1])], d, P, Q, t2), x0,
                       method="Nelder-Mead",
                       options={"xatol": 1e-14, "fatol": 1e-16, "maxiter": 40000})
        best = min(best, res.fun)
    return best


def u_fix(d, P, Q, t2):
    S = P + Q
    return phi([(S + 1) / (S + t2), 1 / np.sqrt(t2)], d, P, Q, t2)


def u_fix_closed(d, P, Q, t2):
    """Closed form of u_fix - lower (Claim 4)."""
    S = P + Q
    return 0.5 * np.log1p(d * d * Q * (1 + S) / ((t2 - 1) * (1 + S + 2 * d * Q + d * d * Q)))


def lower(d, P, Q, t2):
    S = P + Q
    assert 1 / np.sqrt(t2) <= abs(1 + d) <= np.sqrt((1 + P) / t2)
    return 0.5 * np.log((1 + P + (1 + d) ** 2 * Q) / (1 + S / t2))


def miso(d, P, Q, t2):
    s = np.diag([np.sqrt(P), np.sqrt(Q)])
    a = s @ np.array([1.0, 1 + d])
    b = s @ np.array([1.0, 1.0]) / np.sqrt(t2)
    lam = eigh(np.eye(2) + np.outer(a, a), np.eye(2) + np.outer(b, b), eigvals_only=True)
    return 0.5 * sum(np.log(max(l, 1.0)) for l in lam)


def C(x):
    return 0.5 * np.log1p(x)


def tang_degraded(P, Q, t2):
    """Tang et al. Theorem 3 on the degraded line d=0 (a = 1/t2, b = t2), maximized over
    powers p <= P, q <= Q on a grid (the three cases of R_s^I and R_s^II)."""
    best = 0.0
    for p in np.linspace(0, P, 201):
        for q in np.linspace(0, Q, 201):
            if t2 >= 1 + p:
                r1 = C(p) - C(p / (t2 + q))
            else:
                r1 = C(p + q) - C((p + q) / t2)
            r2 = max(C(p) - C(p / t2), 0.0)
            best = max(best, r1, r2)
    return best


if __name__ == "__main__":
    print("== Claim 4/5: second-order gap near the degraded line ==")
    for (P, Q, t2) in [(1, 1, 1.5), (2, 1, 2.0), (3, 5, 1.8), (4, 4, 3.0)]:
        S = P + Q
        V = P * Q / S
        print(f"P={P} Q={Q} tau^2={t2}  V/(2(tau^2-1))={V / (2 * (t2 - 1)):.6f}  "
              f"Q/(2(tau^2-1))={Q / (2 * (t2 - 1)):.6f}")
        for d in [0.02, 0.005, -0.005, -0.02]:
            l = lower(d, P, Q, t2)
            uo, uf, mi = u_opt(d, P, Q, t2), u_fix(d, P, Q, t2), miso(d, P, Q, t2)
            assert abs((uf - l) - u_fix_closed(d, P, Q, t2)) < 1e-12
            print(f"  d={d:+.3f} (Uopt-L)/d^2={(uo - l) / d**2:.6f} (MISO-L)/d^2={(mi - l) / d**2:.6f} "
                  f"|Uopt-MISO|={abs(uo - mi):.1e} (Ufix-L)/d^2={(uf - l) / d**2:.6f}")
    print("== Claim 2: Sato bound exceeds C(P) on the degraded line when Q(tau^2-1-P) > P(1+P) ==")
    for (P, Q, t2) in [(1, 10, 4.0), (1, 1, 4.0), (0.5, 3, 2.0)]:
        S = P + Q
        sato = C(S) - C(S / t2)
        print(f"  P={P} Q={Q} tau^2={t2}: Sato={sato:.6f} C(P)={C(P):.6f} "
              f"Q(tau^2-1-P)-P(1+P)={Q * (t2 - 1 - P) - P * (1 + P):+.3f}  "
              f"Tang(best powers)={tang_degraded(P, Q, t2):.6f}  C(P)-C(P/(tau^2+Q))={C(P) - C(P / (t2 + Q)):.6f}")
    print("== Claim 3 check: Uopt (Tang Lemma 3) vs MISO bound at random points (d arbitrary) ==")
    rng = np.random.default_rng(1)
    worst = 0.0
    for _ in range(200):
        P, Q = rng.uniform(0.1, 10, 2)
        t2 = rng.uniform(0.2, 5)
        d = rng.uniform(-0.9, 1.5)
        uo, mi = u_opt(d, P, Q, t2), miso(d, P, Q, t2)
        if abs(uo - mi) > 1e-7:
            print(f"  mismatch P={P:.3f} Q={Q:.3f} tau^2={t2:.3f} d={d:.3f}: Uopt={uo:.9f} MISO={mi:.9f}")
        worst = max(worst, abs(uo - mi))
    print(f"  max |Uopt - MISO| over 200 random points: {worst:.2e}")
