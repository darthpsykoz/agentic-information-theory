"""Referee checks (independent code) for the first-support-change claims.

Checks, all without using the attempt's recurrence (2):
 (A) first block threshold d_n: bisection on min_y (B_d^{-1} P_n)(y) computed by a
     fast Kronecker inverse transform, compared with the root of n*theta+phi = pi;
     also that the minimizing words at d_n are exactly the two alternating words.
 (B) spectral inequalities mu^2 < lambda and alpha*beta < lambda near c.
 (C) relaxed optimum (4): root t, feasibility of B^{-1} nu >= 0, and comparison with
     an EM (Blahut-type) minimization of KL(P_n || B Q) just right of d_n.
 (D) uniform-window limit: n (lambda_c/r_c^2)^n J_n(d_n + x/n^3) vs
     k^2 x^2 / (4 pi^4 B^2 K_p), using a high-precision mismatch-count DP.
"""

import math
from decimal import Decimal as Dm, getcontext
import numpy as np

# ---------------- helpers ----------------

def source_law(p, n):
    w = np.arange(1 << n)
    b = (w[:, None] >> np.arange(n)) & 1
    F = (b[:, 1:] != b[:, :-1]).sum(axis=1)
    return 0.5 * p ** F * (1 - p) ** (n - 1 - F), b

def kron_apply(M, v, n):
    """apply M^{(x)n} to vector v indexed by n-bit words (bit i = axis)."""
    t = v.reshape((2,) * n)
    for ax in range(n):
        t = np.moveaxis(np.tensordot(M, t, axes=([1], [ax])), 0, ax)
    return t.reshape(-1)

def bsc(d):
    return np.array([[1 - d, d], [d, 1 - d]])

def inverse_masses(p, d, n):
    P, b = source_law(p, n)
    return kron_apply(np.linalg.inv(bsc(d)), P, n), P, b

def Dc(p):
    return 0.5 * (1 - math.sqrt(1 - (p / (1 - p)) ** 2))

def theta_phi(p, d):
    rho, z = 1 - 2 * p, 1 - 2 * d
    r = math.sqrt(rho * d * (1 - d)) / z
    th = math.acos(p / (2 * r))
    k = (1 - p) / p
    return th, math.atan(math.tan(th) / k)

def bisect(fun, lo, hi, it=200):
    flo = fun(lo)
    for _ in range(it):
        mid = 0.5 * (lo + hi)
        if (fun(mid) > 0) == (flo > 0):
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)

def alt_words(n):
    a = sum(1 << i for i in range(1, n, 2))
    return {a, ((1 << n) - 1) ^ a}

# ---------------- (A) thresholds ----------------
print("(A) first block thresholds")
for p in (0.1, 0.25, 0.4):
    c = Dc(p)
    for n in range(3, 13):
        g = lambda d: inverse_masses(p, d, n)[0].min()
        hi = 0.49
        if g(hi) > 0:
            print(f"  p={p} n={n}: no sign change below 0.49"); continue
        # scan for the first sign change
        grid = np.linspace(c + 1e-9, hi, 400)
        vals = [g(x) for x in grid]
        i = next(i for i, v in enumerate(vals) if v < 0)
        dn = bisect(g, grid[i - 1], grid[i], 60)
        f = lambda d: n * theta_phi(p, d)[0] + theta_phi(p, d)[1] - math.pi
        dn_formula = bisect(f, c + 1e-12, 0.4999, 200)
        Q, _, _ = inverse_masses(p, dn + 1e-7, n)
        neg = set(np.nonzero(Q < 0)[0].tolist())
        assert neg == alt_words(n), (p, n, neg)
        assert abs(dn - dn_formula) < 1e-8, (p, n, dn, dn_formula)
        if n in (4, 8, 12):
            print(f"  p={p} n={n}: d_n bisection {dn:.10f}, formula {dn_formula:.10f}; negatives = alternating pair")
    # also below c: all inverse masses positive
    for n in range(2, 13):
        for d in np.linspace(1e-4, c, 7):
            assert inverse_masses(p, d, n)[0].min() > -1e-15
print("  inverse positive for d <= c (n<=12), first negatives exactly the alternating pair: OK")

# ---------------- (B) spectral inequalities ----------------
print("(B) mu^2 < lambda, alpha*beta < lambda")
worst = 0
for p in np.linspace(0.02, 0.48, 47):
    c = Dc(p)
    A = np.array([[p, 1 - p], [1 - p, p]])
    for d in c + np.array([0, 1e-6, 1e-3, 1e-2]):
        z = 1 - 2 * d; al, be = (1 - d) / z, d / z
        lam = max(abs(np.linalg.eigvals(A @ np.diag([al ** 2, be ** 2]))))
        mu = max(abs(np.linalg.eigvals(A @ np.diag([al, be]))))
        assert mu ** 2 < lam and al * be < lam
        worst = max(worst, mu ** 2 / lam)
print(f"  OK on grid; max mu^2/lambda = {worst:.4f}")

# ---------------- (C) relaxed optimum vs EM ----------------
print("(C) relaxed optimum (4) vs EM, p=1/4")
p = 0.25
for n in (6, 8, 10):
    f_ = lambda d: n * theta_phi(p, d)[0] + theta_phi(p, d)[1] - math.pi
    dn = bisect(f_, Dc(p) + 1e-12, 0.4999)
    for eps in (1e-4, 1e-3, 3e-3):
        d = dn + eps
        P, b = source_law(p, n)
        z = 1 - 2 * d; al, be = (1 - d) / z, d / z
        a0 = np.array([0, 1] * n)[:n]
        j = (b != a0).sum(axis=1)
        f = al ** (n - j) * (-be) ** j + al ** j * (-be) ** (n - j)
        # root of E[f/(1-tf)] = 0 on t in (0, 1/max f)
        eq = lambda t: (P * f / (1 - t * f)).sum()
        t = bisect(eq, 0.0, (1 - 1e-12) / f.max(), 200)
        nu = P / (1 - t * f)
        Jrel = (P * np.log(1 - t * f)).sum() / n
        Qrel = kron_apply(np.linalg.inv(bsc(d)), nu, n)
        feasible = Qrel.min() >= -1e-14
        # EM: Q <- Q * B^T (P / B Q)
        Bm = bsc(d)
        Q = np.full(1 << n, 1.0 / (1 << n))
        for _ in range(20000):
            BQ = kron_apply(Bm, Q, n)
            Q = Q * kron_apply(Bm, P / BQ, n)
        BQ = kron_apply(Bm, Q, n)
        Jem = (P * np.log(P / BQ)).sum() / n
        print(f"  n={n} d_n+{eps:g}: J_relaxed={Jrel:.6e} feasible={feasible} "
              f"minQrel={Qrel.min():.2e}  J_EM(20000 it)={Jem:.6e}")
        assert Jem >= Jrel * (1 - 1e-6) - 1e-15  # relaxation is a lower bound

# ---------------- (D) uniform window limit ----------------
print("(D) window limit, p=1/4 (high precision DP)")
getcontext().prec = 150
pD = Dm(1) / 4

def dp_mismatch(n, pD):
    """distribution of the mismatch count j with the alternating word under P_n."""
    # state: (match indicator, j); match -> match w.p. p (source flips with w)
    dist = {(1, 0): Dm(1) / 2, (0, 1): Dm(1) / 2}
    for _ in range(n - 1):
        new = {}
        for (mt, j), pr in dist.items():
            for nm, q in ((mt, pD), (1 - mt, 1 - pD)):
                key = (nm, j + (0 if nm else 1))
                new[key] = new.get(key, Dm(0)) + pr * q
        dist = new
    out = [Dm(0)] * (n + 1)
    for (_, j), pr in dist.items():
        out[j] += pr
    return out

def moments(n, d, pj):
    z = 1 - 2 * d; al, be = (1 - d) / z, d / z
    f = [al ** (n - j) * (-be) ** j + al ** j * (-be) ** (n - j) for j in range(n + 1)]
    return f

def relaxed_J(n, d, pj):
    f = moments(n, d, pj)
    eq = lambda t: sum(pr * fj / (1 - t * fj) for pr, fj in zip(pj, f))
    lo, hi = Dm(0), (1 - Dm(10) ** -30) / max(f)
    assert eq(lo) < 0 and eq(hi) > 0
    for _ in range(300):
        mid = (lo + hi) / 2
        if eq(mid) < 0: lo = mid
        else: hi = mid
    t = (lo + hi) / 2
    return sum(pr * (1 - t * fj).ln() for pr, fj in zip(pj, f)) / n, f

def mean_f(n, d, pj):
    return sum(pr * fj for pr, fj in zip(pj, moments(n, d, pj)))

c = (1 - (1 - (pD / (1 - pD)) ** 2).sqrt()) / 2
zc = 1 - 2 * c
B = zc * c * (1 - c)
rc = pD / 2
k = (1 - pD) / pD
A = np.array([[0.25, 0.75], [0.75, 0.25]])
al_c, be_c = float((1 - c) / zc), float(c / zc)
lam_c = max(abs(np.linalg.eigvals(A @ np.diag([al_c ** 2, be_c ** 2]))))
# K_p = lim S_n(c)/lambda_c^n with S_n = E f_w^2 (single word), by DP at large n
def S_n(n, d):
    z = 1 - 2 * d; al, be = (1 - d) / z, d / z
    pj = dp_mismatch(n, pD)
    return sum(pr * (al ** (n - j) * be ** j) ** 2 for j, pr in enumerate(pj))
Kp = float(S_n(400, c)) / lam_c ** 400
Kp2 = float(S_n(300, c)) / lam_c ** 300
print(f"  K_p ~ {Kp:.10f} (n=400) vs {Kp2:.10f} (n=300)")
xs = (0.25, 0.5, 1.0)
for n in (20, 40, 80, 160):
    getcontext().prec = int(2.2 * n) + 80
    pj = dp_mismatch(n, pD)
    lo, hi = c + Dm(10) ** -40, c + 2 * B * Dm(math.pi) ** 2 / n ** 2
    assert mean_f(n, lo, pj) > 0 and mean_f(n, hi, pj) < 0
    for _ in range(400):
        mid = (lo + hi) / 2
        if mean_f(n, mid, pj) > 0: lo = mid
        else: hi = mid
    dn = (lo + hi) / 2
    row = []
    for x in xs:
        J, _ = relaxed_J(n, dn + Dm(x) / n ** 3, pj)
        scaled = n * math.exp(float(J.ln()) + n * math.log(lam_c / float(rc) ** 2))
        limit = float(k) ** 2 * x ** 2 / (4 * math.pi ** 4 * float(B) ** 2 * Kp)
        row.append(f"x={x}: {scaled:.5f}/{limit:.5f}")
    print(f"  n={n}: " + "  ".join(row), flush=True)
print("  (scaled/limit; the attempt's limit is approached at rate O(1/n))")
