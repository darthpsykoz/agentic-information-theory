#!/usr/bin/env python3
"""Checks for attempts/cognitive-interference-channel/2026-12-12-claude-opus-5-5-fibre-visible-z.md

Lean indexing: Tx1 primary, Tx2 cognitive.  Cognitive Z channel with deterministic
primary link Y1 = g(X1).  X1 is written as (G, F) with G = g(X1) and F a fibre label.
Joint arrays are indexed (v, u, g, f, x2, y2); Y1 = G needs no extra axis.

F1  identities (Claim 2), random channels/laws, F NOT visible at Y2:
      A_X(p') - A_X(p) = I(U;F|V,Y2)
      S_X(p') - S*(p)  = -H(F|U,V,Y2)
    where p' relabels V' = (V,F), U' = (U,F) and
      A_X(p) = I(U;Y2|V) - I(U;X1|V)
      S*(p)  = H(X1|V) + I(V;Y2) + A_X(p)            (outer bound O*, Claim 1)
      S_X(p) = H(G|V) + I(V;Y2) + A_X(p)            (frozen pentagon on det.-Y1 Z channels)
F2  class D (F visible at Y2): O*(p) subset of P_in(p') on random instances.
F3  exact (Fraction) certification of the example channel E_D's class memberships.
F4  HEURISTIC: R1 = 1 slice of the frozen region of E_D by multistart optimisation.
Seed 20261212.  numpy + scipy only.  Run: python3 fibre_checks.py
"""
import itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import minimize

SEED = 20261212
rng = np.random.default_rng(SEED)
AX = dict(v=0, u=1, g=2, f=3, x2=4, y2=5)


def H(p, names):
    axes = tuple(AX[n] for n in names)
    other = tuple(i for i in range(p.ndim) if i not in axes)
    m = p.sum(axis=other) if other else p
    m = m[m > 1e-300]
    return float(-(m * np.log2(m)).sum())


def I(p, A, B, C=()):
    A, B, C = list(A), list(B), list(C)
    if C:
        return H(p, A + C) + H(p, B + C) - H(p, A + B + C) - H(p, C)
    return H(p, A) + H(p, B) - H(p, A + B)


def joint(pin, W2):
    # pin[v,u,g,f,x2], W2[g,f,x2,y2]
    return pin[..., None] * W2[None, None]


def terms(p):
    """T, A_X(p), S*(p), S_X(p), A_X(p'), S_X(p') with p': V'=(V,F), U'=(U,F)."""
    T = H(p, ['g'])                                   # I(X1;Y1) = H(G)
    AXp = I(p, ['u'], ['y2'], ['v']) - I(p, ['u'], ['g', 'f'], ['v'])
    Sstar = H(p, ['g', 'f', 'v']) - H(p, ['v']) + I(p, ['v'], ['y2']) + AXp
    SXp = H(p, ['g', 'v']) - H(p, ['v']) + I(p, ['v'], ['y2']) + AXp
    AXq = I(p, ['u'], ['y2'], ['v', 'f']) - I(p, ['u'], ['g'], ['v', 'f'])
    SXq = H(p, ['g', 'v', 'f']) - H(p, ['v', 'f']) + I(p, ['v', 'f'], ['y2']) + AXq
    return T, AXp, Sstar, SXp, AXq, SXq


def rand_simplex(shape, conc=0.5):
    x = rng.gamma(conc, size=shape)
    x[x < 1e-12] = 1e-12
    return x / x.sum()


def F1():
    worst = 0.0
    for _ in range(200):
        kv, ku, kf, ky = rng.integers(1, 4), rng.integers(1, 5), rng.integers(2, 4), rng.integers(2, 5)
        kg, kx2 = 2, 2
        pin = rand_simplex((kv, ku, kg, kf, kx2))
        W2 = rng.gamma(0.5, size=(kg, kf, kx2, ky)) + 1e-12
        W2 /= W2.sum(axis=-1, keepdims=True)
        p = joint(pin, W2)
        T, AXp, Ss, SXp, AXq, SXq = terms(p)
        e1 = (AXq - AXp) - I(p, ['u'], ['f'], ['v', 'y2'])
        e2 = (SXq - Ss) + (H(p, ['f', 'u', 'v', 'y2']) - H(p, ['u', 'v', 'y2']))
        worst = max(worst, abs(e1), abs(e2))
    assert worst < 1e-9, worst
    print(f"F1 identities: 200 random instances, max error {worst:.2e}  PASS")


def classD_channel(kg, kf, kx2, kz):
    """Y2 = (F, Z), Z ~ random law given (G,F,X2); y2 index = f*kz + z."""
    Wz = rng.gamma(0.5, size=(kg, kf, kx2, kz)) + 1e-12
    Wz /= Wz.sum(axis=-1, keepdims=True)
    W2 = np.zeros((kg, kf, kx2, kf * kz))
    for f in range(kf):
        W2[:, f, :, f * kz:(f + 1) * kz] = Wz[:, f, :, :]
    return W2


def F2():
    worst = -1.0
    strict = 0
    for _ in range(200):
        kv, ku, kg, kz = rng.integers(1, 4), rng.integers(1, 5), rng.integers(2, 4), rng.integers(2, 4)
        kf, kx2 = 2, 2
        pin = rand_simplex((kv, ku, kg, kf, kx2))
        p = joint(pin, classD_channel(kg, kf, kx2, kz))
        T, AXp, Ss, SXp, AXq, SXq = terms(p)
        # O*(p) = {R1<=T, R2<=AXp, R1+R2<=Ss};  P_in(p') = {R1<=T, R2<=AXq, R1+R2<=SXq}
        worst = max(worst, AXp - AXq, Ss - SXq)
        if AXq - AXp > 1e-6:
            strict += 1
    assert worst < 1e-9, worst
    print(f"F2 class D: O*(p) in P_in(p') on 200 instances, max excess {worst:.2e}, "
          f"{strict} with A_X(p')>A_X(p) (expected 0: equality in class D)  PASS")


# ---------------- example E_D (exact) ----------------
EPS = {(0, 0): Fr(0), (0, 1): Fr(1, 10), (1, 0): Fr(1, 10), (1, 1): Fr(1, 2)}


def ED_W2(g, f, x2):
    """law of Y2 = (F, Z), Z = X2 xor N, N ~ Bern(EPS[g,f]); dict y2 -> prob"""
    e = EPS[(g, f)]
    out = {}
    for n, pn in ((0, 1 - e), (1, e)):
        if pn:
            y = (f, x2 ^ n)
            out[y] = out.get(y, 0) + pn
    return out


def F3():
    X1 = list(itertools.product((0, 1), (0, 1)))   # (g, f)
    # (i) Z channel with deterministic Y1 = g: Y1 ignores x2 by construction.
    # (ii) class D: F = first coordinate of Y2 on every support point.
    for (g, f) in X1:
        for x2 in (0, 1):
            for y in ED_W2(g, f, x2):
                assert y[0] == f
            assert sum(ED_W2(g, f, x2).values()) == 1
    # (iii) not in Z*: a would have to factor through g (Y1 = g must reveal a), but the
    #       W2 rows at (g,f)=(0,0) and (0,1) differ.
    assert ED_W2(0, 0, 0) != ED_W2(0, 1, 0)
    # (iv) g not injective -> not LMGS 'deterministic and invertible'.
    # (v) not semi-deterministic: W2(.|(0,1),0) has two support points.
    assert len(ED_W2(0, 1, 0)) == 2
    # (vi) not BCD: U const, F = 0, G uniform, X2 uniform indep.  Then G indep of Y2 exactly,
    #      so I(U,X1;Y2) = I(G;Y2) = 0 < 1 = H(G) = I(U,X1;Y1).
    pz = {}
    for g in (0, 1):
        for x2 in (0, 1):
            for y, q in ED_W2(g, 0, x2).items():
                pz[(g, y)] = pz.get((g, y), 0) + Fr(1, 4) * q
    py = {}
    for (g, y), q in pz.items():
        py[y] = py.get(y, 0) + q
    for (g, y), q in pz.items():
        assert q == Fr(1, 2) * py[y]
    # (vii) not MYK strong interference: I(X2;Y1|X1)=0 (Y1=g), but at X1=(0,0), X2 uniform,
    #      Y2 = (0, X2) noiselessly, so I(X2;Y2|X1) = 1 bit > 0.
    assert ED_W2(0, 0, 0) == {(0, 0): 1} and ED_W2(0, 0, 1) == {(0, 1): 1}
    print("F3 example E_D: det. Y1 Z channel in class D; not Z*, not invertible, not semi-det, "
          "not BCD, not MYK-strong  CERTIFIED (exact rationals)")


def ED_array():
    W2 = np.zeros((2, 2, 2, 4))
    for g, f, x2 in itertools.product((0, 1), repeat=3):
        for (ff, z), q in ED_W2(g, f, x2).items():
            W2[g, f, x2, 2 * ff + z] = float(q)
    return W2


def h2(x):
    return 0.0 if x in (0, 1) else float(-x * np.log2(x) - (1 - x) * np.log2(1 - x))


def sm(t, ax):
    e = np.exp(t - t.max(axis=ax, keepdims=True))
    return e / e.sum(axis=ax, keepdims=True)


def F4(kv=2, ku=4, starts=30):
    """HEURISTIC.  R1 = 1 forces G uniform.  Slice value of P_in(p):
       min(A_X, A_X + I(V;Y2) - I(V;G)).  Values found are lower bounds only."""
    W2 = ED_array()
    sizes = [2 * kv, kv * 4, kv * 4 * ku, kv * 4 * ku * 2]
    n = sum(sizes)

    def build(z):
        o = np.cumsum([0] + sizes)
        pv_g = sm(z[o[0]:o[1]].reshape(2, kv), 1)
        pf = sm(z[o[1]:o[2]].reshape(kv, 2, 2), 2)
        pu = sm(z[o[2]:o[3]].reshape(kv, 2, 2, ku), 3)
        px = sm(z[o[3]:o[4]].reshape(kv, 2, 2, ku, 2), 4)
        pin = 0.5 * np.einsum('gv,vgf,vgfu,vgfux->vugfx', pv_g, pf, pu, px)
        return joint(pin, W2)

    def val(z):
        p = build(z)
        AXp = I(p, ['u'], ['y2'], ['v']) - I(p, ['u'], ['g', 'f'], ['v'])
        return min(AXp, AXp + I(p, ['v'], ['y2']) - I(p, ['v'], ['g']))

    best = -9.0
    for _ in range(starts):
        z0 = rng.normal(scale=3.0, size=n)
        r = minimize(lambda z: -val(z), z0, method='Powell',
                     options=dict(maxiter=20000, xtol=1e-6, ftol=1e-10))
        best = max(best, -r.fun)
    rev = 1 - h2(0.1)
    cap_F0 = 0.5 * 1 + 0.5 * (1 - h2(0.1))
    cap_all = max(0.5 * (1 - h2(0.1)) + 0.5 * (1 - h2(0.1)), 0.5 * 1 + 0.5 * (1 - h2(0.1)))
    print(f"F4 HEURISTIC slice R1=1 of frozen region on E_D (|V|={kv},|U|={ku},{starts} starts): "
          f"best found {best:.6f}; F=1-G baseline {rev:.6f}; "
          f"WVA cap max_p I(X2;Y2|X1) with G uniform = {cap_all:.6f}")


if __name__ == '__main__':
    F1()
    F2()
    F3()
    F4()
    print("ALL PASS (F1-F3); F4 heuristic")
