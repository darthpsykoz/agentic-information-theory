"""Brute-force evaluation of the two-decoder Unal-Wagner minimax converse for the
fair BSC(p)/BEC(e) Heegard-Berger example (decoder 1: BSC, decoder 2: BEC).

For a coupling P(y1,y2|x) with the right marginals, Z=(Y1,Y2), the bound is
    min_{P(a,b|x)} max(L1, L2),
    L1 = I(X;A,B|Z) + I(Z;A|Y1),  L2 = I(X;A,B|Z) + I(Z;B|Y2),
where A ranges over the 4 maps {0,1}->{0,1} (decoder-1 rule) and B over the
8 maps {0,1,?}->{0,1} (decoder-2 rule), subject to E d_k <= D_k.
The program is convex (exponential cone); solved with CVXPY/Clarabel.
This is a floating-point computation (not certified).

Coupling family: Y2 = BEC(e)(X); Y1 = X xor N, N ~ Bern(alpha) on reveals and
Bern(beta) on erasures, (1-e)alpha + e beta = p.  alpha=0 is the coupling used in
2026-12-12-codex-new-r1-b.md.
"""
import itertools, sys
import numpy as np
import cvxpy as cp

LN2 = np.log(2.0)

def model(p, e, alpha):
    beta = (p - (1 - e) * alpha) / e
    assert -1e-12 <= beta <= 1 + 1e-12
    # joint P(x, y1, y2); y2 in {0,1,2}, 2 = erasure
    P = np.zeros((2, 2, 3))
    for x in range(2):
        for y1 in range(2):
            flip = (y1 != x)
            P[x, y1, x] += 0.5 * (1 - e) * (alpha if flip else 1 - alpha)
            P[x, y1, 2] += 0.5 * e * (beta if flip else 1 - beta)
    return P

AMAPS = list(itertools.product(range(2), repeat=2))   # a[y1]
BMAPS = list(itertools.product(range(2), repeat=3))   # b[y2]

def solve(p, e, alpha, D1, D2, verbose=False):
    P = model(p, e, alpha)
    nA, nB = len(AMAPS), len(BMAPS)
    W = cp.Variable((2, nA * nB), nonneg=True)            # P(a,b|x)
    cons = [cp.sum(W, axis=1) == 1]
    # marginals
    WA = [sum(W[:, ia * nB + ib] for ib in range(nB)) for ia in range(nA)]  # each is a 2-vector expr
    WB = [sum(W[:, ia * nB + ib] for ia in range(nA)) for ib in range(nB)]
    Pz = P.reshape(2, 6)                                   # P(x,z), z=(y1,y2)
    pz = Pz.sum(0)
    Pxy1 = P.sum(2); py1 = Pxy1.sum(0)
    Pxy2 = P.sum(1); py2 = Pxy2.sum(0)
    terms_XABZ = []
    for z in range(6):
        if pz[z] < 1e-15: continue
        px_z = Pz[:, z] / pz[z]
        for k in range(nA * nB):
            Pw_z = px_z[0] * W[0, k] + px_z[1] * W[1, k]
            for x in range(2):
                c = Pz[x, z]
                if c < 1e-15: continue
                terms_XABZ.append(cp.rel_entr(c * W[x, k], c * Pw_z))
    I_XABZ = cp.sum(cp.hstack(terms_XABZ))
    # I(Z;A|Y1) = sum_{z} P(z) sum_a P(a|z) log P(a|z)/P(a|y1(z))
    def I_Z_given(Wm, side):  # side=1 -> condition on Y1, side=2 -> Y2
        ts = []
        for y1 in range(2):
            for y2 in range(3):
                z = y1 * 3 + y2
                if pz[z] < 1e-15: continue
                px_z = Pz[:, z] / pz[z]
                if side == 1:
                    px_s = Pxy1[:, y1] / py1[y1]
                else:
                    px_s = Pxy2[:, y2] / py2[y2]
                for w in Wm:
                    Pw_z = px_z[0] * w[0] + px_z[1] * w[1]
                    Pw_s = px_s[0] * w[0] + px_s[1] * w[1]
                    ts.append(cp.rel_entr(pz[z] * Pw_z, pz[z] * Pw_s))
        return cp.sum(cp.hstack(ts))
    L1 = (I_XABZ + I_Z_given(WA, 1)) / LN2
    L2 = (I_XABZ + I_Z_given(WB, 2)) / LN2
    # distortions
    d1 = 0
    for ia, am in enumerate(AMAPS):
        for x in range(2):
            err = sum(Pxy1[x, y1] for y1 in range(2) if am[y1] != x)
            d1 = d1 + err * WA[ia][x]
    d2 = 0
    for ib, bm in enumerate(BMAPS):
        for x in range(2):
            err = sum(Pxy2[x, y2] for y2 in range(3) if bm[y2] != x)
            d2 = d2 + err * WB[ib][x]
    t = cp.Variable()
    cons += [t >= L1, t >= L2, d1 <= D1, d2 <= D2]
    prob = cp.Problem(cp.Minimize(t), cons)
    prob.solve(solver=cp.CLARABEL, verbose=verbose)
    return prob.value, L1.value, L2.value

if __name__ == "__main__":
    p, e, D1, D2 = 0.11, 0.45, 0.05, 0.05
    print("benchmark p=%.2f e=%.2f D=(%.2f,%.2f)" % (p, e, D1, D2))
    amax = p / (1 - e)
    for alpha in [0.0, 0.25 * min(amax, p), 0.5 * min(amax, p), min(amax, p)]:
        beta = (p - (1 - e) * alpha) / e
        if beta > 1: continue
        v, l1, l2 = solve(p, e, alpha, D1, D2)
        print("alpha=%.5f beta=%.5f  minimax=%.8f  (L1=%.8f L2=%.8f)" % (alpha, beta, v, l1, l2))
