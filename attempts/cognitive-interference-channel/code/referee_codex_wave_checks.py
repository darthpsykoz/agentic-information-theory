#!/usr/bin/env python3
"""Referee checks for attempts/cognitive-interference-channel/2026-12-03-codex-wave-cognitive.md.

Independent code (does not import any earlier script). Seed 20261213. Needs numpy, scipy.
All information quantities in bits.

Tagged channel:  W((t,y1),y2 | x1,x2) = P(t|x1) V(y1,y2 | F(x1,x2)),
P = BSC(1/4), X1 = {0,1}, X2 = Z = {0..kz-1}, F(0,z) = z, F(1,.) swaps symbols 0 and 1.

R1  per-law UPPER inclusion, frozen region (Lean constraints (1)-(11) of the 11-26 audit table,
    receiver-1 output = (T,Y1)):   supp_frozen(p; mu) <= max(Marton(p'; mu), mu2*I(Z;Y2)) + mu1*c,
    with p' the law of L=(U0,U2c), A=(X1,U1p), B=U2p, input Z.
R2  per-law UPPER inclusion, published IEEE Theorem 7 (11a)-(11k) with the four printed omissions,
    enumerated as 16 patterns (each omission forces its listed rates to 0).
    L=(U2c,U1c), A=(S,U2pb), B=U1pb.
R3  LOWER inclusion, frozen: base Marton law (W,U,V,Z) + independent uniform X1, X2=g(X1,Z):
    supp_frozen >= Marton(base; mu) + mu1*c (max over main and common-only embeddings).
R4  LOWER inclusion, published Theorem 7, same construction (Z deterministic in (W,U,V)).
R5  conditional-entropy continuity |H(Y|C)-H(Y'|C)| <= h2(eps)+eps*log2(m) under W' = (1-eps)W + eps*Unif.
R6  loss arithmetic of the codex perturbation step for N = 2^(2*10^6), eps = 2^-100.
R7  side check (not about the target): per-law comparison frozen vs published Theorem 7 with the
    *printed* omission list. A positive excess shows only that the per-law map of the 12-05 attempt
    cannot work with the printed list; it does not show the unions differ.
R7b same laws with the 12-05 attempt's (non-printed) omission list, for contrast.
"""
import itertools, math, sys
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(20261213)
FEAS = {"R1": 0, "R2": 0, "R7": 0, "R7empty": 0}
TOL = 1e-7


def H(p):
    p = p[p > 0]
    return float(-(p * np.log2(p)).sum())


class Joint:
    def __init__(self, arr, names):
        self.a = arr / arr.sum()
        self.n = list(names)

    def Hs(self, vs):
        vs = sorted(set(vs), key=self.n.index)
        if not vs:
            return 0.0
        drop = tuple(i for i, v in enumerate(self.n) if v not in vs)
        return H(self.a.sum(axis=drop).ravel())

    def I(self, A, B, C=()):
        A, B, C = list(A), list(B), list(C)
        return self.Hs(A + C) + self.Hs(B + C) - self.Hs(A + B + C) - self.Hs(C)


def h2(x):
    return 0.0 if x <= 0 or x >= 1 else -x * math.log2(x) - (1 - x) * math.log2(1 - x)


C_TAG = 1 - h2(0.25)
KZ, K1, K2 = 3, 3, 3
P_TAG = np.array([[0.75, 0.25], [0.25, 0.75]])


def F(x1, x2):
    if x1 == 0 or x2 > 1:
        return x2
    return 1 - x2


def rand_V():
    return rng.dirichlet(np.ones(K1 * K2), size=KZ).reshape(KZ, K1, K2)


def attach(paux, V, prim_ax, cog_ax):
    """paux: array over aux..., X1(prim, size2), X2(cog, KZ) as last two axes.
    returns full array with extra axes T, Y1, Y2."""
    sh = paux.shape
    full = np.zeros(sh + (2, K1, K2))
    for idx in itertools.product(*[range(s) for s in sh]):
        pv = paux[idx]
        if pv == 0:
            continue
        x1, x2 = idx[-2], idx[-1]
        z = F(x1, x2)
        full[idx] = pv * P_TAG[x1][:, None, None] * V[z][None, :, :]
    return full


def lp_max(c_obj, A_ub, b_ub, A_eq=None, b_eq=None):
    r = linprog(-np.array(c_obj), A_ub=np.array(A_ub) if A_ub else None,
                b_ub=np.array(b_ub) if b_ub else None,
                A_eq=np.array(A_eq) if A_eq else None, b_eq=np.array(b_eq) if b_eq else None,
                bounds=[(0, None)] * len(c_obj), method="highs")
    if r.status == 2:
        return -np.inf
    assert r.status == 0, r.message
    return -r.fun


def marton_supp(J1, J2, I1, I2, K, mu):
    # max mu.R over R>=0, R1<=J1, R2<=J2, R1+R2<=J1+I2-K, R1+R2<=I1+J2-K (empty -> -inf; (0,0) if sums>=0)
    A = [[1, 0], [0, 1], [1, 1], [1, 1]]
    b = [J1, J2, J1 + I2 - K, I1 + J2 - K]
    return lp_max(mu, A, b)


# ---------------- frozen region ----------------
FR_NAMES = ["U0", "U1p", "U2c", "U2p", "X1", "X2", "T", "Y1", "Y2"]


def frozen_terms(J, R1out):
    I = J.I
    t = {}
    t["b2c"] = I(["U2c"], ["X1"], ["U0"])
    t["b2p"] = I(["U2p"], ["X1"], ["U0", "U2c"])
    t["pen1"] = I(["X1", "U1p"], ["U2c"], ["U0"])
    t["b12p"] = I(["U1p"], ["U2p"], ["U0", "X1", "U2c"])
    t["c5"] = I(["U2c", "U2p"], ["X1"], ["U0"]) + I(["U1p"], ["U2c", "U2p"], ["U0", "X1"])
    t["I6"] = I(["X1", "U1p"], R1out, ["U0", "U2c"])
    t["I7"] = I(["X1", "U1p", "U2c"], R1out, ["U0"])
    t["I8"] = I(["U0", "X1", "U1p", "U2c"], R1out)
    t["I9"] = I(["U2p"], ["Y2"], ["U0", "U2c"])
    t["I10"] = I(["U2c", "U2p"], ["Y2"], ["U0"])
    t["I11"] = I(["U0", "U2c", "U2p"], ["Y2"])
    return t


def frozen_supp(t, mu):
    # vars r1c r1p r2c r2p rp1p rp2c rp2p
    A, b = [], []
    A.append([0, 0, 0, 0, 0, -1, 0]); b.append(-t["b2c"])
    A.append([0, 0, 0, 0, 0, 0, -1]); b.append(-t["b2p"])
    A.append([0, 0, 0, 0, -1, -1, 0]); b.append(-t["pen1"])
    A.append([0, 0, 0, 0, -1, 0, -1]); b.append(-(t["b2p"] + t["b12p"]))
    A.append([0, 0, 0, 0, -1, -1, -1]); b.append(-t["c5"])
    A.append([0, 1, 0, 0, 1, 0, 0]); b.append(t["I6"] + t["pen1"])
    A.append([0, 1, 1, 0, 1, 1, 0]); b.append(t["I7"] + t["pen1"])
    A.append([1, 1, 1, 0, 1, 1, 0]); b.append(t["I8"] + t["pen1"])
    A.append([0, 0, 0, 1, 0, 0, 1]); b.append(t["I9"])
    A.append([0, 0, 1, 1, 0, 1, 1]); b.append(t["I10"])
    A.append([1, 0, 1, 1, 0, 1, 1]); b.append(t["I11"])
    return lp_max([mu[0], mu[0], mu[1], mu[1], 0, 0, 0], A, b)


# ---------------- published Theorem 7 (IEEE indexing: Tx2 primary) ----------------
PB_NAMES = ["U2c", "U1c", "U2pb", "U1pb", "S", "Xc", "T", "Y1", "Y2"]
# S = IEEE X2 (primary input) ; Xc = IEEE X1 (cognitive input).
# primary receiver (IEEE Y2) = (T, Y1) here ; cognitive receiver (IEEE Y1) = Y2 here.


def pub_terms(J, Yp, Yc):
    I = J.I
    t = {}
    t["a"] = I(["U1c"], ["S"], ["U2c"])
    t["b"] = I(["U1pb"], ["S"], ["U1c", "U2c"]) + t["a"]
    t["c"] = I(["U1pb"], ["S", "U2pb"], ["U1c", "U2c"]) + t["a"]
    t["d"] = I(Yp, ["U2pb", "U1c", "S", "U2c"]) + t["a"]
    t["e"] = I(Yp, ["U2pb", "U1c", "S"], ["U2c"]) + t["a"]
    t["f"] = I(Yp, ["U2pb", "S"], ["U1c", "U2c"]) + t["a"]
    t["g"] = I(Yp, ["U2pb", "U1c"], ["S", "U2c"]) + t["a"]
    t["h"] = I(Yp, ["U2pb"], ["U1c", "S", "U2c"])
    t["i"] = I(Yc, ["U1pb", "U1c", "U2c"])
    t["j"] = I(Yc, ["U1pb", "U1c"], ["U2c"])
    t["k"] = I(Yc, ["U1pb"], ["U1c", "U2c"])
    return t


# vars: Rp1c Rp1pb Rp2pb R1c R1pb R2c R2pa R2pb   (Rp = binning rate R')
VI = {n: i for i, n in enumerate(["Rp1c", "Rp1pb", "Rp2pb", "R1c", "R1pb", "R2c", "R2pa", "R2pb"])}


def row(names):
    r = [0] * 8
    for n in names:
        r[VI[n]] += 1
    return r


PUB_LE = {
    "d": ["R2c", "R2pa", "R1c", "Rp1c", "R2pb", "Rp2pb"],
    "e": ["R2pa", "R1c", "Rp1c", "R2pb", "Rp2pb"],
    "f": ["R2pa", "R2pb", "Rp2pb"],
    "g": ["R1c", "Rp1c", "R2pb", "Rp2pb"],
    "h": ["R2pb", "Rp2pb"],
    "i": ["R2c", "R1c", "Rp1c", "R1pb", "Rp1pb"],
    "j": ["R1c", "Rp1c", "R1pb", "Rp1pb"],
    "k": ["R1pb", "Rp1pb"],
}
# printed omissions (IEEE Thm 7 bullets == arXiv v1 Remark V.2)
DROP = {"d": ["R2c", "R2pa", "R2pb", "Rp2pb"], "e": ["R2pa", "R2pb", "Rp2pb"],
        "g": ["R2pb", "Rp2pb"], "i": ["R1c", "Rp1c", "R1pb", "Rp1pb"]}


# omission list used by the 2026-12-05 attempt (its "Remark V.2" list), in IEEE variable names:
# R1=0 (Lean primary) -> d..h ; R1c(Lean)=R2c=0 -> d,i ; R1a=R1p(Lean)=R2pa=R2pb=0 -> e..h ;
# R1p(Lean)=R2pb=0 -> g,h ; R2(Lean cognitive)=R1c+R1pb=0 -> i,j,k ; R2p(Lean)=R1pb=0 -> k
GEMINI_RULES = [(["R2c", "R2pa", "R2pb"], "defgh"), (["R2c"], "di"), (["R2pa", "R2pb"], "efgh"),
                (["R2pb"], "gh"), (["R1c", "R1pb"], "ijk"), (["R1pb"], "k")]


def pub_supp_gemini(t, mu):
    obj = [0, 0, 0, mu[1], mu[1], mu[0], mu[0], mu[0]]
    best = -np.inf
    for pat in itertools.product([False, True], repeat=len(GEMINI_RULES)):
        dropped, zero = set(), set()
        for (zs, ds), on in zip(GEMINI_RULES, pat):
            if on:
                dropped |= set(ds); zero |= set(zs)
        A, b, Ae, be = [], [], [], []
        Ae.append(row(["Rp1c"])); be.append(t["a"])
        A.append([-x for x in row(["Rp1c", "Rp1pb"])]); b.append(-t["b"])
        A.append([-x for x in row(["Rp1c", "Rp1pb", "Rp2pb"])]); b.append(-t["c"])
        for k, names in PUB_LE.items():
            if k not in dropped:
                A.append(row(names)); b.append(t[k])
        for n in zero:
            Ae.append(row([n])); be.append(0.0)
        best = max(best, lp_max(obj, A, b, Ae, be))
    return best


def pub_supp(t, mu, allow_omissions=True):
    # mu = (mu_primary, mu_cognitive)
    obj = [0, 0, 0, mu[1], mu[1], mu[0], mu[0], mu[0]]
    best = -np.inf
    pats = itertools.product([False, True], repeat=4) if allow_omissions else [(False,) * 4]
    for pat in pats:
        dropped = [k for k, d in zip("degi", pat) if d]
        A, b, Ae, be = [], [], [], []
        Ae.append(row(["Rp1c"])); be.append(t["a"])
        A.append([-x for x in row(["Rp1c", "Rp1pb"])]); b.append(-t["b"])
        A.append([-x for x in row(["Rp1c", "Rp1pb", "Rp2pb"])]); b.append(-t["c"])
        for k, names in PUB_LE.items():
            if k in dropped:
                continue
            A.append(row(names)); b.append(t[k])
        for k in dropped:
            for n in DROP[k]:
                Ae.append(row([n])); be.append(0.0)
        best = max(best, lp_max(obj, A, b, Ae, be))
    return best


def dirs(n):
    out = [(1.0, 0.0), (0.0, 1.0), (1.0, 1.0)]
    for th in np.linspace(0.05, np.pi / 2 - 0.05, n):
        out.append((math.cos(th), math.sin(th)))
    return out


DIRS = dirs(9)


def rand_aux(thmax=0.2):
    """mixture of a product law and a random law (small theta) -> weak dependence, nonempty regions"""
    sh = (2, 2, 2, 2, 2, KZ)
    th = float(rng.uniform(0.0, thmax))
    prod = np.ones(1)
    for k in sh:
        prod = np.multiply.outer(prod, rng.dirichlet(np.ones(k)))
    prod = prod.reshape(sh)
    rnd = rng.dirichlet(0.4 * np.ones(int(np.prod(sh)))).reshape(sh)
    return (1 - th) * prod + th * rnd


def rand_aux_structured(layout):
    """Superposition-shaped law in published semantics (U2c, U1c, U2pb, U1pb, S, Xc):
    U2c; U2pb|U2c; S|U2c,U2pb; U1c|U2c; U1pb|U2c,U1c; Xc|all (near-deterministic),
    then mixed with a random law (weight th) to create covering costs.
    layout 'pub' returns axes in published order, 'frozen' in frozen order (U0,U1p,U2c,U2p,X1,X2)."""
    p2c = rng.dirichlet(np.ones(2))
    p2pb = rng.dirichlet(np.ones(2), size=2)          # [u2c, u2pb]
    ps = rng.dirichlet(0.5 * np.ones(2), size=(2, 2))  # [u2c, u2pb, s]
    p1c = rng.dirichlet(np.ones(2), size=2)           # [u2c, u1c]
    p1pb = rng.dirichlet(np.ones(2), size=(2, 2))     # [u2c, u1c, u1pb]
    pxc = rng.dirichlet(0.15 * np.ones(KZ), size=(2, 2, 2, 2, 2))
    a = np.einsum("a,ac,ab,abs,acd->acbds", p2c, p2pb, p1c, ps, p1pb)  # axes u2c,u1c,u2pb,u1pb,s
    a = a[..., None] * pxc
    th = float(rng.uniform(0.0, 0.1))
    a = (1 - th) * a + th * rng.dirichlet(0.4 * np.ones(a.size)).reshape(a.shape)
    return a if layout == "pub" else np.transpose(a, (0, 2, 1, 3, 4, 5))


def rand_mix(i, thmax, layout):
    return rand_aux_structured(layout) if i % 2 == 0 else rand_aux(thmax)


def rand_V_sharp():
    return rng.dirichlet(0.2 * np.ones(K1 * K2), size=KZ).reshape(KZ, K1, K2)


def run_R1(ntrials):
    worst = -np.inf
    for it in range(ntrials):
        V = rand_V_sharp()
        paux = rand_mix(it, 0.2, 'frozen')
        J = Joint(attach(paux, V, None, None), FR_NAMES)
        t = frozen_terms(J, ["T", "Y1"])
        # Marton law p' : L=(U0,U2c), A=(X1,U1p), B=U2p ; Y1 (no tag), Y2
        L, A, B = ["U0", "U2c"], ["X1", "U1p"], ["U2p"]
        J1, J2 = J.I(L + A, ["Y1"]), J.I(L + B, ["Y2"])
        I1, I2, K = J.I(A, ["Y1"], L), J.I(B, ["Y2"], L), J.I(A, B, L)
        # I(Z;Y2): Z = F(X1,X2) -- compute via Y2's dependence; use I(X1,X2;Y2) == I(Z;Y2) here
        IZY2 = J.I(["X1", "X2"], ["Y2"])
        for mu in DIRS:
            lhs = frozen_supp(t, mu)
            if lhs > -np.inf:
                FEAS["R1"] += 1
            rhs = max(marton_supp(J1, J2, I1, I2, K, mu), mu[1] * IZY2) + mu[0] * C_TAG
            worst = max(worst, lhs - rhs)
    return worst


def run_R2(ntrials):
    worst = -np.inf
    for it in range(ntrials):
        V = rand_V_sharp()
        paux = rand_mix(it, 0.04, 'pub')
        J = Joint(attach(paux, V, None, None), PB_NAMES)
        t = pub_terms(J, ["T", "Y1"], ["Y2"])
        L, A, B = ["U2c", "U1c"], ["S", "U2pb"], ["U1pb"]
        J1, J2 = J.I(L + A, ["Y1"]), J.I(L + B, ["Y2"])
        I1, I2, K = J.I(A, ["Y1"], L), J.I(B, ["Y2"], L), J.I(A, B, L)
        IZY2 = J.I(["S", "Xc"], ["Y2"])
        IZY1 = J.I(["S", "Xc"], ["Y1"])
        for mu in DIRS:
            lhs = pub_supp(t, mu)
            if lhs > -np.inf:
                FEAS["R2"] += 1
            # comparison: Marton(p')+S_c, plus the axis points used for omission cases
            rhs = max(marton_supp(J1, J2, I1, I2, K, mu), mu[1] * IZY2, mu[0] * IZY1) + mu[0] * C_TAG
            worst = max(worst, lhs - rhs)
    return worst


def base_law(deterministic):
    th = float(rng.uniform(0.0, 1.0))
    pr = np.multiply.outer(np.multiply.outer(rng.dirichlet(np.ones(2)), rng.dirichlet(np.ones(2))),
                           rng.dirichlet(np.ones(2)))
    pwuv = (1 - th) * pr + th * rng.dirichlet(0.5 * np.ones(8)).reshape(2, 2, 2)
    if deterministic:
        f = rng.integers(0, KZ, size=(2, 2, 2))
        pz = np.zeros((2, 2, 2, KZ))
        for w, u, v in itertools.product(range(2), repeat=3):
            pz[w, u, v, f[w, u, v]] = 1
    else:
        pz = rng.dirichlet(0.5 * np.ones(KZ), size=(2, 2, 2))
    return pwuv[..., None] * pz  # (w,u,v,z)


def g(x1, z):
    return F(x1, z)  # swap is an involution: F(x1, g(x1,z)) = z


def tagged_aux(pwuvz, order):
    """order: tuple of 4 aux slots, each 'W','U','V' or None (constant), mapped in sequence to the
    first four axes; then X1 (uniform, indep), X2 = g(X1,Z)."""
    arr = np.zeros((2, 2, 2, 2, 2, KZ))
    for w, u, v, z in itertools.product(range(2), range(2), range(2), range(KZ)):
        pv = pwuvz[w, u, v, z]
        if pv == 0:
            continue
        val = {"W": w, "U": u, "V": v, None: 0}
        idx = tuple(val[o] for o in order)
        for x1 in range(2):
            arr[idx + (x1, g(x1, z))] += 0.5 * pv
    return arr


def base_marton(pwuvz, V):
    full = np.einsum("wuvz,zab->wuvzab", pwuvz, V)
    J = Joint(full, ["W", "U", "V", "Z", "Y1", "Y2"])
    return (J.I(["W", "U"], ["Y1"]), J.I(["W", "V"], ["Y2"]), J.I(["U"], ["Y1"], ["W"]),
            J.I(["V"], ["Y2"], ["W"]), J.I(["U"], ["V"], ["W"]))


def run_R3(ntrials):
    worst = np.inf
    nK = 0
    for _ in range(ntrials):
        V = rand_V()
        pb = base_law(False)
        J1, J2, I1, I2, K = base_marton(pb, V)
        nK += K > I1 + I2
        # frozen order: U0, U1p, U2c, U2p
        embs = [("None", "U", "W", "V"), ("None", None, "W", None)]
        ts = []
        for e in embs:
            o = tuple(None if x == "None" else x for x in e)
            Jt = Joint(attach(tagged_aux(pb, o), V, None, None), FR_NAMES)
            ts.append(frozen_terms(Jt, ["T", "Y1"]))
        for mu in DIRS:
            lhs = max(frozen_supp(t, mu) for t in ts)
            rhs = marton_supp(J1, J2, I1, I2, K, mu) + mu[0] * C_TAG
            worst = min(worst, lhs - rhs)
    return worst, nK


def run_R4(ntrials):
    worst = np.inf
    nK = 0
    for _ in range(ntrials):
        V = rand_V()
        pb = base_law(True)
        J1, J2, I1, I2, K = base_marton(pb, V)
        nK += K > I1 + I2
        # published order: U2c, U1c, U2pb, U1pb
        embs = [(None, "W", "U", "V"), (None, "W", None, None)]
        ts = []
        for o in embs:
            Jt = Joint(attach(tagged_aux(pb, o), V, None, None), PB_NAMES)
            ts.append(pub_terms(Jt, ["T", "Y1"], ["Y2"]))
        for mu in DIRS:
            lhs = max(pub_supp(t, mu, allow_omissions=False) for t in ts)
            rhs = marton_supp(J1, J2, I1, I2, K, mu) + mu[0] * C_TAG
            worst = min(worst, lhs - rhs)
    return worst, nK


def run_R5(ntrials):
    worst = -np.inf
    for _ in range(ntrials):
        kc, kx, m = 3, 4, int(rng.integers(2, 7))
        eps = float(10 ** rng.uniform(-6, -0.5))
        pcx = rng.dirichlet(0.5 * np.ones(kc * kx)).reshape(kc, kx)
        Wc = rng.dirichlet(0.3 * np.ones(m), size=kx)
        We = (1 - eps) * Wc + eps / m
        for Wm in (Wc, We):
            pass
        j0 = pcx[:, :, None] * Wc[None]
        j1 = pcx[:, :, None] * We[None]
        Hc = lambda j: H(j.sum(axis=1).ravel()) - H(j.sum(axis=(1, 2)))
        d = abs(Hc(j0) - Hc(j1))
        bound = h2(min(eps, 0.5)) + eps * math.log2(m)
        worst = max(worst, d - bound)
    return worst


def run_R6():
    eps = 2.0 ** -100
    M = 2_000_000
    # |Y1|,|Y2| <= 2N+5 ; log2(2N+5) <= M+2 ; |T| = 2
    lY = float(M + 2)

    def b(e, logm):
        return -e * math.log2(e) - (1 - e) * math.log1p(-e) / math.log(2) + e * logm

    loss = 2 * b(eps, 1 + lY) + 2 * b(eps, lY) + 2 * b(eps, 1) + b(2 * eps, 2 * lY) + b(2 * eps, 2 * lY)
    gap_bits_hll = 1.8821256327185e-6 / 2 / math.log(2)
    gap_bits_ind = 3.5100965e-6 / 2 / math.log(2)
    return loss, gap_bits_hll, gap_bits_ind


def run_R7(ntrials):
    """frozen(p) vs published(p) at the same law, via the 11-26 renaming
    (Lean U0<->U2c_IEEE, X1<->S, U2c<->U1c, U1p<->U2pb, U2p<->U1pb, X2<->Xc)."""
    worst = -np.inf
    worst_g = -np.inf
    for it in range(ntrials):
        V = rand_V_sharp()
        paux = rand_mix(it, 0.2, 'frozen')
        full = attach(paux, V, None, None)
        Jf = Joint(full, FR_NAMES)
        # Lean axes U0,U1p,U2c,U2p,X1,X2 -> IEEE U2c, U2pb, U1c, U1pb, S, Xc ; reorder to PB_NAMES
        Jp = Joint(np.transpose(full, (0, 2, 1, 3, 4, 5, 6, 7, 8)), PB_NAMES)
        tf = frozen_terms(Jf, ["T", "Y1"])
        tp = pub_terms(Jp, ["T", "Y1"], ["Y2"])
        for mu in DIRS:
            a, b_ = frozen_supp(tf, mu), pub_supp(tp, mu)
            if a > -np.inf:
                worst_g = max(worst_g, a - pub_supp_gemini(tp, mu))
                FEAS["R7"] += 1
                if b_ == -np.inf:
                    FEAS["R7empty"] += 1
                else:
                    worst = max(worst, a - b_)
    return worst, worst_g


if __name__ == "__main__":
    ok = True
    w = run_R1(150)
    print(f"R1 frozen upper (150 laws x {len(DIRS)} dirs, {FEAS['R1']} nonempty law-dirs): max excess = {w:.3e}")
    ok &= FEAS["R1"] > 100
    ok &= w <= TOL
    w = run_R2(150)
    print(f"R2 published-Thm7 upper, printed omissions (150 laws x {len(DIRS)} dirs, {FEAS['R2']} nonempty law-dirs): max excess = {w:.3e}")
    ok &= FEAS["R2"] > 100
    ok &= w <= TOL
    w, nK = run_R3(150)
    print(f"R3 frozen lower (150 base laws, {nK} with K>I1+I2): min slack = {w:.3e}")
    ok &= w >= -TOL
    w, nK = run_R4(150)
    print(f"R4 published lower, no omission used (150 base laws, {nK} with K>I1+I2): min slack = {w:.3e}")
    ok &= w >= -TOL
    w = run_R5(2000)
    print(f"R5 conditional-entropy continuity (2000 trials): max(|dH| - bound) = {w:.3e}")
    ok &= w <= 1e-12
    loss, g1, g2 = run_R6()
    print(f"R6 perturbation loss (bits) <= {float(loss):.4e} ;"
          f" per-use gap (bits): HLL ingredients {float(g1):.4e}, independent {float(g2):.4e}")
    ok &= loss < 3e-23 and g1 > 9e-7
    w, wg = run_R7(150)
    print(f"R7 (side, per-law, {FEAS['R7']} law-dirs with frozen(p) nonempty; published(p) empty in {FEAS['R7empty']}) "
          f"max[frozen(p) - published(p)] over the rest = {w:.3e}  (positive => per-law map fails)")
    print(f"R7b same laws, published region with the 12-05 attempt's omission list: max[frozen(p) - that(p)] = {wg:.3e}")
    print("ALL PASS" if ok else "SOME CHECK FAILED")
    sys.exit(0 if ok else 1)
