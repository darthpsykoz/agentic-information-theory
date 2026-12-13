"""Referee stress test for the four-atom criterion (R) for subadditivity of mutual
f-information over product channels.

Run:  python3 referee_check.py            (about 2-4 minutes, numpy + scipy)
      python3 referee_check.py --quick    (fewer restarts)

What it does (all numbers are float64 unless stated):
  1. Exact-rational re-check of the four-state corner witness of
     2026-12-12-codex-scheduled.md (Claim 1) and of the identity
     gap = sum_{y,z} q_y r_z F(A_y, B_z),  sum q r [T(A,B)+T(B,A)-k d] = 0.
  2. For f = g + kappa|x-1| (g smooth) checks gap(t)/t -> kappa/800 on that witness.
  3. For a list of generators, computes
       (i)  BRUTE: max of I_f(X;YZ) - I_f(X;Y) - I_f(X;Z) over random + locally
            optimised channels (n<=5 states, |Y|,|Z|<=3, Y,Z cond. indep. given X);
       (ii) CRIT : max of F - [T(A,B)+T(B,A) - k d] over random + locally optimised
            positive 4-atom pairs (A,B) with EA=EB=1 (only for C^1 generators with
            f''(1) existing; otherwise the criterion predicts failure outright).
     and reports whether the two verdicts agree.
What it does NOT establish: numerical search can miss violations, so an 'OK'
verdict is evidence, not proof, of subadditivity.
"""
import sys
import warnings
warnings.filterwarnings("ignore")
import numpy as np
from fractions import Fraction as Q
from scipy.optimize import minimize

rng = np.random.default_rng(20261212)
QUICK = "--quick" in sys.argv

# ---------------------------------------------------------------- generators
def power(al):
    if al == 1:
        return (lambda x: x * np.log(x), lambda x: np.log(x) + 1, 1.0)
    if al == 0:
        return (lambda x: -np.log(x), lambda x: -1 / x, 1.0)
    return (lambda x: (x**al - 1) / (al * (al - 1)),
            lambda x: x**(al - 1) / (al - 1), 1.0)

def js():
    f = lambda x: x * np.log(x) - (1 + x) * np.log((1 + x) / 2)
    fp = lambda x: np.log(x) - np.log((1 + x) / 2)
    return f, fp, 0.5          # f''(1) = 1 - 1/2

def lecam():
    f = lambda x: (x - 1)**2 / (x + 1)
    fp = lambda x: (x - 1) * (x + 3) / (x + 1)**2
    return f, fp, 1.0

def kl_plus_sq(beta):          # C^1, f''(1) = 1 + 2 beta only for beta=0: jump in f''
    f = lambda x: x * np.log(x) + beta * np.minimum(x - 1, 0)**2
    fp = lambda x: np.log(x) + 1 + 2 * beta * np.minimum(x - 1, 0)
    return f, fp, None         # f''(1) does not exist when beta != 0

def mix(a, b, w):              # w*a + (1-w)*b
    return (lambda x: w * a[0](x) + (1 - w) * b[0](x),
            lambda x: w * a[1](x) + (1 - w) * b[1](x),
            w * a[2] + (1 - w) * b[2])

GENS = {
    "KL x log x":            (power(1), True),
    "reverse KL -log x":     (power(0), True),
    "chi^2 (alpha=2)":       (power(2), True),
    "alpha=1.5":             (power(1.5), True),
    "alpha=1.1":             (power(1.1), True),
    "alpha=0.9":             (power(0.9), True),
    "alpha=0.5 (Hellinger)": (power(0.5), True),
    "alpha=-1":              (power(-1), True),
    "alpha=3":               (power(3), True),
    "Jensen-Shannon":        (js(), True),
    "Le Cam (x-1)^2/(x+1)":  (lecam(), True),
    "0.9 KL + 0.1 chi^2":    (mix(power(1), power(2), 0.9), True),
    "0.5 KL + 0.5 revKL":    (mix(power(1), power(0), 0.5), True),
    "TV |x-1|/2":            ((lambda x: np.abs(x - 1) / 2, None, None), False),
    "hockey gamma=2":        ((lambda x: np.maximum(x - 2, 0), None, None), False),
    "hockey gamma=1/2":      ((lambda x: np.maximum(x - .5, 0) - .5, None, None), False),
    "KL + 0.05|x-1|":        ((lambda x: x * np.log(x) + .05 * np.abs(x - 1), None, None), False),
    "KL + 0.3 (x-2)_+":      ((lambda x: x * np.log(x) + .3 * np.maximum(x - 2, 0), None, None), False),
    "PL max(0,x-1,(1-x)/2,2x-3)": ((lambda x: np.maximum.reduce([0 * x, x - 1, (1 - x) / 2, 2 * x - 3]), None, None), False),
    "KL + 1.0 min(x-1,0)^2 (f'' jump at 1)": (kl_plus_sq(1.0), False),
}

# ------------------------------------------------------- information quantities
def If(f, p, W):
    """I_f(X;Y) for prior p (n,), channel W (n,m) rows = P(y|x)."""
    q = p @ W
    L = W / q
    return float(np.sum(p[:, None] * q[None, :] * f(L)))

def gap(f, p, W, V):
    n = len(p)
    J = (W[:, :, None] * V[:, None, :]).reshape(n, -1)
    return If(f, p, J) - If(f, p, W) - If(f, p, V)

def softmax(z, axis=-1):
    z = z - z.max(axis=axis, keepdims=True)
    e = np.exp(z)
    return e / e.sum(axis=axis, keepdims=True)

def brute(f, restarts):
    best = -np.inf
    for _ in range(restarts):
        n = rng.integers(2, 6); my = rng.integers(2, 4); mz = rng.integers(2, 4)
        sc = rng.choice([1.0, 3.0, 8.0])
        def unpack(th):
            p = softmax(th[:n])
            W = softmax(th[n:n + n * my].reshape(n, my))
            V = softmax(th[n + n * my:].reshape(n, mz))
            return p, W, V
        def obj(th):
            p, W, V = unpack(th)
            if p.min() < 1e-12 or W.min() < 1e-12 or V.min() < 1e-12:
                return 0.0
            g = gap(f, p, W, V)
            return -g if np.isfinite(g) else 0.0
        th0 = sc * rng.standard_normal(n + n * my + n * mz)
        r = minimize(obj, th0, method="Nelder-Mead",
                     options={"maxiter": 4000, "xatol": 1e-10, "fatol": 1e-14})
        best = max(best, -r.fun)
    return best

# --------------------------------------------------------------- criterion (R)
def Rviol(f, fp, k, w, A, B):
    E = lambda u: float(np.dot(w, u))
    c = E(A * B); d = c - 1
    F = c * E(f(A * B / c)) - E(f(A)) - E(f(B))
    T = lambda U, V: E(U * (V - 1) * fp(U)) + d * E(f(U) - U * fp(U))
    return F - (T(A, B) + T(B, A) - k * d)

def crit(f, fp, k, restarts):
    best = -np.inf
    for _ in range(restarts):
        sc = rng.choice([0.5, 1.5, 3.0])
        def unpack(th):
            w = softmax(th[:4]); a = np.exp(th[4:8]); b = np.exp(th[8:12])
            return w, a / np.dot(w, a), b / np.dot(w, b)
        def obj(th):
            w, A, B = unpack(th)
            if w.min() < 1e-12:
                return 0.0
            v = Rviol(f, fp, k, w, A, B)
            return -v if np.isfinite(v) else 0.0
        r = minimize(obj, sc * rng.standard_normal(12), method="Nelder-Mead",
                     options={"maxiter": 4000, "xatol": 1e-10, "fatol": 1e-14})
        best = max(best, -r.fun)
    return best

# ------------------------------------------------------------- exact checks
def exact_checks():
    prior = [Q(1, 50), Q(1, 50), Q(3, 50), Q(45, 50)]
    p0 = [Q(7, 8), Q(1, 4), Q(1, 24), Q(1, 4)]
    v = [1, -1, 0, 0]
    Wy = [[a, 1 - a] for a in p0]
    def mean(xs): return sum(p * x for p, x in zip(prior, xs))
    def Iabs(W):
        m = [mean(list(col)) for col in zip(*W)]
        return mean([sum(abs(e - mm) for e, mm in zip(row, m)) for row in W])
    for t in (Q(1, 3), Q(1, 7), Q(1, 1000)):
        Wz = [[(1 + t * x) / 2, (1 - t * x) / 2] for x in v]
        J = [[a * b for a in ry for b in rz] for ry, rz in zip(Wy, Wz)]
        assert Iabs(J) - Iabs(Wy) - Iabs(Wz) == t / 400
    print("[exact] corner witness, f=|x-1|: gap = t/400 exactly for t in {1/3,1/7,1/1000}")

    # exact identity: sum q r F = gap, and sum q r (T+T-kd) = 0, for f = x^3 (polynomial,
    # so everything is rational).  f'(x)=3x^2, k=f''(1)=6; normalise f -> f - 3(x-1).
    import random
    random.seed(1)
    f = lambda x: x**3 - 1 - 3 * (x - 1)
    fp = lambda x: 3 * x**2 - 3
    k = 6
    for trial in range(20):
        n = random.randint(2, 4)
        raw = [Q(random.randint(1, 9)) for _ in range(n)]; prior = [r / sum(raw) for r in raw]
        def chan(m):
            rows = []
            for _ in range(n):
                rr = [Q(random.randint(1, 9)) for _ in range(m)]; rows.append([x / sum(rr) for x in rr])
            return rows
        W, V = chan(random.randint(2, 3)), chan(random.randint(2, 3))
        E = lambda xs: sum(p * x for p, x in zip(prior, xs))
        qy = [E([W[i][y] for i in range(n)]) for y in range(len(W[0]))]
        rz = [E([V[i][z] for i in range(n)]) for z in range(len(V[0]))]
        Acol = [[W[i][y] / qy[y] for i in range(n)] for y in range(len(qy))]
        Bcol = [[V[i][z] / rz[z] for i in range(n)] for z in range(len(rz))]
        def I(cols, wts): return sum(w * E([f(a) for a in col]) for w, col in zip(wts, cols))
        Ijoint = 0; sF = 0; sN = 0
        for qq, A in zip(qy, Acol):
            for rr, B in zip(rz, Bcol):
                c = E([a * b for a, b in zip(A, B)]); d = c - 1
                Ijoint += qq * rr * c * E([f(a * b / c) for a, b in zip(A, B)])
                F = c * E([f(a * b / c) for a, b in zip(A, B)]) - E([f(a) for a in A]) - E([f(b) for b in B])
                T = lambda U, Vv: E([u * (vv - 1) * fp(u) for u, vv in zip(U, Vv)]) + d * E([f(u) - u * fp(u) for u in U])
                sF += qq * rr * F; sN += qq * rr * (T(A, B) + T(B, A) - k * d)
        assert sF == Ijoint - I(Acol, qy) - I(Bcol, rz)
        assert sN == 0
    print("[exact] gap = sum q r F and sum q r (T(A,B)+T(B,A)-kd) = 0 on 20 random rational instances (f=x^3)")

def corner_rate():
    prior = np.array([1, 1, 3, 45]) / 50
    p0 = np.array([7 / 8, 1 / 4, 1 / 24, 1 / 4]); Wy = np.stack([p0, 1 - p0], 1)
    v = np.array([1, -1, 0, 0])
    for kap in (0.05, 0.5, 2.0):
        f = lambda x, kap=kap: x * np.log(x) + (x**1.5 - 1) + kap * np.abs(x - 1)
        out = []
        for t in (1e-2, 1e-3, 1e-4):
            Wz = np.stack([(1 + t * v) / 2, (1 - t * v) / 2], 1)
            out.append(gap(f, prior, Wy, Wz) / t)
        print(f"[corner] f = x log x + x^1.5 - 1 + {kap}|x-1|: gap/t at t=1e-2,1e-3,1e-4 = "
              + ", ".join(f"{o:.6g}" for o in out) + f"   (predicted limit kappa/800 = {2 * kap / 800:.6g})")

def corner_r():
    # two-state witness of the corner-at-r step (f differentiable at 1, corner at r)
    for r, f in ((2.0, lambda x: x * np.log(x) + .3 * np.maximum(x - 2, 0)),
                 (0.5, lambda x: x * np.log(x) + .3 * np.maximum(.5 - x, 0))):
        pmass = 0.4 if r == 2 else 0.5
        prior = np.array([pmass, 1 - pmass])
        A = np.array([r, (1 - pmass * r) / (1 - pmass)])
        lam = 0.05
        Wy = np.stack([lam * A, 1 - lam * A], 1)
        v = np.array([1.0, -pmass / (1 - pmass)])
        res = []
        for t in (1e-2, 1e-3):
            Wz = np.stack([(1 + t * v) / 2, (1 - t * v) / 2], 1)
            res.append(gap(f, prior, Wy, Wz) / t)
        print(f"[corner at r={r}] two-state witness: gap/t = " + ", ".join(f"{x:.4g}" for x in res))

def fpp_jump():
    # three-state witness of the f''(1) step for f = x log x + min(x-1,0)^2
    f = GENS["KL + 1.0 min(x-1,0)^2 (f'' jump at 1)"][0][0]
    prior = np.ones(3) / 3; v = np.array([1.0, 0, -1]); h = 0.5
    best = -1
    for sgn in (1, -1):
        A = 1 + sgn * h * np.array([1.0, -1, 0])
        for lam in (1e-2, 1e-3):
            for s in (0.02, 0.05, 0.1):
                for t in (0.02, 0.05, 0.1):
                    Wy = np.stack([lam * A, 1 - lam * A], 1)
                    rp, rm = s / (s + t), t / (s + t)
                    Wz = np.stack([rp * (1 + t * v), rm * (1 - s * v)], 1)
                    g = gap(f, prior, Wy, Wz)
                    if g > best:
                        best, arg = g, (sgn, lam, s, t)
    print(f"[f'' jump] three-state witness for x log x + min(x-1,0)^2: max gap {best:.3e} at (sign,lam,s,t)={arg}")


# ------------------------------------------------- explicit witnesses from the proofs
CORNER_PRIOR = np.array([1, 1, 3, 45]) / 50
CORNER_WY = np.stack([np.array([7 / 8, 1 / 4, 1 / 24, 1 / 4]), 1 - np.array([7 / 8, 1 / 4, 1 / 24, 1 / 4])], 1)
CORNER_V = np.array([1, -1, 0, 0])

def corner_witness(f, t=1e-3):
    Wz = np.stack([(1 + t * CORNER_V) / 2, (1 - t * CORNER_V) / 2], 1)
    return gap(f, CORNER_PRIOR, CORNER_WY, Wz)

def double_rare_witness(f, fp, k, restarts=30, R=4.0):
    """Maximise (R)-violation over 4-atom pairs with bounded raw ratios, then build the
    channel witness: prior = atom weights, Y binary with column A of weight lam,
    Z binary with column B of weight mu.  For smooth f, gap = lam*mu*viol + O(lam mu (lam+mu))."""
    best = (-np.inf, None)
    for _ in range(restarts):
        def unpack(th):
            w = softmax(th[:4]); a = np.exp(R * np.tanh(th[4:8] / R)); b = np.exp(R * np.tanh(th[8:12] / R))
            return w, a / np.dot(w, a), b / np.dot(w, b)
        def obj(th):
            w, A, B = unpack(th)
            v = Rviol(f, fp, k, w, A, B)
            return -v if np.isfinite(v) else 0.0
        r = minimize(obj, 2 * rng.standard_normal(12), method="Nelder-Mead", options={"maxiter": 6000})
        if -r.fun > best[0]:
            best = (-r.fun, unpack(r.x))
    v, (w, A, B) = best
    if v <= 1e-9:
        return v, None
    keep = w > 1e-14
    w, A, B = w[keep] / w[keep].sum(), A[keep], B[keep]
    lam = min(1e-3, 0.5 / A.max()); mu = min(1e-3, 0.5 / B.max())
    W = np.stack([lam * A, 1 - lam * A], 1); V = np.stack([mu * B, 1 - mu * B], 1)
    return v, gap(f, w, W, V) / (lam * mu)

if __name__ == "__main__":
    exact_checks(); corner_rate(); corner_r(); fpp_jump()
    nb, nc = (15, 15) if QUICK else (60, 60)
    print("\nBRUTE = max gap from random+Nelder-Mead channel search; CRIT = max (R)-violation over 4-atom pairs;")
    print("WITNESS = gap of the explicit channel built by the proofs (corner witness at t=1e-3 for")
    print("non-smooth f; double-rare witness gap/(lam mu) from a bounded-range (R)-violator for smooth f).\n")
    print(f"{'generator':40s} {'BRUTE':>10s} {'CRIT':>10s} {'WITNESS':>10s}  verdict(brute|witness) vs criterion")
    for name, ((f, fp, k), smooth) in GENS.items():
        b = brute(f, nb)
        if smooth:
            c = crit(f, fp, k, nc); cviol = c > 1e-9; cs = f"{c:10.2e}"
            if cviol:
                _, wg = double_rare_witness(f, fp, k)
                ws = "   (none)" if wg is None else f"{wg:10.2e}"
            else:
                wg = None; ws = f"{'-':>10s}"
        else:
            cviol = True; cs = f"{'nonsmooth':>10s}"
            wg = corner_witness(f) if name != "KL + 1.0 min(x-1,0)^2 (f'' jump at 1)" else None
            ws = f"{wg:10.2e}" if wg is not None else f"{'(brute)':>10s}"
        found = b > 1e-9 or (wg is not None and wg > 1e-9)
        agree = "agree" if found == cviol else "DISAGREE"
        print(f"{name:40s} {b:10.2e} {cs} {ws}  {'VIOL' if found else 'ok  '} vs {'VIOL' if cviol else 'ok  '}  {agree}")

    # finer power-family scan: f_alpha = (x^alpha - 1)/(alpha(alpha-1))
    print("\npower family scan (CRIT max violation, unbounded 4-atom search):")
    for al in (-0.5, 0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0, 1.02, 1.1, 1.5, 2.0):
        f, fp, k = power(al)
        print(f"  alpha={al:5}: CRIT {crit(f, fp, k, nc // 2):.3e}")
