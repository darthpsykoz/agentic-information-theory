"""Referee numerics for Claim 2:  e^{2h(X+Y)} <= 2 (e^{2h(X)} + e^{2h(Y)}).

For each pair of log-concave densities (given by closed form and a list of
kink points) the sum density f_S is computed at piecewise Gauss-Legendre nodes
by adaptive quadrature (scipy.integrate.quad), and h(S), T_S, G_S, M_S are
integrated with breakpoints at all kinks.  Inputs h, G, T are computed the
same way.  The script also evaluates, for every pair, each analytic bound in
the target's proof chain (Jensen bound, bound (1) with L=(r+2)/3, the hazard
lower bound H + L^2 T_S >= (1+L^2 t)/(1+t)), to test every intermediate
inequality on concrete laws.  Floating-point evidence only (not a proof).
"""
import numpy as np
from scipy import integrate

GL_N = 24
gx, gw = np.polynomial.legendre.leggauss(GL_N)
Q = dict(limit=300, epsabs=1e-14, epsrel=1e-12)


class Law:
    def __init__(self, name, pdf, a, b, kinks=()):
        self.name, self.a, self.b = name, a, b
        self.kinks = sorted(set([a, b] + list(kinks)))
        raw = pdf
        mass = sum(integrate.quad(raw, u, v, **Q)[0] for u, v in zip(self.kinks, self.kinks[1:]))
        self.pdf = lambda x: raw(x) / mass if self.a <= x <= self.b else 0.0

    def reflect(self):
        L = Law.__new__(Law)
        L.name, L.a, L.b = "-(" + self.name + ")", -self.b, -self.a
        L.kinks = sorted(-k for k in self.kinks)
        p = self.pdf
        L.pdf = lambda x: p(-x)
        return L

    def scale(self, c, shift=0.0):
        L = Law.__new__(Law)
        L.name = "%g*(%s)%+g" % (c, self.name, shift)
        L.a, L.b = c * self.a + shift, c * self.b + shift
        L.kinks = [c * k + shift for k in self.kinks]
        p = self.pdf
        L.pdf = lambda x: p((x - shift) / c) / c
        return L


def nodes(kinks, maxlen=0.2):
    xs, ws = [], []
    for u, v in zip(kinks, kinks[1:]):
        n = max(1, int(np.ceil((v - u) / maxlen)))
        e = np.linspace(u, v, n + 1)
        for p, q in zip(e, e[1:]):
            xs.append((q - p) / 2 * gx + (p + q) / 2)
            ws.append((q - p) / 2 * gw)
    return np.concatenate(xs), np.concatenate(ws)


def stats_from_nodes(z, w, f):
    pos = f > 0
    h = -np.sum(w[pos] * f[pos] * np.log(f[pos]))
    T = 2 * np.sum(w * f * f)
    mass = np.sum(w * f)
    # G = 2 int F (1 - F); F at nodes from the exact antiderivative of the
    # degree-(GL_N-1) Legendre interpolant on each Gauss subinterval
    L = np.polynomial.legendre
    F = np.empty_like(f)
    base = 0.0
    for k in range(0, len(f), GL_N):
        fk, wk = f[k:k + GL_N], w[k:k + GL_N]
        half = np.sum(wk) / 2
        ci = L.legint(L.legfit(gx, fk, GL_N - 1))
        F[k:k + GL_N] = base + half * (L.legval(gx, ci) - L.legval(-1.0, ci))
        base += np.sum(wk * fk)
    G = 2 * np.sum(w * F * (1 - F))
    return h, T, G, mass


def input_stats(X):
    z, w = nodes(X.kinks)
    f = np.array([X.pdf(t) for t in z])
    h, T, G, mass = stats_from_nodes(z, w, f)
    return h, T, G, mass


def sum_density(X, Y):
    lo, hi = X.a + Y.a, X.b + Y.b
    ks = sorted(set(kx + ky for kx in X.kinks for ky in Y.kinks))
    ks = [k for k in ks if lo <= k <= hi]
    z, w = nodes(ks)
    f = np.empty_like(z)
    for i, t in enumerate(z):
        a, b = max(X.a, t - Y.b), min(X.b, t - Y.a)
        if a >= b:
            f[i] = 0.0
            continue
        pts = sorted(set([k for k in X.kinks if a < k < b] + [t - k for k in Y.kinks if a < t - k < b]))
        f[i] = integrate.quad(lambda x: X.pdf(x) * Y.pdf(t - x), a, b, points=pts or None, **Q)[0]
    return z, w, f


def analyse(X, Y, verbose=True):
    hX, TX, GX, mX = input_stats(X)
    hY, TY, GY, mY = input_stats(Y)
    z, w, f = sum_density(X, Y)
    hS, TS, GS, mS = stats_from_nodes(z, w, f)
    MS = f.max()
    ratio = np.exp(2 * hS) / (np.exp(2 * hX) + np.exp(2 * hY))
    # --- the target's proof chain, normalised so min(G) = 1, X the larger ---
    if GX < GY:
        hX, TX, GX, hY, TY, GY = hY, TY, GY, hX, TX, GX
    lam = 1 / GY
    r = GX * lam
    s, b = np.exp(hX - 1) * lam, np.exp(hY - 1) * lam
    TXn = TX / lam
    hSn, GSn, TSn, MSn = hS + np.log(lam), GS * lam, TS / lam, MS / lam
    target = 1 + 0.5 * np.log(2 * (s * s + b * b))
    jensen = 2 + np.log(GSn / 2)
    L = (r + 2) / 3
    x = max(1 - s * TXn, 0.0)
    t = (1 - x) / s
    out = dict(ratio=ratio, r=r, s=s, b=b, x=x, claim1=(1 - r / s) - x * x / 9)
    out["jensen_ok"] = hSn <= jensen + 1e-9
    if L * MSn <= 0.5:
        b1 = np.log(2 * L) + 0.5 + (GSn - L * L * TSn) / (2 * L)
        out["bound1_ok"] = hSn <= b1 + 1e-9
        H = r + 1 - GSn
        out["hazard_ok"] = H + L * L * TSn >= (1 + L * L * t) / (1 + t) - 1e-9
        out["chain"] = b1
    else:
        out["chain"] = 1 + np.log(2 * L)
        out["bound1_ok"] = out["hazard_ok"] = None
    out["final_ok"] = (r >= 9 / 4) or (out["chain"] <= target + 1e-7)
    if verbose:
        print("%-46s ratio=%.9f  r=%.4f s=%.4f b=%.4f x=%.4f  LM<=1/2:%s  J/1/haz/final ok: %s %s %s %s"
              % (X.name + " + " + Y.name, ratio, r, s, b, x, L * MSn <= 0.5,
                 out["jensen_ok"], out["bound1_ok"], out["hazard_ok"], out["final_ok"]))
    return out


exp1 = Law("Exp(1)", lambda x: np.exp(-x), 0.0, 50.0)


def trunc_exp(B):
    return Law("TExp[0,%g]" % B, lambda x: np.exp(-x), 0.0, float(B))


def gamma(k):
    from math import lgamma
    return Law("Gamma(%g)" % k, lambda x: np.exp((k - 1) * np.log(x) - x - lgamma(k)) if x > 0 else 0.0,
               0.0, 60.0 + 4 * k)


def asym_lap(lam):
    return Law("AsymLap(%g)" % lam, lambda x: np.exp(-x) if x >= 0 else np.exp(lam * x),
               -50.0 / lam, 50.0, kinks=[0.0])


def expquad(c):
    return Law("ExpQuad(%g)" % c, lambda x: np.exp(-x - c * x * x), 0.0, 50.0)


def weib(k):
    return Law("Weibull(%g)" % k, lambda x: k * x ** (k - 1) * np.exp(-x ** k) if x > 0 else 0.0,
               0.0, 50.0 ** (1 / k) + 1)


unif = Law("U[0,1]", lambda x: 1.0, 0.0, 1.0)
gauss = Law("N(0,1)", lambda x: np.exp(-x * x / 2), -12.0, 12.0)
lap = Law("Laplace", lambda x: np.exp(-abs(x)), -50.0, 50.0, kinks=[0.0])
tri = Law("Tri[0,1]", lambda x: 2 * (1 - x), 0.0, 1.0)


if __name__ == "__main__":
    import time
    t0 = time.time()
    pairs = [(exp1, exp1.reflect())]  # extremal: expect 2
    pairs += [(exp1, exp1)]           # same orientation: e^{2 gamma}/2 ~ 1.586
    for a in [0.5, 0.8, 0.95, 1.05, 1.5, 3.0]:
        pairs.append((exp1, exp1.reflect().scale(a)))
    for B in [3, 6, 10, 20]:
        pairs.append((exp1, trunc_exp(B).reflect()))
    for k in [1.02, 1.1, 1.5, 3]:
        pairs.append((exp1, gamma(k).reflect()))
        pairs.append((exp1, weib(k).reflect()))
    for lam in [3, 10, 50]:
        pairs.append((exp1, asym_lap(lam).reflect()))
        pairs.append((asym_lap(lam), asym_lap(lam).reflect()))
    for c in [0.01, 0.1]:
        pairs.append((exp1, expquad(c).reflect()))
        pairs.append((expquad(c), expquad(c).reflect()))
    for X, Y in [(unif, unif), (unif, exp1.reflect()), (gauss, exp1), (gauss, gauss), (lap, lap),
                 (lap, exp1), (tri, tri.reflect()), (unif, gauss), (exp1, unif.scale(3))]:
        pairs.append((X, Y))
    worst = 0
    bad = []
    for X, Y in pairs:
        o = analyse(X, Y)
        worst = max(worst, o["ratio"]) if not (X is exp1 and Y.name == "-(Exp(1))") else worst
        for key in ["jensen_ok", "bound1_ok", "hazard_ok", "final_ok"]:
            if o[key] is False:
                bad.append((X.name, Y.name, key))
        assert o["claim1"] >= -1e-7, o
    print("max ratio over non-extremal pairs: %.9f" % worst)
    print("failed intermediate checks:", bad)
    print("time %.1fs" % (time.time() - t0))
