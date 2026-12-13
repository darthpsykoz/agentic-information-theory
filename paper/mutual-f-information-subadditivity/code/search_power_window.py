"""Numerical evidence for Remark 3 (NOT a proof).

Multistart Nelder-Mead search for violations of the four-atom inequality (R),
    V(A,B) = F(A,B) - T(A,B) - T(B,A) + f''(1) d  > 0,
for the power generators f_alpha(x) = (x^alpha - 1)/(alpha(alpha-1)), f''(1) = 1.

Parameterization: m in {2,3,4} atoms; log-weights and log-values are clipped to
[-28, 14] (so masses down to about e^-28 = 7e-13 relative to the largest, and raw
values in [e^-28, e^14] before the exact renormalization E A = E B = 1).
The objective is V / max(1, |d|).  The best point found is re-evaluated in
80-digit decimal arithmetic, because float64 cancellation produces spurious
positive values of order 1e-15.

Run:  python3 search_power_window.py [alpha ...]      (numpy, scipy; a few minutes per alpha)
Default alphas: 0.6 (control: Corollary 2 predicts V/d -> (1-a-a^2)/(a(1-a)) = 1/6),
                0.62, 0.65, 0.7, 0.75, 0.9, 0.99.  Seed 7, 150 starts per alpha.
"""
import sys
import decimal
import numpy as np
from scipy.optimize import minimize

D = decimal.Decimal
decimal.getcontext().prec = 80


def run(alpha, seed=7, starts=150):
    rng = np.random.default_rng(seed)
    beta = 1 / (alpha * (alpha - 1))
    f = lambda x: beta * (x ** alpha - 1)
    fp = lambda x: x ** (alpha - 1) / (alpha - 1)

    def V(w, A, B):
        c = np.sum(w * A * B); d = c - 1
        F = c * np.sum(w * f(A * B / c)) - np.sum(w * f(A)) - np.sum(w * f(B))
        T = lambda X, Y: np.sum(w * X * (Y - 1) * fp(X)) + d * np.sum(w * (f(X) - X * fp(X)))
        return F - T(A, B) - T(B, A) + d, d

    def unpack(th, m):
        th = np.clip(th, -28, 14)
        lw = th[:m]; w = np.exp(lw - lw.max()); w /= w.sum()
        a = np.exp(th[m:2 * m]); b = np.exp(th[2 * m:])
        return w, a / np.sum(w * a), b / np.sum(w * b)

    def V_hp(w, A, B):
        w = [D(float(x)) for x in w]; s = sum(w); w = [x / s for x in w]
        A = [D(float(x)) for x in A]; B = [D(float(x)) for x in B]
        ea = sum(x * y for x, y in zip(w, A)); eb = sum(x * y for x, y in zip(w, B))
        A = [x / ea for x in A]; B = [x / eb for x in B]
        al = D(repr(alpha)); be = 1 / (al * (al - 1))
        ff = lambda x: be * ((x.ln() * al).exp() - 1)
        fq = lambda x: (x.ln() * (al - 1)).exp() / (al - 1)
        c = sum(x * y * z for x, y, z in zip(w, A, B)); d = c - 1
        F = (c * sum(x * ff(y * z / c) for x, y, z in zip(w, A, B))
             - sum(x * ff(y) for x, y in zip(w, A)) - sum(x * ff(y) for x, y in zip(w, B)))
        T = lambda X, Y: (sum(x * p * (q - 1) * fq(p) for x, p, q in zip(w, X, Y))
                          + d * sum(x * (ff(p) - p * fq(p)) for x, p in zip(w, X)))
        return F - T(A, B) - T(B, A) + d, d

    best = (-np.inf, None)
    for _ in range(starts):
        m = int(rng.integers(2, 5))
        th = np.concatenate([rng.uniform(-25, 0, m), rng.uniform(-12, 12, m), rng.uniform(-12, 12, m)])
        obj = lambda th: -(lambda v: v[0] / max(1.0, abs(v[1])))(V(*unpack(th, m)))
        with np.errstate(all="ignore"):
            r = minimize(obj, th, method="Nelder-Mead",
                         options={"maxiter": 4000, "xatol": 1e-10, "fatol": 1e-16})
        if np.isfinite(r.fun) and -r.fun > best[0]:
            best = (-r.fun, unpack(r.x, m))
    v, d = V_hp(*best[1])
    print(f"alpha={alpha}: best float objective {best[0]:.3e}; "
          f"80-digit recheck V={float(v):.6e}, d={float(d):.6e}, V/max(1,|d|)={float(v / max(D(1), abs(d))):.6e}")


if __name__ == "__main__":
    alphas = [float(a) for a in sys.argv[1:]] or [0.6, 0.62, 0.65, 0.7, 0.75, 0.9, 0.99]
    for a in alphas:
        run(a)
