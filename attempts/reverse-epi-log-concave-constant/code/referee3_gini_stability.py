"""Referee-3: numerical checks of Claim 3 (Gini-entropy stability) of
2026-12-13-gemini-4-neon-audit-and-extensions.md.

For a log-concave Z: s = e^{h-1}, G = E|Z-Z'|, eta = 1 - G/s, Z* = decreasing
rearrangement, eta1 = 1 - G*/s, eta2 = (G* - G)/s.  We check on near-exponential families
  (i)   KL(f_{Z*} || Exp(s)) <= (e-1) sqrt(6 eta1)       and  ||f_{Z*} - Exp(s)||_1 <= 3 eta1^{1/4}
  (ii)  min_c,sigma ||f_Z - f_{c + sigma s E}||_1 <= 45 eta^{1/4}
  (iii) min_sigma ||f_{(Z-m)/s} - f_{sigma(E - log 2)}||_1 <= 225 eta^{1/4}
and print the observed ratios (distance / eta^{1/4}) to show how loose the constants are.
Also (iv) checks the layer-cake identity (S4) on asymmetric Laplace laws by quadrature.

Usage: python3 referee3_gini_stability.py
"""
import numpy as np
from scipy import integrate

DX = 2e-4
X = np.arange(-30, 60, DX)
E1 = np.e - 1


def stats(f):
    f = f / (f.sum() * DX)
    F = np.cumsum(f) * DX
    G = 2 * np.sum(F * (1 - F)) * DX
    m = f > 0
    h = -np.sum(f[m] * np.log(f[m])) * DX
    s = np.exp(h - 1)
    med = X[np.searchsorted(F, 0.5)]
    return f, F, G, h, s, med


def rearr(f):
    """decreasing rearrangement placed on [0, inf) of the same grid"""
    v = np.sort(f)[::-1]
    out = np.zeros_like(f)
    i0 = np.searchsorted(X, 0.0)
    n = min(len(v), len(X) - i0)
    out[i0:i0 + n] = v[:n]
    return out


def expdens(scale, shift=0.0, sign=1):
    t = sign * (X - shift)
    return np.where(t >= 0, np.exp(-np.clip(t, 0, None) / scale) / scale, 0.0)


def l1(a, b):
    return np.sum(np.abs(a - b)) * DX


def best_shift_l1(f, s):
    """min over shift c and sign of ||f - f_{c + sigma s E}||_1 (coarse+fine scan)"""
    best = 9.0
    for sign in (1, -1):
        # start from the location where the jump would be
        cs = np.linspace(-3 * s, 3 * s, 121) + (X[np.argmax(f)])
        for c in cs:
            best = min(best, l1(f, expdens(s, c, sign)))
        cbest = None
    return best


def check(name, f):
    f, F, G, h, s, med = stats(f)
    eta = 1 - G / s
    fs = rearr(f)
    fs, Fs, Gs, hs, ss, meds = stats(fs)
    eta1 = 1 - Gs / s
    eta2 = (Gs - G) / s
    # KL(f* || Exp(s)) for f* on [0, inf)
    m = fs > 0
    kl = np.sum(fs[m] * (np.log(fs[m]) + np.log(s) + X[m] / s)) * DX
    d_star = l1(fs, expdens(s))
    d45 = best_shift_l1(f, s)
    # median-centred, rescaled distance to sigma(E - log 2)
    xs = (X - med) / s
    g = np.interp(X, xs, f * s, left=0, right=0)
    d225 = min(l1(g, expdens(1.0, -np.log(2), 1)), l1(g, expdens(1.0, np.log(2), -1)))
    e4 = max(eta, 1e-300) ** 0.25
    star = (f"||f*-E||/eta1^.25={d_star/eta1**0.25:.2f} (<=3) | " if eta1 > 1e-5
            else f"eta1~0 (grid), ||f*-E||={d_star:.1e} | ")
    print(f"{name:20s} eta={eta:.3e} eta1={eta1:.3e} eta2={eta2:.2e} | "
          f"KL*={kl:.2e} <= {E1*np.sqrt(6*max(eta1,0)):.2e} | " + star +
          f"d45/eta^.25={d45/e4:.2f} (<=45) | d225/eta^.25={d225/e4:.2f} (<=225)")
    assert kl <= E1 * np.sqrt(6 * max(eta1, 0)) + 2e-4   # grid tolerance
    assert d45 <= 45 * e4 + 1e-3 and d225 <= 225 * e4 + 1e-3


def main():
    for T in [8.0, 5.0, 3.0]:                    # truncated exponential on [0, T]
        check(f"trunc Exp [0,{T}]", np.where((X >= 0) & (X <= T), np.exp(-X), 0.0))
    for k in [1.02, 1.1, 1.3]:                   # Gamma(k), log-concave for k >= 1
        check(f"Gamma({k})", np.where(X > 0, np.power(np.clip(X, 1e-300, None), k - 1) * np.exp(-X), 0.0))
    for b in [0.01, 0.05, 0.2]:                  # asymmetric Laplace, scales 1 and b
        check(f"AL(1,{b})", np.where(X >= 0, np.exp(-np.clip(X, 0, None)), np.exp(np.clip(X, None, 0) / b)))
    for a in [0.05, 0.2]:                        # flat cap then exponential tail
        check(f"flat cap a={a}", np.where(X < 0, 0.0, np.where(X < a, 1.0, np.exp(-(X - a)))))
    for k in [1.05, 1.2]:                        # Weibull(k)
        check(f"Weibull({k})", np.where(X > 0, k * np.power(np.clip(X, 1e-300, None), k - 1) * np.exp(-np.power(np.clip(X, 0, None), k)), 0.0))

    # (iv) layer-cake identity (S4) on AL(a, b): G* - G = 2 int int_{v1<v2} L(v2) a12 b12
    for a, b in [(1.0, 1.0), (1.0, 0.25), (2.0, 0.5)]:
        M = 1 / (a + b)
        # in t-variables v = M e^{-t}: A = b t, B = a t, L = (a+b) t, dv = M e^{-t} dt
        # v1 < v2  <=>  t1 > t2
        val = integrate.dblquad(
            lambda t1, t2: 2 * (a + b) * t2 * (b * (t1 - t2)) * (a * (t1 - t2)) * M * M
            * np.exp(-t1 - t2), 0, np.inf, lambda t2: t2, lambda t2: np.inf)[0]
        f = np.where(X >= 0, np.exp(-np.clip(X, 0, None) / a), np.exp(np.clip(X, None, 0) / b))
        _, _, G, _, _, _ = stats(f)
        print(f"(S4) AL({a},{b}): G* - G = {a + b - G:.6f}; layer-cake integral = {val:.6f}")


if __name__ == "__main__":
    main()
