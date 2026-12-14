"""Referee check (2026-12-13): unrestricted numerical minimisation in d = 1.

Minimise R(f,g) = N_p(f*g) / (N_p(f) + N_p(g)) over pairs of step-function
densities on a uniform grid (cell width h, cells centred at i*h, NOT forced to
be symmetric or monotone).  For step functions on a common grid, f*g is exactly
piecewise linear with nodes H_k = h * sum_i f_i g_{k-i}; the final reported
ratio uses the exact formula  int_{cell} (linear)^p = h (a^{p+1}-b^{p+1})/((p+1)(a-b)),
so every reported value is the true ratio of an explicit pair of densities and
hence a rigorous-up-to-floating-point UPPER bound on c*(p,1).
Optimiser: Adam on log-densities (softmax normalisation), gradients computed
from a 10-point Gauss-Legendre rule per cell (accurate to ~1e-12 relative here).
Compares the best value found with C_p = (1/2)((p+1)/2)^{2/(p-1)} (two equal
intervals) and prints p*(C_p - best), which the target's Claim 1 says -> 0.
Run: .venv/bin/python attempts/renyi-epi-fixed-dimension/code/referee_d1_minimize.py
"""
import sys
import numpy as np

GL_T, GL_W = np.polynomial.legendre.leggauss(10)
GL_T = (GL_T + 1) / 2
GL_W = GL_W / 2


def conv(a, b):
    n = len(a) + len(b) - 1
    m = 1 << (n - 1).bit_length()
    return np.fft.irfft(np.fft.rfft(a, m) * np.fft.rfft(b, m), m)[:n]


def log_exact_powint(H, h, p):
    """log of int (piecewise-linear H)^p, computed after scaling by max H."""
    Hm = H.max()
    a, b = H[:-1] / Hm, H[1:] / Hm
    out = np.empty_like(a)
    close = np.abs(a - b) <= 1e-7 * np.maximum(a, b) + 1e-300
    m = (a[close] + b[close]) / 2
    out[close] = m ** p
    nc = ~close
    out[nc] = (a[nc] ** (p + 1) - b[nc] ** (p + 1)) / ((p + 1) * (a[nc] - b[nc]))
    return p * np.log(Hm) + np.log(h * out.sum())


def log_powsum(f, h, p):
    fm = f.max()
    return p * np.log(fm) + np.log(h * np.sum((f / fm) ** p))


def ratio_exact(f, g, h, p):
    H = h * conv(f, g)
    H = np.concatenate([[0.0], np.maximum(H, 0), [0.0]])
    e = -2.0 / (p - 1)
    lNh = e * log_exact_powint(H, h, p)
    lNf, lNg = e * log_powsum(f, h, p), e * log_powsum(g, h, p)
    top = max(lNf, lNg)
    return np.exp(lNh - top - np.log(np.exp(lNf - top) + np.exp(lNg - top)))


def obj_grad(u, v, h, p):
    f = np.exp(u - u.max()); f /= h * f.sum()
    g = np.exp(v - v.max()); g /= h * g.sum()
    H = np.maximum(h * conv(f, g), 0)
    Hm = H.max()
    Hp = np.concatenate([[0.0], H, [0.0]]) / Hm
    a, b = Hp[:-1], Hp[1:]
    X = a[:, None] * (1 - GL_T) + b[:, None] * GL_T
    Mh = h * np.sum(X ** p @ GL_W)
    D = p * X ** (p - 1)
    dM = np.zeros_like(Hp)
    dM[:-1] += h * (D * (1 - GL_T)) @ GL_W
    dM[1:] += h * (D * GL_T) @ GL_W
    dlogM = dM[1:-1] / (Hm * Mh)
    e = -2.0 / (p - 1)
    fm, gm = f.max(), g.max()
    Uh = h * np.sum((f / fm) ** p); Vh = h * np.sum((g / gm) ** p)
    lNf = e * (p * np.log(fm) + np.log(Uh)); lNg = e * (p * np.log(gm) + np.log(Vh))
    wf = 1 / (1 + np.exp(lNg - lNf)); wg = 1 - wf
    logM = p * np.log(Hm) + np.log(Mh)
    top = max(lNf, lNg)
    obj = e * logM - (top + np.log(np.exp(lNf - top) + np.exp(lNg - top)))
    dH = e * dlogM
    full = conv(dH[::-1], g)[::-1]
    gf = h * full[len(g) - 1: len(g) - 1 + len(f)]
    full = conv(dH[::-1], f)[::-1]
    gg = h * full[len(f) - 1: len(f) - 1 + len(g)]
    gf += -wf * e * h * p * (f / fm) ** (p - 1) / (fm * Uh)
    gg += -wg * e * h * p * (g / gm) ** (p - 1) / (gm * Vh)
    gu = f * (gf - h * np.sum(f * gf))
    gv = g * (gg - h * np.sum(g * gg))
    return obj, gu, gv, f, g


def run(p, cells_per_unit, half_width=1.0, iters=6000, init="box", seed=0, lr=0.05):
    h = 1.0 / cells_per_unit
    x = (np.arange(-int(half_width * cells_per_unit), int(half_width * cells_per_unit) + 1)) * h
    rng = np.random.default_rng(seed)
    if init == "box":
        base = np.where(np.abs(x) <= 0.5, 0.0, -8.0)
    elif init == "gauss":
        base = -x ** 2 / (2 * 0.15 ** 2)
    else:
        base = -np.abs(x) / 0.2
    u = base + 0.3 * rng.standard_normal(len(x))
    v = base + 0.3 * rng.standard_normal(len(x)) if init != "box" else np.where(np.abs(x - 0.05) <= 0.45, 0.0, -8.0)
    mu = [np.zeros_like(u), np.zeros_like(v)]; nu = [np.zeros_like(u), np.zeros_like(v)]
    b1, b2 = 0.9, 0.999
    best = (np.inf, None, None)
    for t in range(1, iters + 1):
        obj, gu, gv, f, g = obj_grad(u, v, h, p)
        if obj < best[0]:
            best = (obj, f.copy(), g.copy())
        for j, gr in enumerate((gu, gv)):
            mu[j] = b1 * mu[j] + (1 - b1) * gr
            nu[j] = b2 * nu[j] + (1 - b2) * gr * gr
        step = lr * (0.3 if t > iters // 2 else 1.0)
        u -= step * (mu[0] / (1 - b1 ** t)) / (np.sqrt(nu[0] / (1 - b2 ** t)) + 1e-12)
        v -= step * (mu[1] / (1 - b1 ** t)) / (np.sqrt(nu[1] / (1 - b2 ** t)) + 1e-12)
    f, g = best[1], best[2]
    return ratio_exact(f, g, h, p), f, g, x, h


def main():
    ps = [float(a) for a in sys.argv[1:]] or [2, 5, 10, 20, 40, 80]
    print("   p     C_p (equal intervals)   best found      p*(C_p-best)   init   cells/unit")
    for p in ps:
        cpu = int(max(200, 12 * p))
        Cp = 0.5 * ((p + 1) / 2) ** (2 / (p - 1))
        results = []
        for init in ("box", "gauss", "laplace"):
            r, f, g, x, h = run(p, cpu, init=init)
            results.append((r, init, f, g, x, h))
        r, init, f, g, x, h = min(results, key=lambda z: z[0])
        print(f"{p:5.0f}   {Cp:.10f}            {r:.10f}   {p*(Cp-r):+.5f}     {init:7s} {cpu}")
        # profile diagnostics: L1 distance of f, g (after common dilation N_p(f)=1 for the larger) to unit interval
        Nf = np.exp(-2 / (p - 1) * log_powsum(f, h, p)); Ng = np.exp(-2 / (p - 1) * log_powsum(g, h, p))
        lam = 1 / np.sqrt(max(Nf, Ng))  # dilation x -> lam x so the larger power becomes 1
        def l1_to_box(u):
            # dilated density u_lam(y) = u(y/lam)/lam on grid y = lam x; centre by mean
            m = h * np.sum(x * u)
            y = lam * (x - m); ul = u / lam
            return lam * h * np.sum(np.abs(ul - (np.abs(y) <= 0.5)))
        print(f"        min(N_f,N_g)/max = {min(Nf,Ng)/max(Nf,Ng):.6f}; L1 dist to unit box: f {l1_to_box(f):.4f}, g {l1_to_box(g):.4f}")


if __name__ == "__main__":
    main()
