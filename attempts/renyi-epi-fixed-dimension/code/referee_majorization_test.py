"""Referee check (2026-12-13): randomized test of the height-comparison step (3).

Lemma under test (d = 1): if f, g are symmetric nonincreasing probability
densities with f <= A and g <= B, and T = u_A * u_B is the convolution of the
uniform densities of heights A and B on centred intervals, then
  int_{-r}^{r} f*g <= int_{-r}^{r} T  for all r   and   int (f*g)^p <= int T^p.
f, g: random symmetric nonincreasing step functions with breakpoints on a grid of
width h (so f*g is exactly piecewise linear with nodes on the grid).  A = max f,
B = max g are their exact maxima and T is evaluated in closed form (trapezoid),
so the only discretisation is the trapezoid rule on the cumulative integrals and
on the p-th powers (error O(h^2)).
Run: .venv/bin/python attempts/renyi-epi-fixed-dimension/code/referee_majorization_test.py
"""
import numpy as np


def run(h, trials=300, seed=1):
    rng = np.random.default_rng(seed)
    n = int(round(3 / h))
    x = np.arange(-n, n + 1) * h           # cell centres
    y = np.arange(-2 * n, 2 * n + 1) * h   # nodes of f*g

    def sym_dec(heights, radii):
        f = np.zeros_like(x)
        for hh, rr in zip(heights, radii):
            f += hh * (np.abs(x) <= rr)
        return f / (h * f.sum())

    def conv(a, b):
        m = 1 << (len(a) + len(b) - 2).bit_length()
        return np.fft.irfft(np.fft.rfft(a, m) * np.fft.rfft(b, m), m)[: len(a) + len(b) - 1] * h

    def T_exact(A, B):
        a, b = 1 / (2 * A), 1 / (2 * B)
        ov = np.clip(np.minimum(a, y + b) - np.maximum(-a, y - b), 0, None)
        return A * B * ov

    def trap_cum(F):
        c = len(F) // 2
        G = F[c:]
        return np.concatenate([[0.0], np.cumsum((G[:-1] + G[1:]) / 2) * h]) * 2

    w1, w2 = np.inf, np.inf
    for _ in range(trials):
        k = rng.integers(1, 6)
        f = sym_dec(rng.random(k), np.sort(rng.random(k))[::-1] * 1.2 + 0.05)
        g = sym_dec(rng.random(k), np.sort(rng.random(k))[::-1] * 1.2 + 0.05)
        H = np.maximum(conv(f, g), 0)
        T = T_exact(f.max(), g.max())
        w1 = min(w1, np.min(trap_cum(T) - trap_cum(H)))
        for p in (2, 5, 20, 100):
            lhs = h * np.sum((H[:-1] ** p + H[1:] ** p) / 2)
            rhs = h * np.sum((T[:-1] ** p + T[1:] ** p) / 2)
            w2 = min(w2, (rhs - lhs) / rhs)
    return w1, w2


for h in (1e-3, 2.5e-4):
    w1, w2 = run(h)
    print(f"h={h:g}: min_r [int_S T - int_S H] = {w1:+.3e};  min rel. slack int T^p - int H^p = {w2:+.3e}")
