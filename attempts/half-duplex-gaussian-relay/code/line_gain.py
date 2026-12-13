"""Switching gain of the half-duplex Gaussian line network (S13 = 0), real model, nats.

A(g)  = g/2 log(1 + a/g)                 relay-listen cut (source power a/g in listen slots)
B(g)  = (1-g)/2 log(1 + r/(1-g))         deterministic relay->destination cut
D(g)  = sup{ I(X; X+N) : E X^2 <= r, P(X=0) >= g }   random-switch relay->destination cut
C_det = max_g min(A, B),   C_rand = max_g min(A, D)  (Cardone et al. 2014, Thm 3; real version)
Ubar  = max_g min(A, B + h(g))           entropy-relaxed upper bound on C_rand

D(g) is computed by a Blahut-Arimoto iteration on a grid with the atom constraint
P(0) >= g enforced exactly in each (exact) alternating-maximisation step.
This file gives *numerical estimates* (lower bounds on D up to quadrature error).
"""
import numpy as np

LOG2 = np.log(2.0)


def A(g, a):
    g = np.asarray(g, float)
    return np.where(g > 0, 0.5 * g * np.log1p(a / np.maximum(g, 1e-300)), 0.0)


def B(g, r):
    t = 1.0 - np.asarray(g, float)
    return np.where(t > 0, 0.5 * t * np.log1p(r / np.maximum(t, 1e-300)), 0.0)


def h(g):
    g = np.clip(np.asarray(g, float), 1e-300, 1 - 1e-16)
    return -(g * np.log(g) + (1 - g) * np.log1p(-g))


class AtomAWGN:
    """Capacity of Y = X + N(0,1) with E X^2 <= r and P(X = 0) >= g, on an x grid."""

    def __init__(self, xmax, nx=401, ny=4001):
        self.x = np.linspace(-xmax, xmax, nx)
        if not np.any(self.x == 0):
            raise ValueError("grid must contain 0")
        self.i0 = int(np.argmin(np.abs(self.x)))
        self.y = np.linspace(-xmax - 9, xmax + 9, ny)
        self.dy = self.y[1] - self.y[0]
        W = np.exp(-0.5 * (self.y[None, :] - self.x[:, None]) ** 2) / np.sqrt(2 * np.pi)
        self.W = W / (W.sum(1, keepdims=True) * self.dy)
        self.logW = np.log(np.maximum(self.W, 1e-300))

    def mi(self, p):
        q = p @ self.W
        d = (self.W * (self.logW - np.log(np.maximum(q, 1e-300))[None, :])).sum(1) * self.dy
        return float(p @ d), d

    def solve_lam(self, g, lam, iters=3000, p=None, tol=1e-11):
        x2 = self.x ** 2
        if p is None:
            p = np.exp(-lam * x2)
            p /= p.sum()
        for _ in range(iters):
            I, d = self.mi(p)
            c = np.log(np.maximum(p, 1e-300)) + d - lam * x2
            c -= c.max()
            pn = np.exp(c)
            pn /= pn.sum()
            if pn[self.i0] < g:  # enforce atom: raise P(0) to g, rescale the rest
                rest = 1.0 - pn[self.i0]
                pn = pn * (1 - g) / rest
                pn[self.i0] = g
            if np.abs(pn - p).max() < tol:
                p = pn
                break
            p = pn
        I, _ = self.mi(p)
        return I, float(p @ x2), p

    def D(self, g, r, lam_lo=1e-4, lam_hi=50.0, n=40):
        """Bisect the power multiplier so that E X^2 = r (C(r) is concave, so this is the
        constrained maximum)."""
        p = None
        lo, hi = np.log(lam_lo), np.log(lam_hi)
        best = None
        for _ in range(n):
            mid = 0.5 * (lo + hi)
            I, P, p = self.solve_lam(g, np.exp(mid), p=p, iters=600)
            if P > r:
                lo = mid
            else:
                hi = mid
                best = (I, P, p.copy())
        if best is None:
            I, P, p = self.solve_lam(g, np.exp(hi), iters=3000)
            best = (I, P, p)
        return best


def crossing(f_inc, f_dec, lo=1e-9, hi=1 - 1e-9, n=60):
    """max_g min(f_inc(g), f_dec(g)) for f_inc increasing, f_dec non-increasing."""
    for _ in range(n):
        m = 0.5 * (lo + hi)
        if f_inc(m) < f_dec(m):
            lo = m
        else:
            hi = m
    m = 0.5 * (lo + hi)
    return min(f_inc(m), f_dec(m)), m


def C_det(a, r):
    return crossing(lambda g: float(A(g, a)), lambda g: float(B(g, r)))


def U_bar(a, r, ng=20001):
    g = np.linspace(1e-9, 1 - 1e-9, ng)
    v = np.minimum(A(g, a), B(g, r) + h(g))
    i = int(np.argmax(v))
    return float(v[i]), float(g[i])


if __name__ == "__main__":
    import sys
    # Ubar - C_det landscape (closed-form, no BA): an upper bound on the gain.
    best = (0, None)
    for adb in np.arange(-20, 61, 1.0):
        for rdb in np.arange(-20, 61, 1.0):
            a, r = 10 ** (adb / 10), 10 ** (rdb / 10)
            cd, _ = C_det(a, r)
            ub, _ = U_bar(a, r)
            if ub - cd > best[0]:
                best = (ub - cd, (adb, rdb))
    print("max (Ubar - C_det) on grid [bits]:", best[0] / LOG2, "at (a_dB, r_dB) =", best[1])
