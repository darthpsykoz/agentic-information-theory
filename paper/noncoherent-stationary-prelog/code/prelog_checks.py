"""Finite-dimensional sanity checks for the manuscript
"Exact Pre-Log Regimes of Noncoherent Stationary MIMO Fading Channels with Band-Limited Doppler".

None of these computations proves an asymptotic statement; they illustrate and cross-check
finite ingredients of the proofs in double precision.

  1. Ideal witness (Lemma 7): least singular value of the ideal Jacobian for several
     (m, R, b, L); it does not depend on N = mL, and it exceeds the explicit constant
     sigma_0 = min{ s_1 / (2(||C||_F + 1)), 1/2 }, where s_1 is the smallest least singular
     value over the shifted-band submatrices C[cols + t, cols] (computed by enumeration).
  2. Key inequality of Theorem 1 (Lemma 3):
        log det(I + c sum_i D_{x_i} T_n(1_S) D_{x_i}^*) >= |S| sum_k log(1 + c ||x_k||^2)
     on random inputs with very unequal powers and interval / two-band S.
  3. Tone approximation (Lemma 4): every length-N tone with frequency in an arc of length mu
     lies within (N+a) cos(pi eps)^a of a fixed space of dimension <= (mu+2eps)(N+2a)+1.
  4. Exact rational table of pre-log values: Theorem 1 upper bound, Theorem 2 lower bound,
     the Etkin-Tse benchmark max_m m(1-m mu), and the value of eq. (4) of Salim-Slock (2008).

Usage:  python3 prelog_checks.py        (NumPy only; about 20 s)
"""
from fractions import Fraction as Fr
import itertools

import numpy as np

rng = np.random.default_rng(20261213)


# ----------------------------------------------------------------------------- helpers
def tones(N, freqs):
    k = np.arange(N)[:, None]
    return np.exp(2j * np.pi * k * np.asarray(freqs, float)[None, :] / N)


def banded_C(m, R):
    q = R - m
    C = np.zeros((R, m), complex)
    for r in range(R):
        for i in range(m):
            if 0 <= r - i <= q:
                C[r, i] = rng.normal() + 1j * rng.normal()
    return C


def ideal_jacobian(m, R, b, L, C):
    """Columns: all m*N input samples (time domain) and, for every link (r,i), the fading
    directions z^j/sqrt(N), 0 <= j < d = (R-m) b.  Witness U_i = z^{iL}, H_ri = c_ri z^{(r-i)b}."""
    q = R - m
    d, N = q * b, m * L
    assert L >= R * b
    U = [tones(N, [i * L])[:, 0] for i in range(m)]
    Phi = tones(N, range(d)) / np.sqrt(N)
    cols = []
    for i in range(m):
        blk = np.zeros((R * N, N), complex)
        for r in range(R):
            if 0 <= r - i <= q:
                blk[r * N:(r + 1) * N, :] = np.diag(C[r, i] * tones(N, [(r - i) * b])[:, 0])
        cols.append(blk)
    for r in range(R):
        for i in range(m):
            blk = np.zeros((R * N, d), complex)
            blk[r * N:(r + 1) * N, :] = U[i][:, None] * Phi
            cols.append(blk)
    return np.hstack(cols)


def s1_constant(C, m, R):
    """min over integer intervals cols=[i0,i1] in [0,m-1] and shifts t in [0,q] of
    sigma_min(C[cols+t, cols]) -- the square shifted-band minors used in Lemma 7."""
    q = R - m
    best = np.inf
    for i0 in range(m):
        for i1 in range(i0, m):
            cols = list(range(i0, i1 + 1))
            for t in range(q + 1):
                rows = [i + t for i in cols]
                s = np.linalg.svd(C[np.ix_(rows, cols)], compute_uv=False)[-1]
                best = min(best, s)
    return best


# ----------------------------------------------------------------------------- 1
def section_1():
    print("== 1. Ideal witness: sigma_min vs N, and the explicit constant sigma_0 ==")
    for (m, R) in [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (2, 5)]:
        C = banded_C(m, R)
        s1 = s1_constant(C, m, R)
        B = np.linalg.norm(C)
        sig0 = min(s1 / (2 * (B + 1)), 0.5)
        mins = []
        for b in [1, 2, 3, 4]:
            for extra in [0, 3]:
                L = R * b + extra
                J = ideal_jacobian(m, R, b, L, C)
                mins.append((m * L, np.linalg.svd(J, compute_uv=False)[-1]))
        smin = min(s for _, s in mins)
        smax = max(s for _, s in mins)
        print(f"   (m,R)=({m},{R}): N in {sorted({n for n, _ in mins})}; sigma_min range "
              f"[{smin:.6f}, {smax:.6f}];  s_1={s1:.4f}, sigma_0={sig0:.4f};  "
              f"sigma_min >= sigma_0: {smin >= sig0 - 1e-12}")


# ----------------------------------------------------------------------------- 2
def toeplitz_indicator(n, intervals):
    k = np.arange(n)
    D = k[:, None] - k[None, :]
    T = np.zeros((n, n), complex)
    for lo, hi in intervals:
        with np.errstate(divide="ignore", invalid="ignore"):
            val = (np.exp(2j * np.pi * D * hi) - np.exp(2j * np.pi * D * lo)) / (2j * np.pi * D)
        val[D == 0] = hi - lo
        T += val
    return T


def section_2(trials=300):
    print("\n== 2. Key inequality of Theorem 1 (relative slack must be >= 0) ==")
    worst = np.inf
    for trial in range(trials):
        n = int(rng.integers(4, 40))
        T = int(rng.integers(1, 4))
        if trial % 2 == 0:
            lo = rng.uniform(-0.5, 0.3)
            S = [(lo, lo + rng.uniform(0.02, 0.2))]
        else:
            S = [(-0.4, -0.4 + rng.uniform(0.02, 0.15)), (0.1, 0.1 + rng.uniform(0.02, 0.2))]
        mu = sum(h - l for l, h in S)
        TS = toeplitz_indicator(n, S)
        x = rng.normal(size=(T, n)) + 1j * rng.normal(size=(T, n))
        x *= 10 ** rng.uniform(-6, 6, size=(1, n))
        x[:, rng.random(n) < 0.2] = 0
        c = 10 ** rng.uniform(-3, 0)
        K = sum(np.diag(x[i]) @ TS @ np.diag(x[i]).conj() for i in range(T))
        ev = np.clip(np.linalg.eigvalsh((c * K + (c * K).conj().T) / 2), 0, None)
        lhs = np.sum(np.log1p(ev))
        rhs = mu * np.sum(np.log1p(c * np.sum(np.abs(x) ** 2, axis=0)))
        worst = min(worst, (lhs - rhs) / max(1.0, abs(rhs)))
    print(f"   {trials} trials: min relative slack = {worst:.3e}")


# ----------------------------------------------------------------------------- 3
def section_3():
    print("\n== 3. Tone approximation (Lemma 4) ==")
    for (N, a, eps, mu) in [(60, 40, 0.1, 0.2), (100, 60, 0.08, 0.3), (160, 90, 0.06, 0.25)]:
        M = N + 2 * a
        lo, hi = 0.1, 0.1 + mu
        f = np.arange(M) / M
        inside = ((f - lo) % 1) <= (hi - lo)
        dist = np.minimum(np.abs(((f - lo + 0.5) % 1) - 0.5), np.abs(((f - hi + 0.5) % 1) - 0.5))
        keep = inside | (dist < eps)
        V = (np.exp(2j * np.pi * np.outer(np.arange(M), f[keep])) / np.sqrt(M))[a:a + N, :]
        Q, s, _ = np.linalg.svd(V, full_matrices=False)
        Q = Q[:, s > 1e-13 * s[0]]
        worst = 0.0
        for lam in np.linspace(lo, hi, 400):
            e = np.exp(2j * np.pi * np.arange(N) * lam)
            worst = max(worst, np.linalg.norm(e - Q @ (Q.conj().T @ e)))
        print(f"   N={N} a={a} eps={eps} mu={mu}: dim={Q.shape[1]} <= {(mu + 2 * eps) * M + 1:.1f};"
              f" max residual={worst:.1e} <= bound {(N + a) * np.cos(np.pi * eps) ** a:.1e}")


# ----------------------------------------------------------------------------- 4
def upper(T, R, mu):
    return min(Fr(T), R * (1 - mu))


def lower(T, R, mu):
    ms = range(1, min(T, R - 1) + 1) if R >= 2 else []
    return max([Fr(0)] + [min(Fr(m), R * (1 - m * mu)) for m in ms])


def etkin_tse(T, R, mu):
    return max([Fr(0)] + [m * (1 - m * mu) for m in range(1, min(T, R) + 1)])


def salim_slock(T, R, mu):
    k = min(Fr(T), Fr(R), 1 / (2 * mu))
    return k * (1 - k * mu)


def section_4():
    print("\n== 4. Exact pre-log values (fractions) ==")
    print("   (T,R,mu): upper(Thm1)  lower(Thm2)  EtkinTse  SalimSlock-eq(4)")
    for (T, R) in [(1, 2), (1, 3), (2, 3), (2, 4), (3, 5)]:
        for mu in [Fr(1, 20), Fr(1, 10), Fr(1, 6), Fr(1, 4), Fr(1, 3), Fr(1, 2), Fr(2, 3), Fr(4, 5)]:
            u, l, e, s = upper(T, R, mu), lower(T, R, mu), etkin_tse(T, R, mu), salim_slock(T, R, mu)
            tag = "EXACT" if u == l else "gap"
            flag = "  <-- eq.(4) is not the pre-log" if (u == l and s != u) else ""
            print(f"   ({T},{R},{str(mu):>4}): {str(u):>5} {str(l):>5}  {str(e):>6}  {str(s):>6}  {tag}{flag}")


if __name__ == "__main__":
    section_1()
    section_2()
    section_3()
    section_4()
