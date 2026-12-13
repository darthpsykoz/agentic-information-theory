#!/usr/bin/env python3
"""Floating-point referee cross-checks (NOT certified) for
attempts/oblivious-transfer-capacity-bsc/2026-12-13-claude-opus-5-5-label-barrier.md.
Standard library only.  Checks:
 (1) Claim 3: brute-force RP functional over input bias pi and 2-point posterior laws
     (lower convex envelope via grid) vs. the closed form h(p) - Delta(p); argmax at pi = 1/2.
 (2) Claim 3 threshold: Delta(p) > 2h(p)-1 iff p < (1-2^{-1/2})/2.
 (3) Claim 4: log2(1+(p/(1-p))^{2(1-2p)}) <= Delta(p) <= 7.1 p^2 on a grid of (0,0.01];
     Delta(p)/(p^2 log2 e) -> 1.
 (4) Claim 5: crossover p_x of RP(p) - h(2p)/2.
 (5) Claim 6: c = min_{x<=1/4} (h(x)+2x)/(x(1-2x)); positivity threshold of the codex bound.
 (6) Claim 1: random position-label "toy protocols" are not needed; instead we check the
     closed form g_p(1/2) = h(2p)/2 and h(p) - h(2p)/2 >= p on a grid.
"""
import math

LOG2E = 1 / math.log(2)


def h(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def star(t, p):
    return p + t * (1 - 2 * p)


def psi(p, t):
    return h(t) + 2 * h(p) - 2 * h(star(t, p))


def Delta(p, n=20000):
    # golden-section refinement after a coarse grid
    best_t = max((k / (2 * n) for k in range(n + 1)), key=lambda t: psi(p, t))
    a, b = max(0.0, best_t - 1 / (2 * n)), min(0.5, best_t + 1 / (2 * n))
    g = (math.sqrt(5) - 1) / 2
    for _ in range(100):
        c, d = b - g * (b - a), a + g * (b - a)
        if psi(p, c) > psi(p, d):
            b = d
        else:
            a = c
    t = (a + b) / 2
    return max(psi(p, t), psi(p, 0.5), 0.0), t


def rp_bruteforce(p, pis=41, grid=801):
    """max_pi min over 2-point posterior laws with mean pi of H(X|Y) - E psi(theta)."""
    th = [k / (grid - 1) for k in range(grid)]
    negpsi = [-psi(p, t) for t in th]
    best = (-1, None)
    for i in range(1, pis):
        pi = i / pis
        hxy = h(pi) + h(p) - h(star(pi, p))          # H(X|Y) = H(X)+H(Y|X)-H(Y)
        # lower convex envelope at pi over 2-point laws on the grid
        env = float("inf")
        for a in range(grid):
            if th[a] > pi:
                break
            for b in range(grid - 1, -1, -1):
                if th[b] < pi:
                    break
                if th[b] == th[a]:
                    env = min(env, negpsi[a])
                    continue
                w = (th[b] - pi) / (th[b] - th[a])
                env = min(env, w * negpsi[a] + (1 - w) * negpsi[b])
        val = hxy + env
        if val > best[0]:
            best = (val, pi)
    return best


if __name__ == "__main__":
    print("(1) brute-force RP vs closed form")
    for p in (0.02, 0.05, 0.1, 0.13, 0.2, 0.3):
        bf, pi = rp_bruteforce(p, pis=21, grid=401)
        cf = h(p) - Delta(p)[0]
        print(f"   p={p}: brute={bf:.6f} at pi={pi:.3f}; closed={cf:.6f}; min(h,1-h)={min(h(p),1-h(p)):.6f}")
    p1 = (1 - 2 ** -0.5) / 2
    print(f"(2) p1 = {p1:.6f}")
    for p in (p1 - 0.01, p1 - 0.001, p1 + 0.001, p1 + 0.01):
        D, t = Delta(p)
        print(f"   p={p:.5f}: Delta - (2h-1) = {D - (2*h(p)-1):+.3e} (argmax t={t:.4f})")
    print("(3) Claim 4 sandwich on (0, 0.01]")
    worst_up, worst_lo = 0, 1e9
    for k in range(1, 201):
        p = 0.01 * k / 200
        D = Delta(p)[0]
        lo = math.log2(1 + (p / (1 - p)) ** (2 * (1 - 2 * p)))
        worst_up = max(worst_up, D / p**2)
        worst_lo = min(worst_lo, D - lo)
    print(f"   max Delta/p^2 = {worst_up:.4f} (claimed <= 7.1); min(Delta - lower) = {worst_lo:.3e}")
    for p in (1e-3, 1e-4, 1e-5):
        print(f"   p={p}: Delta/(p^2 log2 e) = {Delta(p, n=200000)[0]/(p*p*LOG2E):.5f}")
    print("(4) crossover of RP - h(2p)/2")
    a, b = 0.1345, 0.1352
    f = lambda p: h(p) - Delta(p)[0] - h(2 * p) / 2
    print(f"   f(0.1345)={f(a):+.3e}, f(0.1352)={f(b):+.3e}")
    for _ in range(50):
        m = (a + b) / 2
        a, b = (m, b) if f(m) > 0 else (a, m)
    print(f"   p_x ~ {a:.6f}")
    print("(5) Claim 6 constant and codex bound")
    xs = [k / 100000 for k in range(1, 25001)]
    c, x = min(((h(x) + 2 * x) / (x * (1 - 2 * x)), x) for x in xs)
    print(f"   c = {c:.4f} at x = {x:.4f}")

    def codex(p):
        best = -1
        m = 1
        while True:
            d = 1 - (1 - p) ** m
            if d > 0.25:
                break
            best = max(best, h(p) - (h(d) + 2 * d) / (m * (1 - 2 * d)))
            m += 1
        return best
    for p in (1e-4, 1e-3, 5e-3, 0.0108, 0.011):
        print(f"   p={p}: codex bound={codex(p):+.5f}, (h(p)-codex)/p={(h(p)-codex(p))/p:.3f}, h(2p)/2={h(2*p)/2:.5f}")
    print("(6) h(p) - h(2p)/2 - p >= 0 on grid:",
          min(h(p) - h(2 * p) / 2 - p for p in [k / 10000 for k in range(1, 2501)]) >= -1e-15)
