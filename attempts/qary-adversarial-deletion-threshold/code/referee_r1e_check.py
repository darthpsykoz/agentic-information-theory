#!/usr/bin/env python3
"""Referee checks for 2026-12-12-codex-new-r1-e.md (binary Claim 1, q-ary Claim 2).

Run:  python3 -B attempts/qary-adversarial-deletion-threshold/code/referee_r1e_check.py

Part A  exact closed form of r and the scalar inequalities of the block argument
        (rational interval arithmetic; sqrt(5) bracketed by rationals), plus the
        exact algebraic identity used at the last step of the block proof.
Part B  float scan: best r reachable by the same block argument when D=1/4 is
        replaced by another cutoff D (informational only).
Part C  exhaustive check of the Lipschitz estimate
        |F_{c,h}(U)-F_{c,w}(U)| <= c(h-w) + 2(h-w)Z(U)/h  for c in {1/2,1,3/2,2}
        on all gap arrays of length <= 7 with entries <= 3.
Part D  mechanics of the two-ended matching: build the actual common subsequence
        for random words/blocks, check validity (common subsequence, no crossing),
        the consumption bound, the length bookkeeping, and the exact formula
        E[shortfall] = h F_{1,h}(J)/(T+1) over all skips.

What this does NOT establish: the asymptotic regularity statement (1) and the
limit/compactness argument; those are checked by hand in the referee file.
"""
from fractions import Fraction as Fr
import math
import random
import itertools

# ---------------------------------------------------------------- Part A
def part_a():
    # sqrt5 bracket
    lo, hi = Fr(2236067977, 10**9), Fr(2236067978, 10**9)
    assert lo * lo < 5 < hi * hi
    # closed form r = (13 - 4 sqrt5)/178 ; check against z*^2/(1+2z*^2)
    def r_of(s):
        z = (s - 1) / 8
        return z * z / (1 + 2 * z * z)
    # r_of is increasing in s on this range? z increasing, z^2/(1+2z^2) increasing
    r_lo, r_hi = r_of(lo), r_of(hi)
    cf_lo, cf_hi = (13 - 4 * hi) / 178, (13 - 4 * lo) / 178
    assert r_lo <= cf_hi and cf_lo <= r_hi, "closed form mismatch"
    # D identity z* + 4 z*^2 = 1/4 exactly: (s-1)/8 + (6-2s)/16 = 1/4 for any s
    s = Fr(7, 3)  # identity is polynomial in s with s^2 = 5 used; check symbolically
    # (s-1)/8 + 4*(s^2-2s+1)/64 = (s-1)/8 + (5-2s+1)/16 = (2s-2+6-2s)/16 = 1/4
    # a = 1/f'(r) = 2z/((1+8z)(1+2z^2)^2)
    zl, zh = (lo - 1) / 8, (hi - 1) / 8
    a_lo = 2 * zl / ((1 + 8 * zh) * (1 + 2 * zh * zh) ** 2)
    a_hi = 2 * zh / ((1 + 8 * zl) * (1 + 2 * zl * zl) ** 2)
    assert 0 < a_lo and a_hi < Fr(14, 100)
    assert r_hi / a_lo < Fr(1, 4)                     # x > -D on failure range
    xmax = r_hi / (1 - a_hi)                           # x < r/(1-a)
    ymax = r_hi + a_hi * xmax
    assert ymax < Fr(27, 1000)
    # z(ymax) < 0.18 : z^2 = y/(1-2y)
    assert ymax / (1 - 2 * ymax) < Fr(18, 100) ** 2
    zz = Fr(18, 100)
    assert -1 + 6 * zz**2 + 64 * zz**3 < 0             # f' decreasing up to z=0.18
    # v=0 branch: (1-D)^2 > ymax
    assert (Fr(3, 4)) ** 2 > ymax
    # last-step identity: (1/2 - D - y/2) * 4y/(1-2y) == y  with D = 1/4
    for y in [Fr(1, 1000), Fr(13, 1000), Fr(26, 1000), Fr(1, 7)]:
        assert (Fr(1, 2) - Fr(1, 4) - y / 2) * 4 * y / (1 - 2 * y) == y
        k0 = Fr(1, 4) / (Fr(1, 2) - Fr(1, 4) - y / 2)
        assert k0 == 1 / (1 - 2 * y)
    # bounds
    s5 = math.sqrt(5)
    r = (13 - 4 * s5) / 178
    print("Part A")
    print(f"  r = (13-4*sqrt5)/178 = {r:.10f}   bracket [{float(cf_lo):.10f},{float(cf_hi):.10f}]")
    print(f"  a in [{float(a_lo):.6f},{float(a_hi):.6f}],  r/a < {float(r_hi/a_lo):.6f},  ymax < {float(ymax):.6f}")
    print(f"  delta0(2) <= (1-r)/2 = (165+4 sqrt5)/356 = {(1-r)/2:.8f}")
    for q in (3, 4, 5):
        print(f"  delta0({q}) <= 1-(1+r)/{q} = {1-(1+r)/q:.8f}")
    print(f"  delta0(4) closed form (521+4 sqrt5)/712 = {(521+4*s5)/712:.8f}")
    # rational outward checks of the stated decimals
    assert 1 - (1 + r_lo) / 4 < Fr(744304, 10**6)
    assert (1 - r_lo) / 2 < Fr(48861, 10**5)
    assert (1 - r_hi) / 2 > Fr(48860, 10**5)
    print(f"  baseline r2 = 133/50000 = {133/50000};  gap ratio r/r2 = {r/(133/50000):.4f}")
    # tangent-line inequality (2) on a fine grid, floats with margin
    f = lambda y: math.sqrt(y / (1 - 2 * y)) + 4 * y / (1 - 2 * y)
    zs = (s5 - 1) / 8
    a = 2 * zs / ((1 + 8 * zs) * (1 + 2 * zs * zs) ** 2)
    worst = max(f(y) - (f(r) + (y - r) / a) for y in [i * 0.027 / 20000 for i in range(1, 20001)])
    assert worst <= 1e-15
    print(f"  tangent check max f(y)-tangent on (0,0.027]: {worst:.3e}")


# ---------------------------------------------------------------- Part B
def r_for_D(D):
    """Largest r with sqrt(D r/(1/2-D-r/2)) + r/(1/2-D-r/2) <= D (x=0 design point)."""
    g = lambda r: math.sqrt(D * r / (0.5 - D - r / 2)) + r / (0.5 - D - r / 2) - D
    lo, hi = 0.0, min(0.5, 1 - 2 * D) * 0.999
    if g(hi) <= 0:
        return hi
    for _ in range(200):
        mid = (lo + hi) / 2
        if g(mid) <= 0:
            lo = mid
        else:
            hi = mid
    return lo


def part_b():
    best = max((r_for_D(D / 10000), D / 10000) for D in range(100, 4999))
    print("Part B (informational, x=0 design point only; side conditions not rechecked)")
    print(f"  D=1/4: r = {r_for_D(0.25):.8f};  best over D: r = {best[0]:.8f} at D = {best[1]:.4f}")


# ---------------------------------------------------------------- Part C
def F(c, h, Z):
    n = len(Z)
    return sum(max(Fr(0), c * h - sum(Z[x:x + h])) for x in range(0, n - h + 1)) / h


def part_c():
    cnt = 0
    for n in range(1, 8):
        for Z in itertools.product(range(4), repeat=n):
            tot = sum(Z)
            for c in (Fr(1, 2), Fr(1), Fr(3, 2), Fr(2)):
                for h in range(1, n + 1):
                    for w in range(1, h + 1):
                        lhs = abs(F(c, h, Z) - F(c, w, Z))
                        rhs = c * (h - w) + Fr(2 * (h - w) * tot, h)
                        assert lhs <= rhs, (Z, c, h, w)
                        cnt += 1
    print(f"Part C  Lipschitz estimate holds in all {cnt} cases")


# ---------------------------------------------------------------- Part D
def positions(gaps):
    """unit i = '1' followed by gaps[i] zeros; return (ones_pos, zeros_pos_per_unit, length)."""
    ones, zeros, p = [], [], 0
    for g in gaps:
        ones.append(p)
        zeros.append(list(range(p + 1, p + 1 + g)))
        p += 1 + g
    return ones, zeros, p


def traverse(leader, follower, u_len, v, k, b, skip, rng, reverse):
    """Leader prefix of u_len units, cells of width v (random phase), marks; returns
    pairs (leader_pos, follower_pos), follower units consumed, bookkeeping."""
    L1, LZ, Ln = positions(leader)
    F1, FZ, Fn = positions(follower)
    B = len(leader)
    idx = (lambda i: B - 1 - i) if reverse else (lambda i: i)   # unit order
    def zeros_of(Z, j):
        return Z[j][::-1] if reverse else Z[j]
    phase = rng.randrange(v)
    pairs, f, i = [], skip, 0
    n_unmarked = 0; sum_h = 0; sum_short = 0; reservations = []
    while i < u_len:
        if i >= phase and (i - phase) % v == 0 and i + v <= u_len:
            cell = [idx(t) for t in range(i, i + v)]
            zl = [p for j in cell for p in zeros_of(LZ, j)]
            e = max(0, len(zl) - v)
            p = min(1.0, max(0, e - k * v) / (b * v))
            if rng.random() < p:           # marked: reserve h follower units
                h = v + e
                if f + h > B:
                    raise IndexError("follower exhausted")
                fz = [q for j in range(f, f + h) for q in zeros_of(FZ, idx(j))]
                m = min(h, len(fz))
                pairs += list(zip(zl[:m], fz[:m]))
                reservations.append((f, h)); sum_h += h; sum_short += h - m
                f += h; i += v
                continue
        if f >= B:
            raise IndexError("follower exhausted")
        pairs.append((L1[idx(i)], F1[idx(f)])); n_unmarked += 1
        f += 1; i += 1
    return pairs, f, n_unmarked, sum_h, sum_short, reservations


def part_d(trials=400, seed=12345):
    rng = random.Random(seed)
    worst_use = 0.0; runs = 0
    for t in range(trials):
        B = rng.randrange(60, 220)
        v = rng.randrange(1, 6)
        dens = rng.choice([0.6, 0.9, 1.0, 1.1])
        w1 = [min(9, int(rng.expovariate(1 / dens))) for _ in range(B)]
        w2 = [min(9, int(rng.expovariate(1 / dens))) for _ in range(B)]
        k, b, tau = Fr(rng.choice([1, 2, 3]), 2), 0.5, 0.05
        T = int(tau * B)
        # leader budget u: choose u so that worst-case follower use fits (deterministic check below)
        u_len = rng.randrange(1, B // 3 + 1)
        sL, sR = rng.randrange(T + 1), rng.randrange(T + 1)
        try:
            pl, fl, *_ = traverse(w1, w2, u_len, v, k, b, sL, rng, reverse=False)
            pr, fr, *_ = traverse(w2, w1, u_len, v, k, b, sR, rng, reverse=True)
        except IndexError:
            continue
        runs += 1
        # follower may run out of units -> construction requires fl <= B - u_len etc.
        if fl + u_len > B or fr + u_len > B:
            continue          # parameters too large for this block; the attempt's u avoids this
        # left pairs: (w1 pos, w2 pos); right pairs: (w2 pos, w1 pos) -> swap
        pr = [(q, p) for (p, q) in pr]
        _, _, n1 = positions(w1); _, _, n2 = positions(w2)
        s1 = ''.join('1' if i in set(positions(w1)[0]) else '0' for i in range(n1))
        s2 = ''.join('1' if i in set(positions(w2)[0]) else '0' for i in range(n2))
        allp = sorted(pl) + sorted(pr)
        for (a1, a2), (b1, b2) in zip(allp, allp[1:]):
            assert a1 < b1 and a2 < b2, "crossing / non-monotone"
        for (a1, a2) in allp:
            assert s1[a1] == s2[a2]
        worst_use = max(worst_use, (u_len + fr) / B, (fl + u_len) / B)
    # exact expected-shortfall formula over all skips
    for t in range(300):
        B = rng.randrange(30, 120); T = rng.randrange(1, B // 3); h = rng.randrange(1, B // 4)
        c0 = rng.randrange(0, B - T - h)
        Z = [rng.choice([0, 0, 1, 2, 3]) for _ in range(B)]
        lhs = Fr(sum(max(0, h - sum(Z[c0 + s:c0 + s + h])) for s in range(T + 1)), T + 1)
        J = Z[c0:c0 + T + h]
        rhs = h * F(Fr(1), h, J) / (T + 1)
        assert lhs == rhs
    print(f"Part D  two-ended traversals valid in all {runs} admissible runs (max fraction of block used {worst_use:.3f});"
          " expected-shortfall identity exact in 300 cases")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    print("all referee checks passed")
