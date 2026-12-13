#!/usr/bin/env python3
"""Reproducible checks for the two-ended pair bound (Theorem 2 and Appendix B).

Run:  python3 -B code/two_ended_constants.py      (from the paper directory; ~15 s)

Part 1  Exact arithmetic in Q(sqrt5): z* = (sqrt5-1)/8 solves z + 4z^2 = 1/4,
        r = z*^2/(1+2 z*^2) = (13-4 sqrt5)/178, the thresholds
        (1-r)/2 = (165+4 sqrt5)/356, 1-(1+r)/3 = (343+4 sqrt5)/534,
        1-(1+r)/4 = (521+4 sqrt5)/712, and a = 1/f'(r) in closed form.
Part 2  Outward-rounded decimal statements, using a rational bracket of sqrt5
        (every printed upper bound is checked to be strictly above the exact value).
Part 3  Scalar side conditions of the block argument (Appendix B): r/a < 1/4,
        y_max = r/(1-a), z(y_max) < 0.18, concavity criterion -1+6z^2+64z^3 < 0,
        (1-D)^2 > y_max, and the tangent-line inequality f(y) <= D + (y-r)/a on a grid.
Part 4  Exhaustive check of the threshold Lipschitz estimate (Lemma 2)
        |F_{c,h}(U)-F_{c,w}(U)| <= c(h-w) + 2(h-w) z(U)/h, all 1 <= w <= h
        (including h > |U|), c in {1/2, 1, 3/2, 2, 5/2}, arrays of length <= 6
        with entries <= 3.
Part 5  Threshold token-demand invariance (Lemma 7) on small arrays: with p demands
        per position and q tokens per zero, every dyadic cell of width w has exactly
        q (c w - z)_+ unmet demands after its level (c = p/q), and the phase average
        of full-cell deficits equals F_{c,w}(U).
Part 6  Mechanics of the two-ended traversal (Lemma 11): random blocks, random marks
        and skips; the constructed string is a common subsequence of both blocks, the
        two traversals of each word do not overlap, and the length bookkeeping holds;
        the expected follower shortfall equals h F_{1,h}(J)/(T+1) exactly.
Part 7  Informational float scan (not used in any proof): the design-point value of r
        when the cutoff D = 1/4 is replaced by another D (Remark 2).

What this does NOT establish: the asymptotic statements (Proposition 3, Lemmas 8-11,
Proposition 4, Theorem 2); those are proved analytically in the paper.
"""
from fractions import Fraction as Fr
from math import isqrt, sqrt
import itertools
import random


# ----------------------------------------------------------------- Q(sqrt5)
class Q5:
    """Exact element p + q*sqrt(5) with rational p, q."""

    def __init__(self, p, q=0):
        self.p, self.q = Fr(p), Fr(q)

    def __add__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return Q5(self.p + o.p, self.q + o.q)

    __radd__ = __add__

    def __neg__(self):
        return Q5(-self.p, -self.q)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Q5) else Q5(o)))

    def __rsub__(self, o):
        return Q5(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return Q5(self.p * o.p + 5 * self.q * o.q, self.p * o.q + self.q * o.p)

    __rmul__ = __mul__

    def inv(self):
        n = self.p * self.p - 5 * self.q * self.q
        assert n != 0
        return Q5(self.p / n, -self.q / n)

    def __truediv__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return self * o.inv()

    def __rtruediv__(self, o):
        return Q5(o) * self.inv()

    def __eq__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return self.p == o.p and self.q == o.q

    def bracket(self, lo, hi):
        """Rational interval containing the value, given lo < sqrt5 < hi."""
        a, b = self.p + self.q * lo, self.p + self.q * hi
        return (min(a, b), max(a, b))

    def __float__(self):
        return float(self.p) + float(self.q) * sqrt(5)


S5 = Q5(0, 1)
PREC = 10 ** 30
LO = Fr(isqrt(5 * PREC * PREC), PREC)
HI = LO + Fr(1, PREC)
assert LO * LO < 5 < HI * HI


def part1():
    z = (S5 - 1) / 8
    assert z + 4 * z * z == Fr(1, 4)
    assert 1 + 8 * z == S5
    r = z * z / (1 + 2 * z * z)
    assert r == (13 - 4 * S5) / 178
    assert (1 - r) / 2 == (165 + 4 * S5) / 356
    assert 1 - (1 + r) / 3 == (343 + 4 * S5) / 534
    assert 1 - (1 + r) / 4 == (521 + 4 * S5) / 712
    a = 2 * z / ((1 + 8 * z) * (1 + 2 * z * z) * (1 + 2 * z * z))
    assert a == 64 * (S5 - 1) / (S5 * (19 - S5) * (19 - S5))
    print("Part 1  exact identities in Q(sqrt5): OK")
    print(f"        r   = (13-4 sqrt5)/178  = {float(r):.12f}")
    print(f"        a   = 1/f'(r)           = {float(a):.12f}")
    return z, r, a


def part2(r):
    lo, hi = ((1 - r) / 2).bracket(LO, HI)
    assert Fr(488607, 10 ** 6) < lo and hi < Fr(488608, 10 ** 6)
    lo3, hi3 = (1 - (1 + r) / 3).bracket(LO, HI)
    assert hi3 < Fr(659072, 10 ** 6)
    lo4, hi4 = (1 - (1 + r) / 4).bracket(LO, HI)
    assert hi4 < Fr(744304, 10 ** 6)
    glo, ghi = (r / 2).bracket(LO, HI)
    assert glo > Fr(1139, 10 ** 5) and ghi < Fr(1140, 10 ** 5)  # gap r/2 in (0.01139, 0.01140)
    assert glo / Fr(133, 100000) > Fr(856, 100)                  # > 8.56 x previous gap 0.00133
    rlo, rhi = r.bracket(LO, HI)
    assert Fr(2278, 10 ** 5) < rlo and rhi < Fr(2279, 10 ** 5)
    print("Part 2  outward rounding: OK")
    print(f"        delta*(2)  <= (165+4 sqrt5)/356 = {float(hi):.9f} < 0.488608")
    print(f"        delta*(3)  <= (343+4 sqrt5)/534 = {float(hi3):.9f} < 0.659072")
    print(f"        delta*(4)  <= (521+4 sqrt5)/712 = {float(hi4):.9f} < 0.744304")
    print(f"        gap r/2 = {float(glo):.9f};  ratio to 0.00133 = {float(glo / Fr(133, 100000)):.4f}")


def part3(r, a):
    rlo, rhi = r.bracket(LO, HI)
    alo, ahi = a.bracket(LO, HI)
    D = Fr(1, 4)
    assert Fr(12588, 10 ** 5) < alo and ahi < Fr(12589, 10 ** 5)
    assert rhi / alo < Fr(181, 1000) < D
    ymax = rhi / (1 - ahi)                       # failure range: y < r/(1-a)
    assert ymax < Fr(2607, 10 ** 5)
    zz = Fr(18, 100)
    assert ymax / (1 - 2 * ymax) < zz * zz       # z(y) < 0.18 on [0, ymax]
    assert -1 + 6 * zz ** 2 + 64 * zz ** 3 < 0   # f' decreasing in z on (0, 0.18]
    assert (1 - D) ** 2 > ymax                   # v = 0 branch
    assert Fr(1, 2) - D - ymax / 2 > 0           # k0 well defined
    assert 1 / (1 - 2 * ymax) < Fr(106, 100)     # k0 in [1, 1.06)
    # identities of the closing step (exact, D = 1/4)
    for y in [Fr(1, 10 ** 4), Fr(1, 1000), Fr(13, 1000), Fr(26, 1000)]:
        k0 = D / (Fr(1, 2) - D - y / 2)
        assert k0 == 1 / (1 - 2 * y)
        assert (Fr(1, 2) - D - y / 2) * 4 * y / (1 - 2 * y) == y
    # tangent inequality on a grid (floating point regression; proved by concavity)
    fr, fa = float(r), float(a)
    f = lambda y: sqrt(y / (1 - 2 * y)) + 4 * y / (1 - 2 * y)
    assert abs(f(fr) - 0.25) < 1e-14
    worst = min(0.25 + (y - fr) / fa - f(y)
                for y in (float(ymax) * i / 20000 for i in range(20001)))
    assert worst > -1e-13
    print("Part 3  scalar side conditions: OK")
    print(f"        a in ({float(alo):.7f},{float(ahi):.7f}), r/a < 0.181, y_max < 0.02607,"
          f" min tangent gap = {worst:.2e}")


# ----------------------------------------------------------------- sliding deficits
def F(c, h, g, lo=0, hi=None):
    """F_{c,h}(U) for U = [lo, hi) of the gap array g (exact)."""
    hi = len(g) if hi is None else hi
    tot = Fr(0)
    for x in range(lo, hi - h + 1):
        tot += max(Fr(0), c * h - sum(g[x:x + h]))
    return tot / h


def part4():
    cs = [Fr(1, 2), Fr(1), Fr(3, 2), Fr(2), Fr(5, 2)]
    count = 0
    for L in range(1, 7):
        for g in itertools.product(range(4), repeat=L):
            zU = sum(g)
            for c in cs:
                for h in range(1, L + 3):
                    Fh = F(c, h, g)
                    for w in range(1, h + 1):
                        lhs = abs(Fh - F(c, w, g))
                        rhs = c * (h - w) + Fr(2 * (h - w) * zU, h)
                        assert lhs <= rhs, (g, c, h, w)
                        count += 1
    print(f"Part 4  threshold Lipschitz estimate: OK on {count} cases")


def greedy_unmet(g, p, q, a, levels, tau):
    """Nested greedy token-demand pairing; returns unmet demands per (level, cell)."""
    P = len(g)
    dem = [p] * P
    tok = [q * gi for gi in g]
    out = {}
    for lev in range(levels + 1):
        w = a * 2 ** lev
        # cells [tau + k w, tau + (k+1) w) restricted to [0, P)
        k0 = (0 - tau) // w
        k1 = (P - 1 - tau) // w
        for k in range(k0, k1 + 1):
            cl, ch = tau + k * w, tau + (k + 1) * w
            idx = [i for i in range(max(cl, 0), min(ch, P))]
            # pair greedily by position
            dlist = [i for i in idx for _ in range(dem[i])]
            tlist = [i for i in idx for _ in range(tok[i])]
            m = min(len(dlist), len(tlist))
            for i in dlist[:m]:
                dem[i] -= 1
            for i in tlist[:m]:
                tok[i] -= 1
            out[(lev, k)] = (cl, ch, sum(dem[i] for i in idx))
    return out


def part5():
    rng = random.Random(5)
    count = 0
    for _ in range(300):
        P = 16
        g = [rng.choice([0, 0, 1, 2, 3]) for _ in range(P)]
        p, q = rng.choice([(1, 1), (1, 2), (3, 2), (2, 1), (5, 2)])
        c = Fr(p, q)
        for a in (1, 2, 3):
            levels = 0
            while a * 2 ** (levels + 1) <= P:
                levels += 1
            W = a * 2 ** levels
            for tau in range(W):
                out = greedy_unmet(g, p, q, a, levels, tau)
                for (lev, k), (cl, ch, unmet) in out.items():
                    if cl >= 0 and ch <= P:  # full cells inside [0, P)
                        w = ch - cl
                        assert unmet == max(0, p * w - q * sum(g[cl:ch])), (g, p, q, a, tau, lev)
                        count += 1
        # phase-average identity for one interval U and width w
        U = (rng.randrange(0, 6), rng.randrange(10, 17))
        for w in range(1, 6):
            avg = Fr(0)
            for ph in range(w):
                s = Fr(0)
                x = U[0] + ph
                while x + w <= U[1]:
                    s += max(Fr(0), c * w - sum(g[x:x + w]))
                    x += w
                avg += s
            assert avg / w == F(c, w, g, U[0], U[1])
    print(f"Part 5  threshold token-demand invariance: OK on {count} full cells")


# ----------------------------------------------------------------- two-ended traversal
def is_subseq(s, t):
    it = iter(t)
    return all(ch in it for ch in s)


def block_word(gaps):
    return "".join("1" + "0" * gi for gi in gaps)


def traverse(lead, foll, ulen, marks_cells, skip):
    """One direction. lead/foll are gap lists (already reversed for the right side).
    Returns list of pieces (symbol, count, lead unit range, foll unit range) and
    the number of follower units consumed."""
    pieces = []
    li, fi = 0, skip
    marked = {c[0]: c for c in marks_cells}
    while li < ulen:
        if li in marked:
            _, v = marked[li]
            e = max(0, sum(lead[li:li + v]) - v)
            h = v + e
            zf = sum(foll[fi:fi + h])
            pieces.append(("0", min(h, zf), (li, li + v), (fi, fi + h)))
            li += v
            fi += h
        else:
            pieces.append(("1", 1, (li, li + 1), (fi, fi + 1)))
            li += 1
            fi += 1
    return pieces, fi


def part6():
    rng = random.Random(6)
    tested = 0
    for _ in range(400):
        B = rng.randrange(60, 200)
        g1 = [rng.choice([0, 0, 1, 1, 2, 3, 5]) for _ in range(B)]
        g2 = [rng.choice([0, 1, 1, 2, 4]) for _ in range(B)]
        v = rng.randrange(1, 6)
        u = rng.uniform(0.15, 0.3)
        ulen = int(u * B)
        T = max(1, B // 20)

        def marks(lead):
            cells, ph = [], rng.randrange(v)
            x = ph
            while x + v <= ulen:
                e = max(0, sum(lead[x:x + v]) - v)
                if e > v and rng.random() < 0.7:
                    cells.append((x, v))
                x += v
            return cells

        s1, s2 = rng.randrange(T + 1), rng.randrange(T + 1)
        left, used2 = traverse(g1, g2, ulen, marks(g1), s1)
        g1r, g2r = g1[::-1], g2[::-1]
        right, used1 = traverse(g2r, g1r, ulen, marks(g2r), s2)
        if ulen + used1 > B or ulen + used2 > B:
            continue  # crossing: excluded by the consumption bound in the proof
        # assemble the common subsequence: left pieces, then reversed right pieces
        s = "".join(sym * cnt for sym, cnt, _, _ in left)
        s += "".join(sym * cnt for sym, cnt, _, _ in reversed(right))
        w1, w2 = block_word(g1), block_word(g2)
        assert is_subseq(s, w1) and is_subseq(s, w2)
        # piece placement: contiguous unit ranges, enough symbols, no overlap of the
        # prefix and (reversed) suffix traversals within either word
        for pcs, lw, fw in ((left, g1, g2), (right, g2r, g1r)):
            li = fi = None
            for sym, cnt, lr, fr_ in pcs:
                assert li is None or lr[0] == li
                assert fi is None or fr_[0] == fi
                li, fi = lr[1], fr_[1]
                assert block_word(lw[lr[0]:lr[1]]).count(sym) >= cnt
                assert block_word(fw[fr_[0]:fr_[1]]).count(sym) >= cnt
        lead1_end = left[-1][2][1] if left else 0          # word 1 prefix [0, lead1_end)
        foll1_end = right[-1][3][1] if right else s2        # word 1 reversed suffix length
        lead2_end = right[-1][2][1] if right else 0
        foll2_end = left[-1][3][1] if left else s1
        assert lead1_end + foll1_end <= B and foll2_end + lead2_end <= B
        tested += 1
    # exact expected shortfall over a uniform skip
    for _ in range(300):
        B = rng.randrange(40, 120)
        g = [rng.choice([0, 0, 1, 2, 3]) for _ in range(B)]
        h = rng.randrange(2, 9)
        T = rng.randrange(1, 15)
        c0 = rng.randrange(0, B - T - h)
        exp = Fr(sum(max(0, h - sum(g[c0 + s:c0 + s + h])) for s in range(T + 1)), T + 1)
        assert exp == h * F(Fr(1), h, g, c0, c0 + T + h) / (T + 1)
    print(f"Part 6  two-ended traversal mechanics: OK on {tested} random blocks;"
          f" shortfall identity exact on 300 cases")


def part7():
    best = (0.0, None)
    for i in range(1, 400):
        D = 0.20 + 0.0002 * i
        lo, hi = 0.0, 0.05
        for _ in range(80):
            r = (lo + hi) / 2
            den = 0.5 - D - r / 2
            ok = den > 0 and D - sqrt(D / den * r) >= r / den
            lo, hi = (r, hi) if ok else (lo, r)
        if lo > best[0]:
            best = (lo, D)
    print(f"Part 7  (informational) design-point optimum over D: r ~ {best[0]:.6f} at D ~ {best[1]:.4f}"
          f"  (D = 1/4 gives {float((13 - 4 * 5 ** 0.5) / 178):.6f})")


if __name__ == "__main__":
    z, r, a = part1()
    part2(r)
    part3(r, a)
    part4()
    part5()
    part6()
    part7()
    print("All checks passed.")
