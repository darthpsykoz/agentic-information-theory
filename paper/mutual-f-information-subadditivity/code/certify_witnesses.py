"""Certified finite computations for the note
"Subadditivity of Mutual f-Information: An Exact Four-Atom Criterion".

Run:  python3 certify_witnesses.py        (Python 3 standard library only)

Everything is exact rational arithmetic (fractions.Fraction) or rigorous
interval arithmetic with rational endpoints.  Square roots, rational powers
x**(p/q) and natural logarithms of rational numbers are enclosed by
  * integer q-th roots of exactly scaled integers (x**(p/q)), and
  * the series ln y = 2 atanh((y-1)/(y+1)) with an explicit geometric tail
    bound, after exact range reduction by powers of two (ln x),
so every enclosure is a guaranteed bracket [lo, hi] of the true real value.
No floating-point number enters any certified inequality.

Part 1. Theorem 2 arithmetic (four-state witness for a corner at 1):
        q = (1/4, 3/4), m = (1/20, -1/60), L = 17/400, E|v| = 16/400, and,
        for f(x) = |x-1|, the exact gap  I(X;YZ_t) - I(X;Y) - I(X;Z_t) = t/400
        at several rational t.
Part 2. Table I: for each generator f and each two-state witness
        P(X=1) = eps, P(Y=1|X=0) = a, P(Y=1|X=1) = b, Z an independent copy
        of Y given X, a certified enclosure of
            gap = I_f(X;YZ) - I_f(X;Y) - I_f(X;Z),
        an assertion that its lower endpoint is > 0, and the printed lower
        bound (3 significant digits, rounded DOWN).
"""
from fractions import Fraction as Fr
import math

PREC_BITS = 240          # dyadic precision of every enclosure endpoint
SCALE = 1 << PREC_BITS


# ---------------------------------------------------------------- intervals
def down(x):
    """Largest dyadic k/2^PREC_BITS <= x."""
    return Fr(math.floor(x * SCALE), SCALE)


def up(x):
    return Fr(math.ceil(x * SCALE), SCALE)


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        hi = lo if hi is None else hi
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def _c(o):
        return o if isinstance(o, Iv) else Iv(Fr(o))

    def __add__(s, o):
        o = Iv._c(o)
        return Iv(s.lo + o.lo, s.hi + o.hi)

    __radd__ = __add__

    def __neg__(s):
        return Iv(-s.hi, -s.lo)

    def __sub__(s, o):
        return s + (-Iv._c(o))

    def __rsub__(s, o):
        return Iv._c(o) - s

    def __mul__(s, o):
        o = Iv._c(o)
        if s.lo == s.hi and o.lo == o.hi:      # exact rational product
            return Iv(s.lo * o.lo)
        c = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]
        return Iv(down(min(c)), up(max(c)))

    __rmul__ = __mul__

    def __truediv__(s, o):
        o = Iv._c(o)
        assert o.lo > 0 or o.hi < 0
        if s.lo == s.hi and o.lo == o.hi:      # exact rational quotient
            return Iv(s.lo / o.lo)
        return s * Iv(down(1 / o.hi), up(1 / o.lo)) if o.lo > 0 else -(s / (-o))

    def __repr__(s):
        return f"[{float(s.lo):.12e}, {float(s.hi):.12e}]"


# ------------------------------------------------- rigorous elementary maps
def iroot(n, q):
    """floor(n ** (1/q)) for integers n >= 0, q >= 1."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + q - 1) // q)
    while True:
        y = ((q - 1) * x + n // x ** (q - 1)) // q
        if y >= x:
            break
        x = y
    while x ** q > n:
        x -= 1
    while (x + 1) ** q <= n:
        x += 1
    return x


def rpow(x, alpha):
    """Enclosure of x**alpha for rational x > 0 and rational alpha."""
    x, alpha = Fr(x), Fr(alpha)
    assert x > 0
    p, q = alpha.numerator, alpha.denominator
    r = x ** p                                   # exact rational
    K = PREC_BITS
    n_lo = math.floor(r * (1 << (q * K)))
    n_hi = math.ceil(r * (1 << (q * K)))
    lo = Fr(iroot(n_lo, q), 1 << K)
    hi = Fr(iroot(n_hi, q) + 1, 1 << K)
    assert lo ** q <= r <= hi ** q
    return Iv(lo, hi)


def _atanh2(z, terms=90):
    """Enclosure of 2*atanh(z) for rational |z| <= 1/3."""
    assert abs(z) <= Fr(1, 3)
    s, zp, z2 = Fr(0), z, z * z
    for j in range(terms):
        s += zp / (2 * j + 1)
        zp *= z2
    # tail: |sum_{j>=terms} z^(2j+1)/(2j+1)| <= |z|^(2T+1) / ((2T+1)(1-z^2))
    tail = abs(zp) / ((2 * terms + 1) * (1 - z2))
    return Iv(down(2 * (s - tail)), up(2 * (s + tail)))


LN2 = _atanh2(Fr(1, 3))


def rlog(x):
    """Enclosure of ln x for rational x > 0."""
    x = Fr(x)
    assert x > 0
    m = 0
    while x > Fr(3, 2):
        x /= 2
        m += 1
    while x < Fr(3, 4):
        x *= 2
        m -= 1
    return _atanh2((x - 1) / (x + 1)) + m * LN2


# ------------------------------------------------------------- generators
def f_hellinger(x):            # squared Hellinger: (sqrt x - 1)^2
    r = rpow(x, Fr(1, 2))
    return Fr(x) + 1 - 2 * r


def f_js(x):                   # Jensen-Shannon: (1/2)[x ln x - (1+x) ln((1+x)/2)]
    x = Fr(x)
    return Fr(1, 2) * (x * rlog(x) - (1 + x) * rlog((1 + x) / 2))


def f_lecam(x):                # triangular discrimination (x-1)^2/(x+1), exact
    x = Fr(x)
    return Iv((x - 1) ** 2 / (x + 1))


def f_power(alpha):            # (x^alpha - 1)/(alpha(alpha-1))
    alpha = Fr(alpha)

    def f(x):
        x = Fr(x)
        if alpha.denominator == 1:
            return Iv((x ** alpha.numerator - 1) / (alpha * (alpha - 1)))
        return (rpow(x, alpha) - 1) * (1 / (alpha * (alpha - 1)))
    return f


# ------------------------------------------------ mutual f-information gap
def info(f, prior, chan):
    """I_f(X;Y) = sum_{x,y} P(x) P(y) f(P(y|x)/P(y)) over P(y) > 0."""
    ny = len(chan[0])
    py = [sum(p * row[y] for p, row in zip(prior, chan)) for y in range(ny)]
    tot = Iv(Fr(0))
    for p, row in zip(prior, chan):
        for y in range(ny):
            if py[y] > 0:
                tot = tot + (p * py[y]) * f(row[y] / py[y])
    return tot


def gap(f, prior, chY, chZ):
    joint = [[a * b for a in ry for b in rz] for ry, rz in zip(chY, chZ)]
    return info(f, prior, joint) - info(f, prior, chY) - info(f, prior, chZ)


def round_down_3sig(x):
    x = Fr(x)
    assert x > 0
    e = math.floor(math.log10(float(x))) - 2
    k = math.floor(x / Fr(10) ** e)
    while k * Fr(10) ** e > x:  # guard against float log10 error
        k -= 1
    return f"{k / 100:.2f}e{e + 2:+d}"


# ------------------------------------------------------------------ Part 1
def part1():
    prior = [Fr(1, 50), Fr(1, 50), Fr(3, 50), Fr(45, 50)]
    p0 = [Fr(7, 8), Fr(1, 4), Fr(1, 24), Fr(1, 4)]
    v = [1, -1, 0, 0]
    chY = [[p, 1 - p] for p in p0]
    E = lambda vals: sum(p * x for p, x in zip(prior, vals))
    q = [E([r[y] for r in chY]) for y in range(2)]
    A = [[r[y] / q[y] for r in chY] for y in range(2)]
    m = [E([a * x for a, x in zip(col, v)]) for col in A]
    L = sum(qy * E([abs(x - my) if a == 1 else 0 for a, x in zip(col, v)])
            for qy, col, my in zip(q, A, m))
    assert q == [Fr(1, 4), Fr(3, 4)]
    assert A == [[Fr(7, 2), 1, Fr(1, 6), 1], [Fr(1, 6), 1, Fr(23, 18), 1]]
    assert m == [Fr(1, 20), Fr(-1, 60)]
    assert L == Fr(17, 400) and E([abs(x) for x in v]) == Fr(16, 400)
    absf = lambda x: Iv(abs(Fr(x) - 1))
    for t in [Fr(1, 3), Fr(1, 4), Fr(1, 7), Fr(1, 100), Fr(1, 10 ** 6)]:
        chZ = [[(1 + t * x) / 2, (1 - t * x) / 2] for x in v]
        g = gap(absf, prior, chY, chZ)
        assert g.lo == g.hi == t / 400, (t, g)
    print("Part 1: q=(1/4,3/4), A_0=(7/2,1,1/6,1), A_1=(1/6,1,23/18,1), "
          "m=(1/20,-1/60), L=17/400, E|v|=16/400 (exact).")
    print("        f=|x-1|: gap = t/400 exactly for t in {1/3,1/4,1/7,1/100,1e-6}.")


# ------------------------------------------------------------------ Part 2
TABLE = [
    # (label, generator, eps, a, b)
    ("squared Hellinger (sqrt x-1)^2", f_hellinger, Fr(1, 100), Fr(7, 2970), Fr(1, 10)),
    ("Jensen-Shannon", f_js, Fr(1, 100), Fr(1, 330), Fr(1, 10)),
    ("triangular discrimination (x-1)^2/(x+1)", f_lecam, Fr(1, 100), Fr(2, 495), Fr(1, 10)),
    ("power alpha=1/4", f_power(Fr(1, 4)), Fr(1, 100), Fr(7, 2970), Fr(1, 10)),
    ("power alpha=3/5", f_power(Fr(3, 5)), Fr(1, 10 ** 6), Fr(3, 10 ** 6), Fr(3, 100)),
    ("power alpha=51/50", f_power(Fr(51, 50)), Fr(1, 1000), Fr(11, 222), Fr(1, 2)),
    ("power alpha=11/10", f_power(Fr(11, 10)), Fr(1, 1000), Fr(11, 222), Fr(1, 2)),
    ("power alpha=3/2", f_power(Fr(3, 2)), Fr(1, 1000), Fr(11, 222), Fr(1, 2)),
    ("power alpha=2 (chi^2/2)", f_power(Fr(2)), Fr(1, 1000), Fr(11, 222), Fr(1, 2)),
]


def part2():
    print("Part 2: two-state witnesses, P(X=1)=eps, P(Y=1|X=0)=a, "
          "P(Y=1|X=1)=b, Z i.i.d. copy of Y given X.")
    for label, f, eps, a, b in TABLE:
        prior = [1 - eps, eps]
        ch = [[a, 1 - a], [b, 1 - b]]
        g = gap(f, prior, ch, ch)
        assert g.lo > 0, (label, g)
        assert g.hi - g.lo < Fr(1, 10 ** 60), (label, 'enclosure too wide')
        exact = " (exact rational)" if g.lo == g.hi else ""
        print(f"  {label:42s} eps={str(eps):>9s} a={str(a):>9s} b={str(b):>5s}  "
              f"gap in {g}  => gap >= {round_down_3sig(g.lo)}{exact}")
        if g.lo == g.hi:
            print(f"      exact gap = {g.lo}")


if __name__ == "__main__":
    # sanity checks of the elementary enclosures
    assert rlog(Fr(1)).lo <= 0 <= rlog(Fr(1)).hi
    l2 = LN2
    assert Fr(693147180559945309, 10 ** 18) < l2.lo and l2.hi < Fr(693147180559945310, 10 ** 18)
    assert l2.hi - l2.lo < Fr(1, 10 ** 60)
    s2 = rpow(Fr(2), Fr(1, 2))
    assert s2.lo ** 2 <= 2 <= s2.hi ** 2 and s2.hi - s2.lo < Fr(1, 10 ** 60)
    part1()
    part2()
    print("All certified inequalities hold.")
