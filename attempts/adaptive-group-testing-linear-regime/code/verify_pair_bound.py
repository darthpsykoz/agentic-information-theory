"""Outward integer intervals for the adaptive testing converse. Python 3.9+."""
from functools import lru_cache

S = 10**14


class I:
    """Closed interval [lo/S, hi/S]. All arithmetic uses integer endpoints."""

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        other = interval(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = interval(other)
        products = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return I(min(products)//S, -(-max(products)//S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        assert other.lo > 0
        return self * I(S*S//other.hi, -(-S*S//other.lo))

    def __pow__(self, k):
        assert k >= 1 and self.lo >= 0
        d = S**(k-1)
        return I(self.lo**k//d, -(-self.hi**k//d))


def interval(x):
    if isinstance(x, I):
        return x
    assert isinstance(x, int)
    return I(x*S, x*S)


def rat(a, b=1000):
    return I(a*S//b, -(-a*S//b))


def ln_unit(a, b):
    # 1 <= a/b <= 2. With z=(a-b)/(a+b), terms beyond degree 29
    # are bounded above by 2/(31 * 3^31 * (1-1/9)) < 1/S.
    assert b <= a <= 2*b
    z = rat(a-b, a+b)
    z2 = z*z
    term = z
    total = interval(0)
    for k in range(1, 30, 2):
        total += term / k
        term *= z2
    return 2*total + I(0, 1)


LN2 = ln_unit(2, 1)


@lru_cache(maxsize=32768)
def logpoint(a):
    b, e = S, 0
    assert a > 0
    while a < b:
        a *= 2
        e -= 1
    while a > 2*b:
        b *= 2
        e += 1
    return e + ln_unit(a, b) / LN2


def log(x):
    return I(logpoint(x.lo).lo, logpoint(x.hi).hi)


def g(x):
    return 1 + x*log(x) + (1-x)*log(1-x)


def slope(x):
    return log(x) - log(1-x)


def checks(p, t, upper):
    q = 1-p
    u = q/(1+q)
    M, N = rat(460), rat(350)
    c = (2-q*q)/(1+q)
    B = c - 1 + g(q) + t*q
    D = g(u) + t*u + (1-u)*B
    yield "strict entropy gap", B-t*q
    yield "bonus order", D-B
    yield "bonus ceiling", rat(70)-D

    # One marked singleton. On the upper interval c <= 1 is analytic.
    r = q if upper else rat(600)
    yield "single slope", M-q*(slope(r)+t)
    if not upper:
        yield "single tangent", g(r)+slope(r)*(q-r)+t*q-B

    # Test one endpoint of a marked pair.
    L = B-t-slope(u)
    yield "L", L
    yield "partner forced", N-(q-u)*L-p*M
    yield "both forced", N+u*L-M

    # Two marked singletons.
    A = q*q*(D-2*t-slope(q*q))
    yield "existing OR", A+2*u*M
    yield "forced", A+M-N

    # One marked singleton and one unmarked item. Tangent at the
    # intersection of the two affine branches, or at 0.38.
    x = (N-D)/(N-D*q*q)*q*q
    r = rat(380) if p.lo >= rat(360).lo else x
    yield "left slope", -slope(r)-2*t
    yield "right slope", slope(r)+2*t+N/(q*q)-D
    yield "intersection", g(r)+slope(r)*(x-r)+2*t*x-B

    # Discard all marks met by a small pool.
    v = u + (q-u)*D/N
    for k, b, w in [(2, 2*D, q*v), (3, 3*D, q*q*v), (3, 3*B, q**3),
                    (4, 4*D, q**4)]:
        yield f"decreasing {k}", -slope(w)-k*t
        yield f"discard {k}", g(w)+k*t*w-b
    for k in range(5, 11):
        yield f"discard {k}", g(q**k)-k*D


def certify(a, b, t, upper=False):
    stack = [(rat(a).lo, rat(b).hi)]
    count = 0
    while stack:
        lo, hi = stack.pop()
        for name, bound in checks(I(lo, hi), rat(t), upper):
            if bound.lo <= 0:
                mid = (lo+hi)//2
                if mid == lo:
                    raise ArithmeticError((name, lo, hi, bound.lo, bound.hi))
                stack.extend([(lo, mid), (mid, hi)])
                break
        else:
            count += 1
    print(f"[{a}/1000, {b}/1000] t={t}/1000: {count} boxes")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    certify(280, 330, 24)
    certify(330, 360, 0)
    certify(360, 376, 0)
    certify(376, 382, 0, upper=True)
    q = rat(720)
    assert (g(q**11)-11*(rat(70)*q**11 + rat(460)*q**10)).lo > 0
    q = rat(750)
    t, B = rat(102, 10000), rat(1015, 100000)
    assert (B-t*q-rat(25, 10000)).lo == 0
    assert (LN2*14-10).hi < 0
    assert (t-5*t*t/14-B).lo > 0
    M = rat(300)
    r = rat(550)
    assert (M-q*(slope(r)+t)).lo > 0
    assert (g(r)+slope(r)*(q-r)+t*q-B).lo > 0
    assert (g(q*q)+2*t*q*q-2*B).lo > 0
    assert (2*q*M/(1+q)-q*q*(slope(q*q)+2*t)).lo > 0
    assert (g(q**3)+3*t*q**3-3*B).lo > 0
    assert (-slope(q**3)-3*t).lo > 0
    assert (g(q**4)-4*B).lo > 0
    assert (g(q**5)-10*B).lo > 0
    q = rat(800)
    assert (g(q**11)-11*(rat(20)*q**11+M*q**10)).lo > 0
    print("Large pools and p=1/4 passed.")


if __name__ == "__main__":
    main()
