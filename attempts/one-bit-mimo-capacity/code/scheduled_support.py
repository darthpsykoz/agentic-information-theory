"""Sharp input sizes for two sign outputs. Python 3.9+, no third-party packages."""
from fractions import Fraction
from functools import lru_cache
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O")

S = 10**55


class I:
    """Inclusive endpoints in integer units of 1/S."""
    __slots__ = ("l", "h")

    def __init__(self, l, h):
        assert type(l) is int and type(h) is int and l <= h
        self.l, self.h = l, h

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, y):
        y = num(y)
        return I(self.l+y.l, self.h+y.h)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-num(y))

    def __rsub__(self, y):
        return num(y) + (-self)

    def __mul__(self, y):
        if type(y) is int:
            return I(self.l*y, self.h*y) if y >= 0 else -self*(-y)
        z = (self.l*y.l, self.l*y.h, self.h*y.l, self.h*y.h)
        return I(min(z)//S, -(-max(z)//S))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = num(y)
        if y.h < 0:
            return (-self)/(-y)
        assert y.l > 0
        return self * I(S*S//y.h, -(-S*S//y.l))

    def __rtruediv__(self, y):
        return num(y)/self

    def hull(self, y):
        return I(min(self.l, y.l), max(self.h, y.h))

    def mid(self):
        t = (self.l+self.h)//2
        return I(t, t)

    def misses_zero(self):
        return self.h < 0 or self.l > 0


def num(x):
    if isinstance(x, I):
        return x
    if type(x) is int:
        return I(x*S, x*S)
    assert isinstance(x, (str, Fraction))
    z = Fraction(x)*S
    return I(z//1, -(-z//1))


def check(x, center, error):
    c, e = num(center), num(error)
    assert (c-e).h < x.l <= x.h < (c+e).l, (x.l, x.h, center, error)


def atan_inv(n):
    total = sum(Fraction((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(48))
    return num(total).hull(num(total+Fraction(1, 97*n**97)))


pi = 16*atan_inv(5)-4*atan_inv(239)
g = 2/pi
C = I(isqrt(g.l*S), isqrt(g.h*S)+1)  # sqrt(2/pi)


def reduced_log(t):
    # t/S in [1,2], so 2 atanh(z), 0 <= z <= 1/3.
    assert S <= t <= 2*S
    lo, hi = (t-S)*S//(t+S), -(-(t-S)*S//(t+S))
    a, b = lo, hi
    low = high = 0
    for k in range(1, 122, 2):
        low += a//k
        high -= -b//k
        a, b = a*lo*lo//(S*S), -(-b*hi*hi//(S*S))
    # Twice the tail <= 3/3^123 < 1/S.
    assert 3*S < 3**123
    return I(2*low, 2*high+1)


L = reduced_log(2*S)


def log_unit(t):
    assert 0 < t <= 2*S
    k = 0
    while t < S:
        t *= 2
        k += 1
    return reduced_log(t)-k*L


@lru_cache(maxsize=65536)
def point(t):
    """At t/S return sign bias, its derivative, atanh(bias), and entropy deficit."""
    if t < 0:
        m, e, j, f = point(-t)
        return -m, e, -j, f
    assert t <= 8*S
    # exp(-t^2/2) and its integral divided by t. Alternating tails
    # after degree 199 in t^2/2, bounded by the first omitted term.
    low = high = S
    el = eh = ml = mh = 0
    for k in range(200):
        el += low
        eh += high
        ml += low//(2*k+1)
        mh -= -high//(2*k+1)
        den = 2*S*S*(k+1)
        low, high = -high*t*t//den, -(low*t*t//den)
    assert 0 <= low <= high
    m = C*I(t, t)*I(ml, mh+high)
    e = C*I(el, eh+high)
    lp = I(log_unit(S+m.l).l, log_unit(S+m.h).h)
    lm = I(log_unit(S-m.h).l, log_unit(S-m.l).h)
    j = (lp-lm)/2
    return m, e, j, (lp+lm)/2+m*j


def scalar(t):
    left, right = point(t.l), point(t.h)
    m, e, j, f = [x.hull(y) for x, y in zip(left, right)]
    if not t.misses_zero():
        e, f = e.hull(C), f.hull(num(0))
    return m, e, j, f


def exp_positive(t):
    assert 0 <= t.l <= t.h <= 3*S
    term = num(1)
    total = term
    for k in range(1, 81):
        term = term*t/k
        total += term
    return total + I(0, term.h)  # subsequent ratio <= 3/81


def evaluate(a, d, x, y, b, lam):
    v = a*x+d*y
    m, e, j, f = scalar(x)
    n, h, k, g = scalar(v)
    u1, v1 = e*(j-b*n), h*(k-b*m)
    uu = e*e/(1-m*m)-x*u1
    vv = h*h/(1-n*n)-v*v1
    uv = -b*e*h
    H = (uu+2*a*uv+a*a*vv-2*lam, d*(uv+a*vv), d*d*vv-2*lam)
    grad = (u1+a*v1-2*lam*x, d*v1-2*lam*y)
    p, q = x*x+y*y, m*n
    return (f+g-b*q-lam*p, grad, H, (m, n), p, q, (e*n+a*m*h, d*m*h))


def solve(matrix, rhs):
    """Enclose all solutions by interval Gaussian elimination with pivoting."""
    rows = [line+[r] for line, r in zip(matrix, rhs)]
    for i in range(len(rows)):
        p = max(range(i, len(rows)), key=lambda k: abs(rows[k][i].l+rows[k][i].h))
        rows[i], rows[p] = rows[p], rows[i]
        assert rows[i][i].misses_zero()
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for k, row in enumerate(rows):
            if k != i:
                rows[k] = [v-row[i]*u for u, v in zip(rows[i], row)]
    return [row[-1] for row in rows]


def equations(a, d, z):
    # Unknowns: three points (including the origin if applicable), b, lambda.
    b, lam = z[-2:]
    vals, jac, heights, slopes = [], [], [], []
    for i in range(0, 6, 2):
        x, y = z[i:i+2]
        value, grad, (xx, xy, yy), _, p, q, (qx, qy) = evaluate(a, d, x, y, b, lam)
        vals.extend(grad)
        for row in ([xx, xy, -qx, -2*x], [xy, yy, -qy, -2*y], [*grad, -q, -p]):
            full = [num(0)]*i+row[:2]+[num(0)]*(4-i)+row[2:]
            jac.append(full)
        slopes.append(jac.pop())
        heights.append(value)
    for i in (0, 1):
        vals.append(heights[i]-heights[2])
        jac.append([x-y for x, y in zip(slopes[i], slopes[2])])
    return vals, jac


def certify_root(a, d, trial):
    z = list(map(num, trial.split()))
    assert len(z) == 8 and all(t.l == t.h for t in z)
    rad = S//10**10
    box = [t+I(-rad, rad) for t in z]
    residual = equations(a, d, z)[0]
    jac = equations(a, d, box)[1]
    delta = solve(jac, [-r for r in residual])
    assert all(-rad < t.l <= t.h < rad for t in delta)
    return [t+r for t, r in zip(z, delta)]


CASES = [
    ("2", "0", """
    1.1163707690676989 0 1.9015987548502944 0
    0 0 1.2617996301401675 0.0183162717916055"""),
    ("2", ".05", """
    1.0712378128780111 0.1268760452212609 1.9173399626196734 0.0025671537311929
    0 0 1.2624580920084052 0.0181458997584707"""),
    ("1.975", ".113", """
    0.8609652164728707 0.4234508478916793 1.8686337502488992 0.0088422850115273
    0.2943068622497917 0.4313919295116643 1.2595080072832969 0.0188692176929528"""),
]


def negative(H):
    xx, xy, yy = H
    return xx.h < 0 and (xx*yy-xy*xy).l > 0


def cover(a, d, z, height):
    b, lam = z[-2:]
    assert a.l > 0 and d.l >= 0
    assert 2*L.h+b.h < 13**2*lam.l
    assert 3*a.l-13*d.h >= 3*S
    assert (2*L-b*point(3*S)[0]*point(3*S)[0]-9*lam).h < 0
    contacts = list(zip(z[:6:2], z[1:6:2]))
    for u, v in contacts:
        assert negative(evaluate(a, d, u, v, b, lam)[2])

    def discard(x, y):
        f, grad, H, *_ = evaluate(a, d, x, y, b, lam)
        if f.h < height.l or any(t.misses_zero() for t in grad):
            return True
        xx, xy, yy = H
        det = xx*yy-xy*xy
        if xx.l > 0 or yy.l > 0 or det.h < 0:
            return True
        u, v = x.mid(), y.mid()
        dx, dy = x-u, y-v
        f0, (gx, gy), *_ = evaluate(a, d, u, v, b, lam)
        hx, hy = xx*dx+xy*dy, xy*dx+yy*dy
        if (gx+hx).misses_zero() or (gy+hy).misses_zero():
            return True
        if (f0+(gx+hx/2)*dx+(gy+hy/2)*dy).h < height.l:
            return True
        if det.l > 0:
            # A stationary displacement must solve H_avg * displacement = -grad.
            if (det*dx+yy*gx-xy*gy).misses_zero() or (det*dy+xx*gy-xy*gx).misses_zero():
                return True
            for cx, cy in contacts:
                if negative(evaluate(a, d, x.hull(cx), y.hull(cy), b, lam)[2]):
                    return True
        return False

    todo = [(I(0, 3*S), I(-13*S, 13*S))]
    leaves = 0
    while todo:
        x, y = todo.pop()
        if discard(x, y):
            leaves += 1
            continue
        assert x.h-x.l > S//10**14 and y.h-y.l > S//10**14
        if 8*(x.h-x.l) >= y.h-y.l:
            todo.extend([(I(x.l, x.mid().l), y), (I(x.mid().l, x.h), y)])
        else:
            todo.extend([(x, I(y.l, y.mid().l)), (x, I(y.mid().l, y.h))])
    return leaves


# Intercept, C(3) in bits, left and right endpoints, and orbit weights at 3.
TARGETS = [
    (".645771378457", "1.010925548692", "2.659800689", "3.266676384",
     (".177320099", ".768514669", ".054165232")),
    (".646332157471", "1.010997197132", "2.747301095", "3.314503937",
     (".204993844", ".751172403", ".043833754")),
    (".643895010842", "1.010611719368", "2.896401454", "3.153309530",
     (".138196779", ".819392989", ".042410233")),
]


def verify(i):
    a, d, trial = CASES[i]
    a, d = num(a), num(d)
    z = certify_root(a, d, trial)
    for value, center in zip(z, trial.split()):
        check(value, center, "1e-12")
    b, lam = z[-2:]
    assert b.l > 0 and lam.l > 0
    values = [evaluate(a, d, z[k], z[k+1], b, lam) for k in (0, 2, 4)]
    height = values[2][0]
    if i < 2:
        # Flipping just the third point preserves the root box, hence it is zero.
        assert trial.split()[4:6] == ["0", "0"]
        height = num(0)
    else:
        assert height.l > 0
    leaves = cover(a, d, z, height)

    m, p, q = zip(*(v[3:6] for v in values))
    assert q[2].h < q[0].l and q[0].h < q[1].l
    assert p[2].h < p[0].l and p[0].h < p[1].l
    E = exp_positive(2*b)
    r = (E-1)/(E+1)
    assert q[0].h < r.l <= r.h < q[1].l
    A = b-I(log_unit(S+r.l).l, log_unit(S+r.h).h)+height
    intercept, bits, left, right, weights = TARGETS[i]
    check(A, intercept, "1e-12")
    check((A+3*lam)/L, bits, "1e-12")

    T = [[num(1)]*3, list(p), list(q)]
    w = solve(T, [num(1), num(0), r])
    v = solve(T, [num(0), num(1), num(0)])
    for u, slope, target in zip(w, v, weights):
        check(u+3*slope, target, "1e-9")
    assert v[0].h < 0 and v[1].l > 0 and v[2].l > 0
    lo, hi = -w[2]/v[2], -w[0]/v[0]
    check(lo, left, "1e-9")
    check(hi, right, "1e-9")
    assert (w[1]+lo*v[1]).l > 0

    def minor(j, k):
        return m[j][0]*m[k][1]-m[k][0]*m[j][1]

    assert minor(0, 1).misses_zero()
    if i == 2:
        cofactor = [minor(1, 2), minor(2, 0), minor(0, 1)]
        assert all(x.misses_zero() for x in cofactor)
        n = [x if x.l > 0 else -x for x in cofactor]
        for P in (lo, hi):
            ratios = [(u+P*s)/c for u, s, c in zip(w, v, n)]
            assert ratios[1].l > max(ratios[0].h, ratios[2].h)
        switch = (w[2]*n[0]-w[0]*n[2])/(v[0]*n[2]-v[2]*n[0])
        check(switch, "3.082630573", "1e-9")
    print(f"Case {i+1}: root, {leaves} terminal rectangles, rates and weights passed")


if __name__ == "__main__":
    for case in range(3):
        verify(case)
