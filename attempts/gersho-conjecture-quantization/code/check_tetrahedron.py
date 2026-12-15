"""Rational certificate for 2026-12-15-codex-scheduled.md. Plain Python 3."""
from fractions import Fraction as Q
from math import isqrt

U, W, R = Q(48, 43), Q(54, 43), Q(7, 6)
V = R*R
N = 64
SCALE = 10**24


class Box:
    """Closed interval with exact rational endpoints."""
    def __init__(self, lo, hi=None):
        self.lo, self.hi = Q(lo), Q(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        t = box(other)
        return Box(self.lo + t.lo, self.hi + t.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        t = box(other)
        vals = [a*b for a in (self.lo, self.hi) for b in (t.lo, t.hi)]
        return Box(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, other):
        t = box(other)
        assert t.lo > 0
        return self * Box(1/t.hi, 1/t.lo)

    def __rtruediv__(self, other):
        return box(other) / self


def box(x):
    return x if isinstance(x, Box) else Box(x)


def root(q):
    a = isqrt(q.numerator*SCALE**2 // q.denominator)
    return Box(Q(a, SCALE), Q(a+1, SCALE))


def integral(w, a, b, m):
    """Integral x^a (1-x)^b / ((1-x/4)(1-p*x)^(m/2)), b=0 or 1."""
    p = 1-3*U/(4*w)
    assert 0 < p < Q(2, 5) and b in (0, 1) and m in (1, 3, 5)
    term, coeff, total = Q(1), Q(0), Q(0)
    for n in range(N):
        coeff = coeff/4 + term
        total += coeff/(n+a+1) / (n+a+2 if b else 1)
        term *= p * Q(2*n+m, 2*n+2)
    # Coefficient <= (n+1)^3 (2/5)^n. Ratio of majorants < 1/2.
    assert Q(2, 5)*Q(N+2, N+1)**3 < Q(1, 2)
    return Box(total, total + 2*(N+1)**3*Q(2, 5)**N)


def J(w):
    return integral(w, 0, 0, 1)/(U*root(w))


def check_scalars(tau):
    c = root(3*U/4)
    r = root(U)
    b = root(Q(3, 4))
    j0 = 2/(r*c*(r+c))
    lower = tau*j0/(2*U)*(1+c/(r+c)-(1+b/2)/(1+b))-Q(5, 16)
    assert lower.lo > Q(8, 1000)

    # Derivatives of j = 2/(r*c*(r+c)) with r=sqrt(w), c=sqrt(3U/4).
    a0 = (1/r+1/(r+c))/(2*r)
    jww = j0*(a0*a0+a0/(2*U)+(1/U+1/((r+c)*(r+c)))/(4*U))
    j = 2/(R*c*(R+c))
    a = (1/R+1/(R+c))/(2*R)
    d = Q(3, 8)*(1/c+1/(R+c))/c
    jwu = j*(a*d+Q(3, 16)/(R*c*(R+c)*(R+c)))
    assert (jww/5).hi < Q(22, 100) and jwu.lo > Q(36, 100)

    val = J(V)
    jw = -integral(V, 0, 1, 3)/(2*U*V*R)
    ju = -val/U-3*integral(V, 1, 0, 3)/(8*U*V*R)
    mix = -jw/U+9*integral(V, 1, 1, 5)/(16*U*V*V*R)
    h = V/4+17*U/16-Q(5, 2)+tau*val
    hw = Q(1, 4)+tau*jw
    hu = Q(17, 16)+tau*ju
    fu = Q(9, 16)-tau*j*d
    assert hu.hi < -Q(17, 1000)
    assert (h+(V-U)*hu).lo > Q(8, 10000)
    assert (hw-fu-(V-U)*tau*mix).lo > Q(2, 1000)


def check_tangents():
    # Tangent in a at .79, at the outer circle.
    a = Q(79, 100)
    m = 2*Q(9825, 10000)/R**3
    p = 3*V*(1+a*a)/4-Q(5, 2)+m/(a+a*a)
    slope = 3*V*a/2-m*(1+2*a)/(a+a*a)**2
    assert slope > 0 and p-a*slope > Q(1, 100)

    # Tangent to the remainder for the obtuse case.
    x, t = Q(78, 100), Q(67, 100)
    assert 3*U/4 > V*x*x
    l = (1+2*x)/(2*x*(x+x*x)**2)
    k = 1/(x+x*x)+l*x*x
    g1 = Q(1, 2)-k+l
    gt = 1/(1+t)-k*t+l*t**3
    slope = -1/(1+t)**2-k+3*l*t*t
    z = Q(7, 10)
    assert g1 > 0 and z*(gt-t*slope)-g1-(z*slope)**2/(8*g1) > Q(5, 1000)


def atan(x):
    low = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(16))
    return Box(low, low+x**33/33)


def check_value(tau):
    pi = 16*atan(Q(1, 5))-4*atan(Q(1, 239))
    v = 4*pi*tau/3
    cube = 1/(125*v*v)
    g = Q(778749847024, 10**13)
    assert g**3 < cube.lo <= cube.hi < (g+Q(1, 10**13))**3
    sphere, bcc = Q(76966947, 10**9), Q(78543282, 10**9)
    assert (Q(9, 2000)/(pi*pi)).hi < sphere**3
    assert Q(19, 192)**3/2 < bcc**3
    assert g > sphere + Q(576, 1000)*(bcc-sphere)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    tau = 1/J(W)
    assert Q(982560775157, 10**12) < tau.lo <= tau.hi < Q(982560775158, 10**12)
    check_tangents()
    check_scalars(tau)
    check_value(tau)
    print("Cutoff, obtuse triangle and derivative tests passed.")
    print("0.0778749847024 < G_CS(3) < 0.0778749847025. Gap closed > 57.6%.")
