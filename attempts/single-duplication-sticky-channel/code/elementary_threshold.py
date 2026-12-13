"""Integer interval certificate for the elementary duplication threshold.

Run with Python 3.10+ (standard library). All endpoints are multiples of 2^-576.
"""
from functools import cache
from math import comb, isqrt

D = 1 << 576
J, S = 200, 64


def up(n, d):
    return -((-n) // d)


class I:
    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert self.lo <= self.hi

    def __add__(self, other):
        return I(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return I(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        if isinstance(other, int):
            x, y = self.lo * other, self.hi * other
            return I(min(x, y), max(x, y))
        vals = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return I(min(vals)//D, up(max(vals), D))

    def inv(self):
        assert self.lo > 0
        return I(D*D//self.hi, up(D*D, self.lo))

    def __pow__(self, n):
        assert n >= 0
        if n == 0:
            return ONE
        half = self ** (n//2)
        sq = half * half
        return sq * self if n % 2 else sq

    def show(self, digits=14):
        k = 10**digits
        return f'[{self.lo*k//D}, {up(self.hi*k,D)}] / {k}'


ONE = I(D)
ZERO = I(0)


def rat(n, d):
    assert d > 0
    return I(n*D//d, up(n*D, d))


def log_unit(n, d):
    # 1 <= n/d <= 2. Atanh series tail <= 3*(1/3)^401 < 1/D.
    assert d <= n <= 2*d
    t = rat(n-d, n+d)
    t2 = t*t
    term = t
    result = ZERO
    for j in range(1, 401, 2):
        result = result + I(2*term.lo//j, up(2*term.hi, j))
        term = term*t2
    return result + I(0, 1)


LOG2 = log_unit(2, 1)


@cache
def log_int(n):
    k = n.bit_length()-1
    return LOG2*k + log_unit(n, 1 << k)


def exp_neg(x):
    # (1-x/m)^m <= exp(-x) <= (1+x/m)^(-m)
    m = 1 << 100
    assert 0 <= x.lo <= x.hi < m*D
    y = x * rat(1, m)
    return I(((ONE-y)**m).lo, ((ONE+y)**m).inv().hi)


@cache
def base(j):
    # Integral u^(j-1) / (-log(1-u)), by Frullani.
    assert j >= 2
    return sum((log_int(i+1) * ((-1)**(i+1)*comb(j-1, i))
                for i in range(1, j)), ZERO)


def lift(n, d):
    p, a = rat(n, d), rat(d-n, d)
    assert 0 < p.lo and p.hi <= D//8
    h = log_int(d) - p*log_int(n) - a*log_int(d-n)
    moments = [ZERO, h] + [(ONE-p**j-a**j)*base(j) for j in range(2, J+1)]
    # v(1-u) = 1 - sum b_j u^j. Recurrence from the square root.
    b = (ONE+p).inv()
    ratio = p*b*b*4
    prev, cur = [ONE]+[ZERO]*J, [ONE, ZERO-b]
    for j in range(2, J+1):
        cur.append(cur[-1]*ratio*rat(2*j-3, 2*j))
    invp = p.inv()
    for s in range(1, S+1):
        # On radius 2 the absolute series is bounded by 4^s.
        err = D >> (J-2*s)
        hs = I(-err, err) - sum((cur[j]*moments[j] for j in range(1,J+1)), ZERO)
        yield hs
        prev, cur = cur, [(prev[j] - (prev[j-1] if j else ZERO) - a*cur[j])*invp
                          for j in range(J+1)]


def residual(coeffs, q):
    assert 0 < q.lo <= q.hi < D
    tail = q**(S+1) * (ONE-q).inv()
    partial = sum((w*q**s for s, w in enumerate(coeffs, 1)), ZERO)
    return partial - ONE + I(0, tail.hi)


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate assertions")
    d = 10**12
    root = isqrt(2*D*D)
    for n, sign in ((116921059105, -1), (116921059106, 1)):
        q = (ONE+I(root, root+1))*rat(2*n, d-n)
        value = residual(map(exp_neg, lift(n, d)), q)
        print("p =", n, "/", d, "threshold residual", value.show(16))
        assert (value*sign).lo > 0

    exponents = list(lift(1, 10))
    coeffs = list(map(exp_neg, exponents))
    for n, sign in ((740562685327, 1), (740562685328, -1)):
        q = exp_neg(LOG2*rat(10*n, 11*d))
        value = residual(coeffs, q)
        print("bits =", n, "/", d, "normalization residual", value.show(16))
        assert (value*sign).lo > 0

    # Independently compare the lifted exponents with direct row entropies.
    # The same interval engine is used for the elementary functions.
    for n in range(1, S//2+1):
        den = 10**n
        direct = ZERO
        lifted = ZERO
        for k in range(n+1):
            num = comb(n, k)*9**(n-k)
            prob = rat(num, den)
            direct = direct + prob*(log_int(den)-log_int(num))
            lifted = lifted + prob*exponents[n+k-1]
        diff = direct - lifted
        assert diff.lo <= 0 <= diff.hi and (diff.hi-diff.lo)*10**18 < D
    print(S//2, "row comparisons passed at p = 1/10")


if __name__ == '__main__':
    verify()
