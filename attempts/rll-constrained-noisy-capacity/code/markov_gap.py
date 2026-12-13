"""Rational certificate for the Fibonacci series in 2026-12-12-codex-scheduled.md.

Run with Python 3, no third-party dependencies. All interval endpoints are
integers in units of 10**-55. No floating point values enter the tests.
"""
from fractions import Fraction
from math import comb, isqrt

SCALE = 10**55
N = 100


def check(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


class Box:
    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        return Box(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __mul__(self, other):
        products = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Box(min(products)//SCALE, -((-max(products))//SCALE))

    def mag(self):
        return Fraction(max(abs(self.lo), abs(self.hi)), SCALE)


def rational(p, q=1):
    check(q > 0)
    return Box(p*SCALE//q, -((-p*SCALE)//q))


def log_ratio(p, q):
    # log(p/q) = 2 atanh(x), |x| <= 1/3. Tail after 70 terms
    # bounded by 3*(1/3)**141 < 1/SCALE.
    check(3*abs(p-q) <= p+q and 3*SCALE < 3**141)
    x = rational(p-q, p+q)
    y = x*x
    value = rational(0)
    for i in reversed(range(70)):
        value = rational(2, 2*i+1) + y*value
    return x*value + Box(-1, 1)


def pinned_log(erased, ends, q, degree):
    """Sum exp(-sum q[d] e**(d-1) x[i] x[i+d]) over legal completions."""
    count = 0
    z = [rational(0) for _ in range(degree+1)]
    free = erased
    while True:
        word = free | ends
        if not (word & (word >> 1)):
            count += 1
            # g is the exponent, w=exp(g). Use w'=g'w.
            g = [rational(0)]
            for k in range(1, degree+1):
                pairs = bin(word & (word >> (k+1))).count("1")
                g.append(-q[k+1]*rational(pairs))
            w = [rational(1)]
            for i in range(1, degree+1):
                term = rational(0)
                for k in range(1, i+1):
                    term = term + rational(k, i)*g[k]*w[i-k]
                w.append(term)
            z = [a+b for a, b in zip(z, w)]
        if free == 0:
            break
        free = (free-1) & erased
    # Nonconstant log coefficients via Z'=Z*(log Z)'.
    coeff = [None]
    for i in range(1, degree+1):
        term = z[i]
        for k in range(1, i):
            term = term + -(rational(k, i)*coeff[k]*z[i-k])
        coeff.append(term*rational(1, count))
    return count, coeff


def enumerate_masks(n, q):
    """Independent check of cancellation with pair terms alone at distance n."""
    total = [rational(0) for _ in range(n)]
    for mask in range(1 << (n-1)):
        erased = mask << 1
        size = bin(mask).count("1")
        degree = n-1-size
        mixed = [rational(0) for _ in range(degree+1)]
        num = den = 1
        for left in (0, 1):
            for right in (0, 1):
                count, coeff = pinned_log(erased, left | (right << n), q, degree)
                if left == right:
                    num *= count
                else:
                    den *= count
                for k in range(1, degree+1):
                    mixed[k] = mixed[k] + (coeff[k] if left == right else -coeff[k])
        mixed[0] = log_ratio(num, den)
        # Both endpoints observed, mask probability e**size (1-e)**(n+1-size).
        for k, value in enumerate(mixed):
            for r in range(degree-k+1):
                weight = rational((-1)**r * comb(n+1-size, r))
                total[size+k+r] = total[size+k+r] + weight*value
    for value in total:
        check(value.lo <= 0 <= value.hi and value.mag() < Fraction(1, 10**40))


def main():
    f = [0, 1]
    for _ in range(N+2):
        f.append(f[-1]+f[-2])
    a = [rational(0), rational(0)] + [
        log_ratio(f[k]**2+(-1)**k, f[k]**2) for k in range(2, N+1)]
    b = [rational((-1)**k, f[k+1]*f[k+2]) for k in range(N+1)]
    c = [rational((-1)**k, f[k+3]**2) for k in range(N+1)]
    d = []
    for n in range(N+1):
        total = rational(0)
        for k in range(n+1):
            total = total + b[k]*b[n-k] + -(a[k]*c[n-k])
        d.append(total)
    root = isqrt(5*SCALE**2)
    rho = (rational(3) + -Box(root, root+1))*rational(1, 2)
    check(rho.hi*1000 < 383*SCALE)
    error = sum(2**k*(d[k]+rho*d[k-1]).mag() for k in range(2, N+1))
    forcing = max(2**k*(a[k]+rho*a[k-1]).mag() for k in range(6, N+1))
    check(error < Fraction(174, 1000))
    check(forcing < Fraction(6, 1000))
    # Common majorant 100*(k+1)*(4/5)^k for either scaled tail.
    u = Fraction(4, 5)
    tail = 100*u**(N+1)*((N+2)/(1-u)+u/(1-u)**2)
    check(tail < Fraction(1, 1000))
    q = [rational(0), rational(0)]
    for n in range(2, 9):
        value = a[n]
        for k in range(1, n-1):
            value = value + -(d[k]*q[n-k])
        q.append(value)
        check(2*q[n].lo > q[n-1].hi)
    check(q[2].lo*100 > 69*SCALE)
    print("PASS: q2 > .69 and q[n] > q[n-1]/2 through n=8")
    for n in range(2, 9):
        enumerate_masks(n, q)
    print("PASS: direct masked log cross ratios through distance 8")
    print("PASS: scaled D sum < .175, scaled A supremum from n=6 < .007")


if __name__ == "__main__":
    main()
