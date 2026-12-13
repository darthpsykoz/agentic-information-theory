# Minimal GF(2^n) arithmetic and truncated Laurent series over it (pure Python, no CAS).
import functools


def pmod(a, m):
    dm = m.bit_length() - 1
    while a.bit_length() - 1 >= dm:
        a ^= m << (a.bit_length() - 1 - dm)
    return a


def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a


def _primes_dividing(n):
    return [r for r in range(2, n + 1) if n % r == 0 and all(r % s for s in range(2, r))]


def is_irred(m):
    """Rabin irreducibility test for a binary polynomial m (bit-encoded)."""
    n = m.bit_length() - 1

    def xpow2k(k):
        r = 2
        for _ in range(k):
            r = pmod(pmul(r, r), m)
        return r

    if xpow2k(n) != 2:
        return False
    for r in _primes_dividing(n):
        if pgcd(m, xpow2k(n // r) ^ 2) != 1:
            return False
    return True


@functools.lru_cache(None)
def irred(n):
    if n == 1:
        return 0b11
    for m in range(1 << n, 1 << (n + 1)):
        if m & 1 and is_irred(m):
            return m


class Field:
    def __init__(self, n):
        self.n = n
        self.mod = irred(n)
        self.q = 1 << n

    def mul(self, a, b):
        return pmod(pmul(a, b), self.mod)

    def sq(self, a):
        return self.mul(a, a)

    def pow(self, a, e):
        r = 1
        while e:
            if e & 1:
                r = self.mul(r, a)
            a = self.sq(a)
            e >>= 1
        return r

    def inv(self, a):
        assert a
        return self.pow(a, self.q - 2)

    def tr(self, a):
        s, t = 0, a
        for _ in range(self.n):
            s ^= t
            t = self.sq(t)
        assert s in (0, 1)
        return s

    def sqrt(self, a):
        return self.pow(a, self.q >> 1)

    def deg(self, a):
        """Degree over F_2 of the smallest subfield containing a."""
        t = a
        for k in range(1, self.n + 1):
            t = self.sq(t)
            if t == a:
                return k

    def build_as(self):
        """Table b -> w with w^2 + w = b (defined exactly when Tr b = 0)."""
        self.astab = {}
        for w in range(self.q):
            self.astab.setdefault(self.sq(w) ^ w, w)


class LS:
    """Truncated Laurent series sum_i c[i] t^(v+i) over a Field, fixed relative precision."""

    def __init__(self, F, v, c):
        self.F = F
        i = 0
        while i < len(c) and c[i] == 0:
            i += 1
        if i == len(c):
            self.v, self.c = 10 ** 6, []
        else:
            self.v, self.c = v + i, list(c[i:])

    def __add__(self, o):
        F = self.F
        if not self.c:
            return o
        if not o.c:
            return self
        v = min(self.v, o.v)
        top = min(self.v + len(self.c), o.v + len(o.c))
        c = [0] * max(top - v, 0)
        for k, a in enumerate(self.c):
            if self.v + k < top:
                c[self.v + k - v] ^= a
        for k, a in enumerate(o.c):
            if o.v + k < top:
                c[o.v + k - v] ^= a
        return LS(F, v, c)

    def __mul__(self, o):
        F = self.F
        if not self.c or not o.c:
            return LS(F, 0, [])
        P = min(len(self.c), len(o.c))
        c = [0] * P
        for i in range(P):
            a = self.c[i]
            if a:
                for j in range(P - i):
                    if o.c[j]:
                        c[i + j] ^= F.mul(a, o.c[j])
        return LS(F, self.v + o.v, c)

    def inv(self):
        F = self.F
        P = len(self.c)
        a0i = F.inv(self.c[0])
        c = [0] * P
        c[0] = a0i
        for k in range(1, P):
            s = 0
            for j in range(1, k + 1):
                if self.c[j]:
                    s ^= F.mul(self.c[j], c[k - j])
            c[k] = F.mul(s, a0i)
        return LS(F, -self.v, c)

    def coef(self, e):
        k = e - self.v
        if k < 0:
            return 0
        assert k < len(self.c), "precision exhausted"
        return self.c[k]

    def prec_top(self):
        return self.v + len(self.c)


def const(F, a, P):
    return LS(F, 0, [a] + [0] * (P - 1))
