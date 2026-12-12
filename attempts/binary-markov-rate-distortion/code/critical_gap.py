"""Exact finite checks for the binary Markov critical-gap argument. No dependencies."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod


def words(n):
    return product((1, -1), repeat=n)


def flip(y):
    return tuple(-s for s in y)


p, d, r = F(1, 4), F(1, 19), F(3, 17)
rho, z, a = 1-2*p, 1-2*d, 1/(2*r)
assert r*r == rho*d*(1-d)/z**2


def source(x):
    return prod((p if s != t else 1-p for s, t in zip(x, x[1:])),
                start=F(1, 2) if x else F(1))


def inverse(y, x):
    return prod((1+s*t/z)/2 for s, t in zip(y, x))


def gram(w):
    row = {x: source(x)*inverse(w, x) for x in words(len(w))}
    return {y: sum(v*inverse(y, x) for x, v in row.items())
            for y in words(len(w))}


def witness():
    w = (1, -1, 1, -1)
    f = {x: inverse(w, x)+inverse(flip(w), x) for x in words(4)}
    m = -sum(source(x)*v for x, v in f.items())
    assert m == 2*r**4 * F(10151, 10368)
    v2 = sum(source(x)*v*v for x, v in f.items())
    t = m/(2*v2)
    assert max(abs(t*v) for v in f.values()) <= F(1, 2)
    for y in words(4):
        assert sum(v * prod(1-d if s == t0 else d for s, t0 in zip(x, y))
                   for x, v in f.items()) == int(y in (w, flip(w)))
    print("Lower bound on gap in nats at D=1/19:", m*m/(16*v2))


def forward(values, n):
    """Apply the product BSC in place by coordinate sweeps."""
    for i in range(n):
        for x in words(n):
            if x[i] == 1:
                y = x[:i]+(-1,)+x[i+1:]
                u, v = values[x], values[y]
                values[x], values[y] = (1-d)*u+d*v, d*u+(1-d)*v
    return values


def check_tiles():
    length = 3
    w = (1, -1, 1)
    row = gram(w)

    def part(y):
        return (1-sum(s != t for s, t in zip(y, w)))*row[y]/row[w]

    h = {y: part(y)+part(flip(y)) for y in words(length)}
    assert min(h.values()) < 0 < h[w]
    g = forward(h.copy(), length)
    states = {(): (F(1), F(0), F(1))}
    for n in range(1, 11):
        for y in words(n):
            u, v, _ = states[y[:-1]]
            b = a*(u+y[-1]*v/z)
            reset = h[y[-length:]]*states[y[:-length]][2] if n >= length else 0
            states[y] = (b+reset, rho*a*(y[-1]*u/z+v), b)
            assert states[y][0] > 0
        observed = forward({y: states[y][0]*r**n for y in words(n)}, n)
        for x, value in observed.items():
            # Independent calculation of the likelihood ratio by interval weights.
            Z = [F(1)]
            for i in range(1, n+1):
                delta = 0
                if i >= length:
                    j = i-length
                    cut = source(x[:j])*g[x[j:i]]*source(x[i:])*r**length
                    delta = cut/source(x)*Z[max(0, j-1)]
                Z.append(Z[-1]+delta)
            assert value == Z[-1]*source(x)
    print("Repaired positive masses and channel identities:", len(states)-1, "words")


def sqrt_bounds(x):
    scale = 10**20
    k = isqrt(int(x*scale**2))
    return F(k, scale), F(k+1, scale)


def atan_bounds(x):
    s = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(16))
    return s, s+x**33/33


def log_bounds(x):
    t = (x-1)/(x+1)
    assert 0 < t < 1
    s = 2*sum(t**(2*i+1)/(2*i+1) for i in range(96))
    return s, s+2*t**193/(193*(1-t*t))


def exponent():
    # At criticality alpha^2+beta^2=(1+z_c^-2)/2 and alpha beta=d_c(1-d_c)/z_c^2.
    z2 = F(8, 9)
    ab = (1-z2)/(4*z2)
    trace = p*(1+1/z2)/2
    rad = sqrt_bounds(trace**2+4*rho*ab**2)
    for i in (0, 1):
        pi = 16*atan_bounds(F(1, 5))[i]-4*atan_bounds(F(1, 239))[1-i]
        root = sqrt_bounds(sqrt_bounds(z2)[i]*(1-z2)/4)[i]
        lam = (trace+rad[i])/2
        bound = pi*root*log_bounds(4*lam/p**2)[i]
        assert F("1.44390448") < bound < F("1.44390449")
    print("Critical constant in (1.44390448, 1.44390449)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    witness()
    check_tiles()
    exponent()
