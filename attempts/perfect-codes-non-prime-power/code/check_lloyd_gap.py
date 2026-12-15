"""Exact radius-two exclusions. Run with Python 3.10+ (standard library)."""
from functools import cache
import sys


def primes(n):
    assert n >= 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        yield n


PREC = 1024


@cache
def scaled_log(p):
    # ln(p) = h ln(2) + 2 atanh((p-2^h)/(p+2^h)).
    # Fixed-point lower approximations to successive odd powers.
    def series(a, b):
        x = (a << PREC) // b
        total = 0
        for j in range(1, PREC, 2):
            total += (2*x)//j
            x = x*a*a//(b*b)
        return total

    if p == 2:
        return series(1, 3)
    h = p.bit_length()-1
    return h*scaled_log(2) + series(p-(1 << h), p+(1 << h))


def gram(rows):
    # Fraction-free Gram-Schmidt. D[j+1]/D[j] is the squared length.
    t = len(rows)
    L = [[sum(a*b for a, b in zip(x, y)) for y in rows] for x in rows]
    D = [1]
    for i in range(t):
        pivot = L[i][i]
        assert pivot > 0
        for j in range(i+1, t):
            for h in range(i+1, j+1):
                L[j][h], rem = divmod(pivot*L[j][h] - L[j][i]*L[h][i], D[i])
                assert not rem
        D.append(pivot)
    return D, L


def reduce_basis(rows):
    # Integral LLL. Only row additions and swaps change the basis.
    D, L = gram(rows)
    t = len(rows)
    i = 1
    while i < t:
        for j in reversed(range(i)):
            v = L[i][j]
            den = D[j+1]
            if 2*abs(v) <= den:
                continue
            m = (v + den//2)//den
            rows[i] = [x-m*y for x, y in zip(rows[i], rows[j])]
            L[i][j] -= m*den
            for h in range(j):
                L[i][h] -= m*L[j][h]
        v = L[i][i-1]
        z = D[i-1]*D[i+1] + v*v
        if 4*z >= 3*D[i]*D[i]:
            i += 1
            continue
        rows[i-1], rows[i] = rows[i], rows[i-1]
        for j in range(i-1):
            L[i-1][j], L[i][j] = L[i][j], L[i-1][j]
        new = z//D[i]
        for j in range(i+1, t):
            a, b = L[j][i-1], L[j][i]
            L[j][i-1] = (a*v + b*D[i-1])//D[i]
            L[j][i] = (a*D[i+1] - b*v)//D[i]
        D[i] = new
        i = max(1, i-1)


def separated(logs, bits, bound):
    assert bits <= PREC-32
    rows = [[int(i == j) for j in range(len(logs))] +
            [x >> (PREC-bits)] for i, x in enumerate(logs)]
    reduce_basis(rows)
    # Independent of reduction quality, check the final basis from scratch.
    D, _ = gram(rows)
    threshold = (len(logs)+(2*len(logs)+1)**2)*bound**2
    return all(y > threshold*x for x, y in zip(D, D[1:]))


@cache
def gap_bits(support):
    logs = tuple(map(scaled_log, support))
    t = len(logs)
    assert 2 <= t <= 7
    B = 1 << 112
    best = None
    while True:
        bits = t*(B.bit_length()+4)
        if best is not None and bits >= best:
            return best
        while not separated(logs, bits, B):
            bits += t
            if best is not None and bits >= best:
                return best
        best = bits
        # d^3 < 8k 2^bits and s < d 2^(bits+1), with 8k < 2^23.
        B = bits+1+(bits+23+2)//3


def smooth(ps, limit):
    if not ps:
        yield 1
        return
    p, *rest = ps
    x = 1
    while x <= limit:
        for y in smooth(rest, limit//x):
            yield x*y
        x *= p


def strip(x, ps):
    assert x > 0
    for p in ps:
        while x % p == 0:
            x //= p
    return x


def reconstruct(k, d, q_min):
    v, rem = divmod(d*d-1, k)
    if rem or v+1 < q_min:
        return None
    q = v+1
    if (k*q*q) % 4:
        return None
    r, rem = divmod(q*(d*d-1)+6-2*d, 4)
    if not rem:
        return q, 2+k*q*q//4, r, r+d
    return None


def check(k):
    support = tuple(primes(2*(k+8)))
    if len(support) == 1:
        # Two powers of two cannot have ratio strictly between 1 and 2.
        return 0, 0, 0
    bits = gap_bits(support)
    limit = 1 << ((bits+(8*k).bit_length()+2)//3)
    gaps = range(2, limit+1) if k == 1 else smooth(tuple(primes(k-1)), limit)
    total = integral = 0
    for d in gaps:
        total += 1
        pair = reconstruct(k, d, 6)
        if pair is None:
            continue
        integral += 1
        q, n, r, s = pair
        assert 1 < r < s <= n and d < r
        if strip(r, support) == strip(s, support) == 1:
            raise ValueError((k, q, d, r))
    return bits, total, integral


def self_test():
    from math import isqrt
    # Compare the gap parametrization with direct integral Lloyd roots.
    direct = set()
    for q in range(2, 81):
        for n in range(3, 2001):
            a = n*(q-1)
            V = 1+a+n*(n-1)*(q-1)**2//2
            z = 2*(q-1)*(n-2)+3*q
            D = z*z-8*V
            h = isqrt(D)
            if h*h != D or (z-h)%(2*q) or (z+h)%(2*q):
                continue
            r, s = (z-h)//(2*q), (z+h)//(2*q)
            if 1 <= r < s <= n:
                direct.add((q, n, r, s))
    rebuilt = set()
    for q in range(2, 81):
        for d in range(2, 100):
            k, rem = divmod(d*d-1, q-1)
            if rem:
                continue
            pair = reconstruct(k, d, 2)
            if pair and pair[1] <= 2000 and 1 <= pair[2] < pair[3] <= pair[1]:
                rebuilt.add(pair)
    assert rebuilt == direct
    assert (2, 5, 2, 4) in direct and (3, 11, 6, 9) in direct
    for m in range(1, 101):
        got = sorted(smooth(tuple(primes(m)), 1000))
        assert got == [d for d in range(1, 1001) if pow(m, 10, d) == 0]
    print("cross-checks:", len(direct), "root pairs and 100 gap lists")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    self_test()
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    assert 1 <= N <= 10**6
    tot = count = mx = 0
    for k in range(1, N+1):
        bits, num, ii = check(k)
        mx = max(mx, bits)
        tot += num
        count += ii
        if k % 10000 == 0 or k == N:
            print(f"k <= {k}: max bits {mx}, gaps {tot}, integral {count}", flush=True)
    print("No survivors.", gap_bits.cache_info())
