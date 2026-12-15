"""Integer-only exclusion of c <= rad(abc)^(25/12), independent of LLL.
Run python3 -B attempts/perfect-codes-non-prime-power/code/verify_perfect_audit.py
"""
from math import gcd, isqrt
from fractions import Fraction


def smooth_six(limit):
    x = 1
    while x <= limit:
        y = x
        while y <= limit:
            yield y
            y *= 3
        x *= 2


def prime_powers(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            w = 1
            while n % p == 0:
                w *= p
                n //= p
            yield w
        p += 1 if p == 2 else 2
    if n > 1:
        yield n


def square_roots_of_one(k):
    # CRT, including the extra signs modulo a power of two.
    roots, modulus = [0], 1
    for w in prime_powers(k):
        local = [1] if w == 2 else [1, w-1]
        if w % 8 == 0:
            local += [w//2+1, w//2-1]
        inv = pow(modulus, -1, w)
        roots = [x + modulus * ((y-x)*inv % w) for x in roots for y in local]
        modulus *= w
    assert modulus == k
    return roots


def gaps(k, h, limit):
    # b^2 = h^2 mod k, with h invertible. Include k=1.
    if k > 10**8:
        # Sparse case. Scan the quotient j, retaining exact positive squares.
        for j in range((1-h*h+k-1)//k, (limit*limit-h*h)//k + 1):
            z = h*h + j*k
            b = isqrt(z)
            if b*b == z:
                yield b
        return
    for u in square_roots_of_one(k):
        start = (h*u-1) % k + 1
        yield from range(start, limit+1, k)


def supported(n, m):
    assert n > 0 and m > 0
    while n > 1:
        v = gcd(n, m)
        if v == 1:
            return False
        n //= v
    return True


def test():
    # Previous Matveev and fixed-point estimates, with ln(2) in (1/2,1).
    assert (14*30**10 * 15**7)**2 * 7**9 < (10**28)**2
    assert ((1 << 112)-1) > 4*113*10**27
    assert 21*(512*4+1) < 2**16
    assert 2*3*5*7*11*13*17*19 > 2*(10**6+8)
    for volume, exceptions, den in ((108, 72, 160), (50, 40, 61)):
        assert Fraction(exceptions, volume*(volume-2)+exceptions) == Fraction(1, den)
    for k in range(1, 500):
        h = 5*k + 1
        assert sorted(gaps(k, h, 1500)) == [
            b for b in range(1, 1501) if (b*b-h*h) % k == 0]
    assert 6*30*29*(169+3*21) < 3*26**4
    assert 520 < 23**2
    assert 180*2 < 520
    assert 5*23*20 == 2300
    assert 7*5+1 < (20*23)*(40*23)**2
    for k in (100000001, 100000004, 100000007):
        h = 11000
        assert sorted(gaps(k, h, 12000)) == [
            b for b in range(1, 12001) if (b*b-h*h) % k == 0]
    assert 7*180*23 < 20*40*23**2


def audit():
    # T = k/g < 20*23.  If k >= 8, q/k < (40*23)^2.
    T, U = 20*23, 40*23
    counts = [0]*5
    for g in smooth_six(T*U**2):
        for h in range(1, 5*T+2):
            k, residue = divmod(g*h-1, 5)
            if residue or not k or k >= T*g:
                continue
            counts[0] += 1
            for b in gaps(k, h, min(T*U, k*(U if k >= 8 else 180*23)//g)):
                counts[1] += 1
                d = g*b
                if k > 1 and not supported(d, k-1):
                    continue
                qminus, rem = divmod(d*d-1, k)
                assert rem == 0
                q = qminus+1
                if q < 6 or k*q*q % 4 or not supported(d, q):
                    continue
                counts[2] += 1
                # Solve the original Lloyd quadratic, not the gap formula.
                n = 2+k*q*q//4
                v = 1+n*(q-1)+n*(n-1)//2*(q-1)**2
                total = 2*(q-1)*(n-2)+3*q
                disc = total**2-8*v
                assert disc == (d*q)**2
                delta = isqrt(disc)
                r, rem = divmod(total-delta, 2*q)
                s, rest = divmod(total+delta, 2*q)
                if rem or rest or not 1 <= r < s <= n or gcd(r, s) != g:
                    continue
                counts[3] += 1
                j, rem = divmod(q-25*k-11, g*g)
                assert not rem and b*b == h*h+k*j
                assert (h*h+j) % gcd(b, k-1) == 0
                z = gcd(gcd(r*s, q), k+8)
                while gcd(z, 6) > 1:
                    z //= gcd(z, 6)
                assert (169*j-21*h*h) % z == 0
                if supported(r*s, 2*q):
                    counts[4] += 1
                    raise ValueError((q, n, r, s))
    print("g,h pairs / CRT gaps / q,d / Lloyd and gcd / survivors", counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    test()
    audit()
