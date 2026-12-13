"""Exhaustive sanity check of the bounds in
attempts/binary-cyclic-codes-asymptotically-good/2026-12-12-codex-new-r1-h.md
(Claims 1 and 2) on every nonzero binary cyclic code of odd length n in a given range.

For each odd n: factor x^n - 1 over GF(2) (cyclotomic cosets in GF(2^ord_n(2))), enumerate all generator polynomials
g | x^n - 1 with g != x^n - 1, compute the exact minimum distance with ./cycdist, and check
  Claim 1:  R*T <= sum_{t | T, t <= 1/delta} phi(t)
  Claim 2:  R*delta <= tau(T)/T * min_factorizations P
(the factor-2^a part of the length is absent since n is odd, H = 1).
Prints, per n: number of codes, max R*delta, the Claim-2 bound, T, and any violation.
Usage: python3 check_bounds.py NMIN NMAX   (n <= 63; paths relative to this directory)
"""
import sys, itertools, subprocess, os
from fractions import Fraction
from math import gcd
import random

HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(HERE, "cycdist")

def pmod(a, m):
    dm = m.bit_length() - 1
    while a and a.bit_length() - 1 >= dm:
        a ^= m << (a.bit_length() - 1 - dm)
    return a

def fmul(a, b, f):  # multiplication in GF(2)[x]/(f)
    return pmod(pmul(a, b), f)

def fpow(a, e, f):
    r = 1
    while e:
        if e & 1:
            r = fmul(r, a, f)
        a = fmul(a, a, f); e >>= 1
    return r

def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a

def irreducible(f):  # Rabin test over GF(2)
    m = f.bit_length() - 1
    if fpow(2, 2 ** m, f) != 2:
        return False
    for p in factorint(m):
        t = fpow(2, 2 ** (m // p), f) ^ 2
        if pgcd(f, t) != 1:
            return False
    return True

def factor_xn1(n):
    """Irreducible factors of x^n - 1 over GF(2), n odd, as bitmasks, via cyclotomic cosets."""
    m = ordmod(2, n)
    rnd = random.Random(1)
    while True:
        f = (1 << m) | rnd.getrandbits(m) | 1
        if irreducible(f):
            break
    N = 2 ** m - 1
    while True:
        a = fpow(rnd.getrandbits(m) | 2, N // n, f)
        if a != 1 and all(fpow(a, n // p, f) != 1 for p in factorint(n)):
            break
    seen = set(); out = []
    for s in range(n):
        if s in seen:
            continue
        coset = []
        c = s
        while c not in coset:
            coset.append(c); c = 2 * c % n
        seen.update(coset)
        poly = [1]  # coefficients in GF(2^m), low degree first
        for j in coset:
            r = fpow(a, j, f)
            new = [0] * (len(poly) + 1)
            for i, cf in enumerate(poly):
                new[i + 1] ^= cf
                new[i] ^= fmul(cf, r, f)
            poly = new
        v = 0
        for i, cf in enumerate(poly):
            assert cf in (0, 1)
            v |= cf << i
        out.append(v)
    prod = 1
    for v in out:
        prod = pmul(prod, v)
    assert prod == (1 << n) | 1
    return out

def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1; b >>= 1
    return r

def ordmod(a, m):
    if m == 1:
        return 1
    k, v = 1, a % m
    while v != 1:
        v = v * a % m; k += 1
    return k

def lcm(a, b):
    return a * b // gcd(a, b)

def factorint(m):
    out = {}; p = 2
    while p * p <= m:
        while m % p == 0:
            out[p] = out.get(p, 0) + 1; m //= p
        p += 1
    if m > 1:
        out[m] = out.get(m, 0) + 1
    return out

def phi(m):
    r = m
    for p in factorint(m):
        r = r // p * (p - 1)
    return r

def divisors(m):
    return [d for d in range(1, m + 1) if m % d == 0]

def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
        yield [[first]] + part

def claim2_P(B):
    """min over pairwise-coprime factorizations of B of the product in Claim 2."""
    if B == 1:
        return Fraction(1)
    comps = [p ** a for p, a in factorint(B).items()]
    best = None
    for part in set_partitions(comps):
        bs = [1 for _ in part]
        for i, blk in enumerate(part):
            for c in blk:
                bs[i] *= c
        P = Fraction(1)
        for i, b in enumerate(bs):
            e = ordmod(2, b)
            rest = 1
            for j, b2 in enumerate(bs):
                if j != i:
                    rest = lcm(rest, ordmod(2, b2))
            g = gcd(e, rest)
            q = 2 ** g
            P *= 1 - (1 - Fraction(gcd(b, q - 1), b)) / (q + 1)
        if best is None or P < best:
            best = P
    return best

def run(n):
    rad = 1
    for p in factorint(n):
        rad *= p
    L = ordmod(2, rad)
    B = gcd(n, 2 ** L - 1)
    T = n // B
    divT = divisors(T)
    tau = len(divT)
    P = claim2_P(B)
    bound2 = Fraction(tau, T) * P
    fl = factor_xn1(n)
    full = (1 << n) | 1
    best = Fraction(0); bestcode = None; viol = []
    count = 0
    for mask in range(1 << len(fl)):
        g = 1; h = 1
        for i, f in enumerate(fl):
            if mask >> i & 1:
                g = pmul(g, f)
            else:
                h = pmul(h, f)
        if g == full or h == 1:
            continue  # zero code
        k = h.bit_length() - 1
        d = int(subprocess.check_output([EXE, str(n), "%x" % g, "%x" % h]).decode())
        count += 1
        R = Fraction(k, n); delta = Fraction(d, n)
        rd = R * delta
        if rd > best:
            best, bestcode = rd, (k, d)
        c1 = sum(phi(t) for t in divT if t * d <= n)
        if R * T > c1:
            viol.append(("claim1", k, d))
        if rd > bound2:
            viol.append(("claim2", k, d))
    print(f"n={n} codes={count} T={T} B={B} maxRdelta={float(best):.4f} at [n,k,d]=[{n},{bestcode[0]},{bestcode[1]}]"
          f" claim2bound={float(bound2):.4f} violations={viol}")
    sys.stdout.flush()
    return viol

if __name__ == "__main__":
    a, b = int(sys.argv[1]), int(sys.argv[2])
    bad = []
    for n in range(a, b + 1):
        if n % 2 == 1 and n >= 3:
            bad += run(n)
    print("TOTAL VIOLATIONS:", len(bad))
