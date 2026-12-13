"""Scan 1-perfect parameters (q non-prime-power, e=1 radius) and certify the integral relaxation.

For each q (not a prime power) and n <= NMAX with V = 1+n(q-1) | q^n and q | V (Lloyd), x = V/q:
  HR  : Heden-Roos condition V | q^(n-x+1).
  SYM : symmetric certificate, for every p^e || q:
        mu_p := max(0, max_{1<=j<=x-1} (e*j - v_p(C(n-x+j, j))))
        mu_p + v_p(x) + v_p(C(n,x)) - e*(x-1) <= 0.
If HR fails, no integer-valued f with (I+A)f = 1 exists.  If SYM holds, one exists
(Theorem 1 + Lemma 3 of the attempt file).  Usage: python3 scan.py QMAX NMAX
"""
import sys
from math import comb

def vp(m, p):
    if m == 0: return 10**9
    c = 0
    while m % p == 0: m //= p; c += 1
    return c

def factor(q):
    f = {}; d = 2
    while d*d <= q:
        while q % d == 0: f[d] = f.get(d, 0)+1; q //= d
        d += 1
    if q > 1: f[q] = f.get(q, 0)+1
    return f

def vp_binom(N, K, p):
    # Legendre
    def vf(m):
        s = 0
        while m: m //= p; s += m
        return s
    return vf(N) - vf(K) - vf(N-K)

def sym_ok(n, x, p, e):
    t = n - x
    mu = 0
    for j in range(1, x):
        mu = max(mu, e*j - vp_binom(t+j, j, p))
    return mu + vp(x, p) + vp_binom(n, x, p) - e*(x-1) <= 0

if __name__ == '__main__':
    QMAX, NMAX = int(sys.argv[1]), int(sys.argv[2])
    stats = {'adm': 0, 'hrfail': 0, 'sym': 0, 'open_nosym': []}
    for q in range(6, QMAX+1):
        f = factor(q)
        if len(f) < 2: continue
        for n in range(2, NMAX+1):
            V = 1 + n*(q-1)
            if V % q or pow(q, n, V): continue
            x = V // q
            stats['adm'] += 1
            hr = pow(q, n-x+1, V) == 0
            if not hr:
                stats['hrfail'] += 1; tag = 'HR-excluded'
            elif all(sym_ok(n, x, p, e) for p, e in f.items()):
                stats['sym'] += 1; tag = 'HR-pass, integral relaxation FEASIBLE (sym certificate)'
            else:
                stats['open_nosym'].append((q, n)); tag = 'HR-pass, no sym certificate'
            print(q, n, x, V, tag)
    print('admissible', stats['adm'], 'HR-excluded', stats['hrfail'], 'sym-certified', stats['sym'],
          'uncertified', stats['open_nosym'])
