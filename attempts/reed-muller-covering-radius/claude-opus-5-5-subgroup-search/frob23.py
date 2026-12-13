# Exhaustive search: f invariant under H (|H| = 23) and under Frobenius x -> x^2.
# Coset index j in Z/89; Frobenius acts as j -> 2j mod 89: orbits {0} + 8 of size 11.
# 2 bits per orbit structure: f(0) plus 9 orbit bits = 10 bits, 1024 functions.
import itertools
import numpy as np
from gf import gauss_matrix

S = gauss_matrix(23)
c = 89
orbits, seen = [], set()
for j in range(c):
    if j in seen:
        continue
    o, k = [], j
    while k not in o:
        o.append(k)
        k = 2 * k % c
    seen |= set(o)
    orbits.append(o)
print("orbit sizes", [len(o) for o in orbits])
hist = {}
for bits in itertools.product([1, -1], repeat=len(orbits) + 1):
    s0 = bits[0]
    s = np.zeros(c, dtype=np.int64)
    for b, o in zip(bits[1:], orbits):
        s[o] = b
    W = np.concatenate([[s0 + 23 * s.sum()], s0 + S @ s])
    m = int(np.abs(W).max())
    hist[m] = hist.get(m, 0) + 1
print("max|W| histogram (smallest)", sorted(hist.items())[:6])
print("best nl in class", 1024 - min(hist) // 2)
