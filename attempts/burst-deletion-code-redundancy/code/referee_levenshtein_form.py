"""Referee: check that the attempt's L_a(n) syndrome sigma(x)=sum_i i*(x_i xor x_{i+1}) (x_{n+1}=0)
equals VT(psi(x)) of Wang-Tang-Sima-Gabrys-Farnoud (arXiv:2210.11818, Eq. (6), Thm 6), and that
VT(psi(x)) == -VT^(r)(0x) mod 2n (Levenshtein's run-index form, their Eq. (4)-(5)), so that the
classes L_a(n) are exactly Levenshtein's codes C_L(-a, n)."""
from itertools import product
def sigma(x):
    n = len(x); return sum((i + 1) * (x[i] ^ (x[i + 1] if i + 1 < n else 0)) for i in range(n))
def vt_runidx(w):
    r, out = 0, 0
    for i in range(len(w)):
        if i > 0 and w[i] != w[i - 1]: r += 1
        out += r
    return out
for n in range(1, 15):
    M = 2 * n
    assert all((sigma(x) + vt_runidx((0,) + x)) % M == 0 for x in product((0, 1), repeat=n)), n
print("sigma(x) == -VT^(r)(0x) mod 2n for all x, n <= 14")
assert vt_runidx((0,1,1,1,0,1,0,0)) == 16   # worked example in 2210.11818
