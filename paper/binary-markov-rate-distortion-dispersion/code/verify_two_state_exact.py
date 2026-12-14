"""Exact rational-arithmetic checks of the two-state backward representation (Lemma 1)
and of the printed constants.

Parametrize the source by r = sqrt(rho) in (0,1), rho = 1 - 2p, so p = (1 - r^2)/2 and
Gray's critical distortion is D_c = (1 - r)^2 / (2 (1 + r^2)); with r rational everything is
rational and the checks below are exact (fractions.Fraction, no floating point).

For several rational r and d in {D_c/2, D_c} we verify, for every word x in {+1,-1}^n,
1 <= n <= N_MAX:
  (a) every entry of A_{+1}(d), A_{-1}(d) is >= 0, and some entry is < 0 at d = D_c + 1/1000;
  (b) A_{+1}(d) + A_{-1}(d) = [[1-p, p], [p, 1-p]];
  (c) off-diagonal entries equal p/2 (fair emission on hidden flips);
  (d) (1-d) A_x(d) + d A_{-x}(d) = A_x(0) = (1/4) u_x u_x^T, u_x = (1 + x r, 1 - x r);
  (e) the BSC(d) output of the hidden-Markov reconstruction equals the Markov law P_n(x),
      computed by brute force over all hidden paths AND all reconstruction words y, and the
      joint law factorizes as Pr(Y=y, X=x) = Q(y) (1-d)^{n-j} d^j, j = d_H(x, y).
Finally, D_c(1/4) = (1 - sqrt(8/9))/2 is enclosed by exact rational bounds and the printed
value 0.0286 (to four decimals) is checked, as is D_c = (1-r)^2/(2(1+r^2)) =
(1 - sqrt(1 - (p/(1-p))^2))/2 at the rational test points.
Run: python3 verify_two_state_exact.py   (about 20 s)
"""
from fractions import Fraction as Fr
from itertools import product
from math import prod, isqrt

N_MAX = 8
SPINS = (1, -1)


def A(y, d, r):
    rho = r * r
    z = 1 - 2 * d
    return {(1, 1): (1 + rho + 2 * y * r / z) / 4, (1, -1): (1 - rho) / 4,
            (-1, 1): (1 - rho) / 4, (-1, -1): (1 + rho - 2 * y * r / z) / 4}


def check(r):
    rho = r * r
    p = (1 - rho) / 2
    c = (1 - r) ** 2 / (2 * (1 + rho))
    # D_c identity: 1 - (p/(1-p))^2 = (rho/(1-p)^2) and sqrt = r/(1-p) = 2r/(1+rho)
    assert 1 - (p / (1 - p)) ** 2 == (2 * r / (1 + rho)) ** 2
    assert c == (1 - 2 * r / (1 + rho)) / 2 and 0 < c < p
    for d in (c / 2, c):
        As = {y: A(y, d, r) for y in SPINS}
        assert all(v >= 0 for y in SPINS for v in As[y].values())                     # (a)
        for e in As[1]:
            T = (1 - p) if e[0] == e[1] else p
            assert As[1][e] + As[-1][e] == T                                            # (b)
            if e[0] != e[1]:
                assert As[1][e] == As[-1][e] == p / 2                                   # (c)
        for x in SPINS:
            u = {1: 1 + x * r, -1: 1 - x * r}
            for e in As[1]:
                assert (1 - d) * As[x][e] + d * As[-x][e] == A(x, Fr(0), r)[e] == u[e[0]] * u[e[1]] / 4  # (d)
        for n in range(1, N_MAX + 1):
            words = list(product(SPINS, repeat=n))
            Q = {}
            for y in words:
                tot = Fr(0)
                for h in product(SPINS, repeat=n + 1):
                    tot += prod(As[y[i]][(h[i], h[i + 1])] for i in range(n))
                Q[y] = tot / 2
            assert sum(Q.values()) == 1 and min(Q.values()) >= 0
            for x in words:
                F = sum(a != b for a, b in zip(x, x[1:]))
                Pn = Fr(1, 2) * p ** F * (1 - p) ** (n - 1 - F)
                out = Fr(0)
                for y in words:
                    j = sum(a != b for a, b in zip(x, y))
                    out += Q[y] * (1 - d) ** (n - j) * d ** j
                assert out == Pn                                                        # (e)
    dabove = c + Fr(1, 1000)
    assert min(v for y in SPINS for v in A(y, dabove, r).values()) < 0                  # (a) failure
    return p, c


for r in (Fr(1, 3), Fr(1, 2), Fr(3, 5), Fr(2, 3), Fr(4, 5)):
    p, c = check(r)
    print(f"r = {r}: p = {p}, D_c = {c}: all exact checks passed for n <= {N_MAX}")

# D_c(1/4) = (1 - sqrt(8/9))/2 = (3 - 2 sqrt 2)/6. Enclose sqrt 2 by rationals.
S = 10 ** 30
lo = Fr(isqrt(2 * S * S), S)          # lo <= sqrt 2
hi = lo + Fr(1, S)                    # hi >= sqrt 2
assert lo * lo <= 2 <= hi * hi
c_lo, c_hi = (3 - 2 * hi) / 6, (3 - 2 * lo) / 6
assert Fr(2855, 100000) <= c_lo and c_hi <= Fr(2865, 100000)   # rounds to 0.0286
print(f"D_c(1/4) in [{float(c_lo):.12f}, {float(c_hi):.12f}]  -> printed 0.0286 OK")
# also the alternative closed form at p = 1/4: (1 - r)^2 / (2 (1 + r^2)) with r^2 = 1/2
# equals (3/2 - sqrt 2)/3 = (3 - 2 sqrt 2)/6: identical expression.
print("all checks passed")
