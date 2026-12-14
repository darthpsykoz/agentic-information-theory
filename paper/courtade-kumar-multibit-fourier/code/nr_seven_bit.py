"""Independent exact re-verification of a seven-bit quantizer with high-noise coefficient
B > 7 (the phenomenon first reported by Dasari, 2026), built from the length-14 code obtained
by shortening and puncturing the Nordstrom-Robinson code (Gray image of the Z4 octacode).

B(Q) = sum_i E[E[X_i | Q]^2] is computed exactly.  A certified noise window follows from the
two elementary bounds (nats)
    I(Q(X); Y) >= (rho^2/2) B(Q),            k C(rho) <= k (rho^2/2 + rho^4/(12(1-rho^2))),
so Q beats k coordinates whenever B(Q) > k (1 + rho^2/(6(1-rho^2))), checked in exact rationals.
Standard library only.
"""
from fractions import Fraction as Fr

g = [3, 1, 2, 1]                       # g(x) = x^3 + 2x^2 + x + 3 divides x^7 - 1 over Z4
G = []
for s in range(4):
    row = [0] * 8
    for j in range(4):
        row[s + j] = g[j]
    row[7] = (-sum(row[:7])) % 4       # parity digit
    G.append(row)
gray = {0: (0, 0), 1: (0, 1), 2: (1, 1), 3: (1, 0)}
nr16 = []
for c in range(256):
    u = [(c >> (2 * t)) & 3 for t in range(4)]
    z = [sum(u[t] * G[t][j] for t in range(4)) % 4 for j in range(8)]
    bits = 0
    for j in range(8):
        b0, b1 = gray[z[j]]
        bits |= (b0 << (2 * j)) | (b1 << (2 * j + 1))
    nr16.append(bits)
assert len(set(nr16)) == 256
wd = {}
for x in nr16:
    wd[bin(x).count("1")] = wd.get(bin(x).count("1"), 0) + 1
assert wd == {0: 1, 6: 112, 8: 30, 10: 112, 16: 1}, wd
dmin16 = min(bin(a ^ b).count("1") for i, a in enumerate(nr16) for b in nr16[i + 1:])
assert dmin16 == 6
code = sorted({c & ((1 << 14) - 1) for c in nr16 if not (c >> 15) & 1})   # shorten at 15, puncture 14
assert len(code) == 128
dmin = min(bin(a ^ b).count("1") for i, a in enumerate(code) for b in code[i + 1:])
assert dmin == 5
n, N, M = 14, 1 << 14, 128
cnt, sums = [0] * M, [[0] * n for _ in range(M)]
for x in range(N):
    m = min(range(M), key=lambda t: (bin(x ^ code[t]).count("1"), t))   # nearest word, smallest index
    cnt[m] += 1
    for j in range(n):
        sums[m][j] += -1 if (x >> j) & 1 else 1
B = sum(Fr(sum(v * v for v in sums[m]), N * cnt[m]) for m in range(M))
print("(16,256,6) weight distribution", wd, "; punctured-shortened code (14,128,5)")
print(f"B(Q_lex) = {B.numerator}/{B.denominator} = {float(B):.10f}")
assert B > 7
k = 7
rho = Fr(13, 100)
lhs = B
rhs = k * (1 + rho * rho / (6 * (1 - rho * rho)))
print(f"window check at rho = 13/100: B - 7(1 + rho^2/(6(1-rho^2))) = {float(lhs - rhs):.3e} > 0")
assert lhs > rhs     # the bracket is increasing in rho, so the whole interval 0 < rho <= 13/100 follows
print("CERTIFIED: I(Q(X);Y) > 7(1 - h2(p)) for every p with 0 < 1 - 2p <= 13/100")
