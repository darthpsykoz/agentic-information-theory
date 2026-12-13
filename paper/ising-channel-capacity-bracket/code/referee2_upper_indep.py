# Referee-2 independent check of Lemma 1 certificate. Trusted base: Fraction + Decimal.ln (correctly rounded).
# Kernel: Q(y|c) from L array (index 2c+y, c big-endian oldest first), rationalized as in App. A
# (smaller prob = its binary64 value exactly, larger = 1 - it). Potentials via own value-iteration.
import sys, numpy as np
from fractions import Fraction
from decimal import Decimal, getcontext
getcontext().prec = 70
LN2 = Decimal(2).ln()
MARG = Fraction(1, 10**55)
def neglog2_up(q):  # q Fraction with binary denominator
    d = Decimal(q.numerator) / Decimal(q.denominator)   # rel err 1e-70
    v = -(d.ln()) / LN2
    return Fraction(v) + MARG
m = int(sys.argv[1]); L = np.load(sys.argv[2])
nC = 2**m
P = np.exp2(-L.reshape(nC, 2)); P /= P.sum(1, keepdims=True)
Lup = [None]*(2*nC); Lf = np.zeros(2*nC)
for c in range(nC):
    a, b = P[c]
    if a <= b: q0 = Fraction(float(a))
    else: q0 = 1 - Fraction(float(b))
    for y, q in ((0, q0), (1, 1 - q0)):
        assert 0 < q < 1
        Lup[2*c+y] = neglog2_up(q); Lf[2*c+y] = -np.log2(float(q))
E = 2**(m+2); nV = 2**(m+1)
Rup = [None]*E; Rf = np.zeros(E)
for w in range(E):
    bits = [(w >> (m+1-j)) & 1 for j in range(m+2)]
    outs = [0]; f = 0
    for t in range(m+1):
        if bits[t] == bits[t+1]: outs = [2*o + bits[t] for o in outs]
        else: f += 1; outs = [2*o + z for o in outs for z in (0, 1)]
    fl = int(bits[m] != bits[m+1])
    Rup[w] = sum(Lup[o] for o in outs) / 2**f - fl
    Rf[w] = sum(Lf[o] for o in outs) / 2**f - fl
src = np.arange(E) >> 1; dst = np.arange(E) & (nV-1)
# potential by Bellman-Ford longest paths with weights R - lam, lam found by bisection on "no positive cycle"
def bf(lam):
    phi = np.zeros(nV)
    for it in range(nV + 2):
        nphi = phi.copy(); np.maximum.at(nphi, dst, phi[src] + Rf - lam)
        if np.array_equal(nphi, phi): return phi
        phi = nphi
    return None
lo, hi = float(Rf.min()), float(Rf.max())
while hi - lo > 2e-12:
    mid = (lo + hi) / 2
    if bf(mid) is None: lo = mid
    else: hi = mid
lam = hi; phi = bf(hi + 1e-11)
phiF = [Fraction(float(x)) for x in phi]
rb = max(Rup[w] + phiF[src[w]] - phiF[dst[w]] for w in range(E))
up = (rb.numerator * 10**12 + rb.denominator - 1) // rb.denominator
print(f"m={m}: float est {lam:.13f}  certified rho_bar <= {up}e-12")
