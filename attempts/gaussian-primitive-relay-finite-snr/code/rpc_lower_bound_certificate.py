"""Rigorous lower bound on the Gaussian-inputs-with-randomized-power-control rate
(El Gamal-Gohari-Nair, on-off special case) at S12 = S13 = 1, C0 = 1/2 bit.

Scheme (Cover-El Gamal Thm 7 with U = Q, Q decoded by relay and destination):
  Q ~ Bern(p) (on/off pattern carries message part 1), X | Q=1 ~ N(0, P/p), X | Q=0 = 0.
  Relay decodes Q^n (rate < I(Q;Yr)), compresses Yr given Q with V = Yr + W, W ~ N(0, s2),
  only in on-slots (V = const in off-slots).  Destination decodes Q^n (rate < I(Q;Y1)), then
  CF given Q^n:
     R2 <= p * I(X;Y1,V|Q=1),   R2 <= p * [I(X;Y1|Q=1) - I(Yr;V|X,Y1,Q=1)] + C0.
  R = I(Q;Y1) + min(...)  (I(Q;Yr) = I(Q;Y1) since S12 = S13).
I(Q;Y1) is lower-bounded by data processing: I(Q; bin(|Y1|)) with explicit bins, all in
rigorous interval arithmetic (ivdec.py).
"""
from decimal import Decimal as D
from ivdec import I, ln, sqrt, erf_iv, imin

LN2 = ln(I(2))
c0 = I(D(1) / 2) * LN2  # nats
p = I(D("0.8515"))
P = 1 / p          # on-power (total average power 1, unit noise variances)
s2 = I(D("1.2252"))

A = I(D(1) / 2) * ln(1 + P + P / (1 + s2))           # I(X;Y1,V|on)
B = I(D(1) / 2) * ln(1 + P) - I(D(1) / 2) * ln(1 + 1 / s2)  # I(X;Y1|on) - I(Yr;V|X,Y1,on)

# I(Q; bin(|Y1|)):  Y1|off ~ N(0,1), Y1|on ~ N(0,1+P)
edges = [D(k) / 40 for k in range(0, 40 * 14 + 1)]  # 0..14 step 0.025
def binprobs(v):
    sv = sqrt(2 * v)
    cdf = [erf_iv(I(e) / sv) for e in edges]
    probs = [cdf[k + 1] - cdf[k] for k in range(len(edges) - 1)]
    probs.append(1 - cdf[-1])
    return probs
P0 = binprobs(I(1))
P1 = binprobs(1 + P)
MI = I(0)
for a0, a1 in zip(P0, P1):
    a0 = I(max(a0.lo, D(0)), a0.hi); a1 = I(max(a1.lo, D(0)), a1.hi)
    if a0.lo <= 0 or a1.lo <= 0:
        raise SystemExit("nonpositive bin probability; shrink range")
    m = (1 - p) * a0 + p * a1
    MI = MI + (1 - p) * a0 * ln(a0 / m) + p * a1 * ln(a1 / m)
R = MI + imin(p * A, c0 + p * B)
R_bits = R / LN2
# R_CF = C(S13 + S12 (S13+1) S23 / (S12 + (S13+1)(S23+1))) = C(1 + 2/5) at S12=S13=S23=1
Rcf = I(D(1) / 2) * ln(1 + 1 + I(2) / I(5)) / LN2
print("I(Q;bin|Y1|) nats  :", MI)
print("p*A, c0+p*B (nats) :", p * A, c0 + p * B)
print("RPC rate (bits)    :", R_bits)
print("R_CF (bits)        :", Rcf)
assert R_bits.gt(Rcf)
print("CERTIFIED: R_RPC >= %.6f > R_CF <= %.6f bits; margin >= %.3e bits" % (R_bits.lo, Rcf.hi, R_bits.lo - Rcf.hi))
