"""Heuristic (NOT a proof): 'random block' model for tau_t, the number of
blocks b3 meeting an ordered 8-pair (b1,b2) in 8 points each with common
part t.  Model: the other blocks behave like uniform 16-sets conditioned on
meeting b1, b2 and b1+b2 in an even number <= 8 of points (the only
constraints visible at the pair level).  Also the exact 5-design counts
of blocks meeting b1 in 8 (2310) are used as a calibration check."""
from math import comb as C
from fractions import Fraction as F
A = 249849; E = 2310*A
base = 7569175455000
ok = set(range(0, 9, 2))
tot = 0; good = 0; pat = {}
for p in range(9):
    for u in range(9):
        for v in range(9):
            o = 16-p-u-v
            if not 0 <= o <= 48: continue
            w = C(8, p)*C(8, u)*C(8, v)*C(48, o)
            tot += w
            if p+u in ok and p+v in ok and u+v in ok:
                good += w; pat[(p, u, v, o)] = w
# calibration: expected number meeting b1 in 8 points under the conditioned model
m8 = sum(w for (p, u, v, o), w in pat.items() if p+u == 8)
print('model blocks meeting b1 in 8:', float(F(A*m8, good)), '(exact value 2310)')
tau = {t: F(A*pat[(t, 8-t, 8-t, t)], good) for t in range(4, 9)}
print('model tau_t:', {t: float(x) for t, x in tau.items()})
ex = tau[6] + 7*tau[7] + 33*tau[8]
print('model (N6+7N7+33N8)/E =', float(ex), ' -> T4 approx', float(base + ex*E))
print('proved interval (N6+7N7+33N8)/E in [104.571, 506.691]')
