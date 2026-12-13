"""Brute-force check of beta_Sato(HK-GS) = min(T1, beta*) (Costa-Nair-Ng ITA 2017, Thm 5).
HK-GS support = concave envelope over (q1,q2) of the single-phase superposition support s(beta;q1,q2)
(Nair-Zhao 2026, eq. (4)).  The Sato point is the beta-optimiser iff
s(q) - <grad f(P), q - P> <= f(P) for all q >= 0, where f = Sato value as a function of powers."""
import numpy as np
from zic_slice_and_window import corner_quantities

def s_sup(beta, q1, q2, g, nal=201):
    al = np.linspace(0, 1, nal)[:, None, None]
    p = al*q1; c = q1 - p
    r1 = 0.5*np.log1p(q1); r2 = 0.5*np.log1p(q2/(1+g*p))
    sm = 0.5*np.log1p(p) + 0.5*np.log1p((q2+g*c)/(1+g*p))
    # beta>=1: optimum vertex has R2 = min(r2, sm) and R1 = min(r1, sm - R2)
    R2 = np.minimum(r2, sm); R1 = np.minimum(r1, sm-R2)
    v1 = R1 + beta*R2
    R1b = np.minimum(r1, sm); R2b = np.minimum(r2, sm-R1b)
    v2 = R1b + beta*R2b
    return np.max(np.maximum(v1, v2), axis=0)

def sato_ok(beta, P1, P2, g):
    f = lambda q1, q2: 0.5*np.log1p(q1) + 0.5*beta*np.log1p(q2/(1+g*q1))
    h = 1e-6
    d1 = (f(P1+h, P2)-f(P1-h, P2))/(2*h); d2 = (f(P1, P2+h)-f(P1, P2-h))/(2*h)
    q1 = np.concatenate([np.linspace(0, 3*P1, 121), np.linspace(3*P1, 60*P1+60, 60)])
    q2 = np.concatenate([np.linspace(0, 3*P2, 121), np.linspace(3*P2, 60*P2+60, 60)])
    Q1, Q2 = np.meshgrid(q1, q2, indexing='ij')
    lhs = s_sup(beta, Q1, Q2, g) - d1*(Q1-P1) - d2*(Q2-P2)
    return lhs.max() <= f(P1, P2) + 1e-9

for P1, P2, g in [(1,1,0.5),(2,2,0.5),(10,1,0.3),(1,4,0.8),(3,0.5,0.6)]:
    lo, hi = 1.0, 20.0
    for _ in range(40):
        mid = 0.5*(lo+hi)
        if sato_ok(mid, P1, P2, g): lo = mid
        else: hi = mid
    q = corner_quantities(P1, P2, g)
    print(P1, P2, g, 'brute-force bSato(HK-GS) ~ %.4f' % lo, ' formula min(T1,b*) = %.4f' % q['bsatoHK'],
          ' (T1=%.4f, b*=%.4f, k=%.4f)' % (q['T1'], q['bstar'], q['k']))
