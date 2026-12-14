"""Term-by-term Arb check, for s = 1..8000, of the bounds (12) of Lemma 2, of
|d_s - q_s| <= c_s/(24s) + c_s/(85s^3), and of the second-order envelope of
e_s/c_s used for the tail in independent_certify_arb.py.  (A consistency check;
the envelopes themselves are proved analytically.)"""
import json, sys
from flint import arb, ctx, fmpq
ctx.prec=256
E=arb.const_e(); PI=arb.pi(); GAM=arb.const_euler(); c=1/(2*PI*E).sqrt()
N=8000
H=arb(0); lf=arb(0); q=1/(2*E).sqrt(); worst=[]
K2=arb(1)/72-arb(1)/128
for s in range(1,N+1):
    if s>=2: H+=arb(1)/(s-1)
    lf+=arb(s).log(); q=q*fmpq(2*s-1,2*s)
    d=(s*H-(1+GAM)*s-lf).exp()
    cs=c/arb(s).sqrt()
    t=(d-q)/cs
    lo=-arb(1)/(24*s)+K2/s**2-(arb(1)/1296+arb(1)/180)/s**3
    hi=-arb(1)/(24*s)+K2/s**2+(arb(1)/90+arb(1)/2880+arb(1)/3000)/s**3
    assert lo<t and t<hi, s
    # also check Lemma 2 bounds (12)
    ld=(d/cs).log(); lq=(q/cs).log()
    assert -arb(1)/(6*s)<=ld and ld<=-arb(1)/(6*s)+arb(1)/(90*s**3), ('d',s)
    assert -arb(1)/(8*s)-arb(1)/(2880*s**3)<=lq and lq<=-arb(1)/(8*s)+arb(1)/(180*s**3), ('q',s)
    assert abs(d-q) <= cs/(24*s)+cs/(85*s**3)
print("e_s/c_s bounds and Lemma 2 bounds hold for s=1..%d"%N)
