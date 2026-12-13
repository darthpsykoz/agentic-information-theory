"""Centered iv enclosure h(s)=H(s,181/500) <= -0.00219 on [0.45,0.647], N=20.
Reproduces cycle2_signs_attempt.md section 2 claim (variant not archived)."""
from mpmath import iv
iv.dps = 40
b = iv.mpf(5907)/10000
r0 = iv.mpf(181)/500
def Gsr(s, r):
    a = (1-b)/2 + b*s
    return b*iv.log(r*(1-r)/(s*(1-s))) - a/s - (1-a)/(1-s) + 2
def Gss(s, r):
    return -b*r/s - b*(1-r)/(1-s) + 2*(2*b-1) + (1-b)/2*(r*(1-2*s)+s*s)/(s*s*(1-s)**2)
def Hfun(s, r):
    sig = r+s
    return (b*sig+(1-b)/2)*iv.log(r/s) + (b*sig-(1+3*b)/2)*iv.log((1-r)/(1-s)) \
        + 4*b*(s-r) + (1-b)/2*((1-r)/(1-s)-r/s)
def Hp(s):
    return Gss(s, r0) + Gsr(s, r0)
for N in (20, 50):
    mx = None
    lo0 = iv.mpf(45)/100; hi0 = iv.mpf(647)/1000
    for i in range(N):
        lo = lo0 + (hi0-lo0)*i/N; hi = lo0 + (hi0-lo0)*(i+1)/N; mid = (lo+hi)/2
        v = Hfun(iv.mpf([mid.a, mid.b]), r0) + Hp(iv.mpf([lo.a, hi.b]))*iv.mpf([(lo-mid).a, (hi-mid).b])
        if mx is None or v.b > mx: mx = v.b
    print("h centered max upper [.45,.647] N", N, mx)
