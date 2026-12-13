import math, numpy as np
from mpmath import iv, mp
mp.dps=40
def dF_iv(P): # P iv
    L1=-iv.log(1-P); L2=iv.log(1+2*P)
    A=iv.mpf(5363)/20000-iv.mpf(1969)*P/15000
    Bc=iv.mpf(2677)/20000+iv.mpf(1969)*P/15000
    return A/(1-P)-2*Bc/(1+2*P)-iv.mpf(1969)/15000*(L1+L2)
def ddF_iv(P):
    return iv.mpf(8213)/(60000*(1-P)**2)+iv.mpf(4093)/(15000*(1+2*P)**2)-iv.mpf(1969)/15000*(1/(1-P)+2/(1+2*P))
# verify ddF vs FD of dF
def dF(P):
    return (5363/20000-1969*P/15000)/(1-P)-2*(2677/20000+1969*P/15000)/(1+2*P)-1969/15000*(-math.log(1-P)+math.log(1+2*P))
for P in [0.05,0.19,0.4]:
    print(P,'ddF iv mid',float(ddF_iv(iv.mpf(P)).mid),'FD',(dF(P+1e-6)-dF(P-1e-6))/2e-6)
for N in [10,20,50,100,200]:
    worst=9; arg=None; uncert=0
    for i in range(N):
        u=0.031+(0.47-0.031)*i/N; v=0.031+(0.47-0.031)*(i+1)/N; mid=(u+v)/2
        # centered: dF(mid point iv) + ddF([u,v]) * ([u,v]-mid)
        val=dF_iv(iv.mpf(mid))+ddF_iv(iv.mpf([u,v]))*iv.mpf([u-mid,v-mid])
        lo=float(val.a)
        if lo<worst: worst,arg=lo,(u,v)
        if lo<=0: uncert+=1
    print(f'dFsym centered iv N={N} worst lower {worst:.6e} at {arg} uncertified {uncert}')
# Fsym(0.031) iv point
P=iv.mpf(31)/1000
val=(iv.mpf(5363)/20000-iv.mpf(1969)*P/15000)*(-iv.log(1-P))-(iv.mpf(2677)/20000+iv.mpf(1969)*P/15000)*iv.log(1+2*P)
print('Fsym(0.031) iv',float(val.a),float(val.b))
