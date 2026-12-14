# Independent float re-implementation (from the paper text, not the drafter's code) of the
# Appendix A box bounds, with 1e-12 conservative padding on every elementary value.
from math import pi, exp, log, sin, cos, sqrt
E=1e-12
up=lambda x: x+E*(1+abs(x)); dn=lambda x: x-E*(1+abs(x))
def bonus_min(v1,v2):
    if v2<=3: return dn((v2-3)**2/(32*(v2+1)))
    if v1>=3: return dn((v1-3)**2/(32*(v1+1)))
    return 0.0
def kappa_lo(al):
    k0=pi**2/8
    if al<=1: return dn(k0)
    return dn(min(k0, -log(sin(pi*(al-1)/2))/al**2))
def IIIa(v1,v2):
    al=up(4/(v1+1)); vs=dn(16*v2/(v2+1)**2)
    p=up(exp(-kappa_lo(al)*vs))
    d1=dn(1-12*p)
    e=vs-al*al
    d2=dn(1-(up(exp(-pi**2/2*e)) if e>0 else 1.0)-12*p)
    if p<2**-1.5:
        qs=1-2*p**(2/3)
        g=dn(1-up(qs**3)-12*p)
    else:
        g=1-12*2**-1.5
    dlo=min(d1,d2,g,0.0)
    fac=(v2+1)/(96*pi) if dlo<0 else (v1+1)/(96*pi)
    return bonus_min(v1,v2)+fac*dlo, min(d1,d2,g)>0
def IIIb_k2(v1,v2,nr):
    al=up(4/(v1+1)); vs_lo=dn(16*v2/(v2+1)**2); vs_hi=up(16*v1/(v1+1)**2)
    b=bonus_min(v1,v2); flo=(v1+1)/(96*pi); fhi=(v2+1)/(96*pi)
    rmin=max(0.0,vs_lo-2*al*al); rmax=vs_hi-2
    cuts=[rmin]+[c for c in (0.25,1.0) if rmin<c<rmax]+[rmax]
    worst=1e9
    for k in range(len(cuts)-1):
        a,bb=cuts[k],cuts[k+1]
        for i in range(nr):
            r1=a+(bb-a)*i/nr; r2=a+(bb-a)*(i+1)/nr
            wb2lo=(vs_lo-r2)/2; wb2hi=(vs_hi-r1)/2
            if wb2lo>al*al or wb2hi<1: continue
            wblo=sqrt(max(wb2lo,1.0)); wbhi=sqrt(min(wb2hi,al*al))
            P=up(sin(pi*(wbhi-1)/2)**2*exp(-pi**2*r1/8))
            if r2<=0.25: T=dn(cos(pi*(al-1))**2*cos(pi*sqrt(r2)))
            elif r2<=1: T=dn(cos(pi*(wblo-1))**2*cos(pi*sqrt(r2)))
            else: T=dn(-cos(pi*(wblo-1))**2)
            D=1+T-12*P
            M=b+(fhi if D<0 else flo)*D
            worst=min(worst,M)
    return worst
def grid(a,b,n): return [(a+(b-a)*i/n,a+(b-a)*(i+1)/n) for i in range(n)]
for nb in (400,1000):
    L=min(IIIa(*x)[0] for x in grid(2.22,2.986,nb)); R=min(IIIa(*x)[0] for x in grid(3.014,4.74,nb))
    W=all(IIIa(*x)[1] for x in grid(2.986,3.014,28))
    print(f'IIIa nb={nb}: left {L:.6e} right {R:.6e} window-positive {W}')
for nv,nr in ((240,100),(60,120),(400,200)):
    print(f'IIIb k=2 grid {nv}x{nr}: min M {min(IIIb_k2(a,b,nr) for a,b in grid(2.1,2.22,nv)):.6e}')
print('delta',20/4096**2)
