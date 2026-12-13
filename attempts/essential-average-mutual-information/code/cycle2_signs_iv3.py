"""Interval AD (dual numbers over mpmath iv) for h''(s), h(s)=H(s,181/500)."""
from mpmath import iv
iv.dps=40
class D:
    def __init__(self,v,d): self.v=v; self.d=d
    def __add__(self,o):
        o=o if isinstance(o,D) else D(iv.mpf(o),iv.mpf(0)); return D(self.v+o.v,self.d+o.d)
    __radd__=__add__
    def __sub__(self,o):
        o=o if isinstance(o,D) else D(iv.mpf(o),iv.mpf(0)); return D(self.v-o.v,self.d-o.d)
    def __rsub__(self,o): return D(iv.mpf(o),iv.mpf(0))-self
    def __mul__(self,o):
        o=o if isinstance(o,D) else D(iv.mpf(o),iv.mpf(0)); return D(self.v*o.v,self.d*o.v+self.v*o.d)
    __rmul__=__mul__
    def __truediv__(self,o):
        o=o if isinstance(o,D) else D(iv.mpf(o),iv.mpf(0)); return D(self.v/o.v,(self.d*o.v-self.v*o.d)/(o.v*o.v))
    def __rtruediv__(self,o): return D(iv.mpf(o),iv.mpf(0))/self
    def __neg__(self): return D(-self.v,-self.d)
def dlog(x): return D(iv.log(x.v),x.d/x.v)
b=iv.mpf(5907)/10000
r0=iv.mpf(181)/500
def Hp(s):
    bb=D(b,iv.mpf(0)); rr=D(r0,iv.mpf(0))
    a=(1-bb)/2+bb*s
    Gsr=bb*dlog(rr*(1-rr)/(s*(1-s)))-a/s-(1-a)/(1-s)+2
    Gss=-bb*rr/s-bb*(1-rr)/(1-s)+2*(2*bb-1)+(1-bb)/2*(rr*(1-2*s)+s*s)/(s*s*(1-s)*(1-s))
    return Gss+Gsr
# h' at .362 point, h'' enclosure on [.362,X] subdivision (AD over interval s)
pt=Hp(D(iv.mpf(362)/1000,iv.mpf(1)))
print("h'(.362)",pt.v,"h''(.362)",pt.d)
for X in ['0.4','0.45','0.5','0.55']:
    N=50; mx=None; lo0=iv.mpf(362)/1000; hi0=iv.mpf(X)
    for i in range(N):
        lo=lo0+(hi0-lo0)*i/N; hi=lo0+(hi0-lo0)*(i+1)/N
        v=Hp(D(iv.mpf([lo.a,hi.b]),iv.mpf(1))).d
        if mx is None or v.b>mx: mx=v.b
    print("h'' max upper [.362,",X,"]",mx)
# also h' centered enclosure on [.362,.55]: h'(mid)+h''([lo,hi])*(interval-mid)
N=50; mx=None; lo0=iv.mpf(362)/1000; hi0=iv.mpf(55)/100
for i in range(N):
    lo=lo0+(hi0-lo0)*i/N; hi=lo0+(hi0-lo0)*(i+1)/N; mid=(lo+hi)/2
    v=Hp(D(iv.mpf([mid.a,mid.b]),iv.mpf(1))).v + Hp(D(iv.mpf([lo.a,hi.b]),iv.mpf(1))).d*iv.mpf([(lo-mid).a,(hi-mid).b])
    if mx is None or v.b>mx: mx=v.b
print("h' centered max upper [.362,.55]",mx)
