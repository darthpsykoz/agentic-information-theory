from mpmath import iv
iv.dps=40
b=iv.mpf(5907)/10000; delta=iv.mpf(9)/20000
r0=iv.mpf(181)/500
def Gsr(s,r):
    a=(1-b)/2+b*s
    return b*iv.log(r*(1-r)/(s*(1-s)))-a/s-(1-a)/(1-s)+2
def Gss(s,r):
    return -b*r/s-b*(1-r)/(1-s)+2*(2*b-1)+(1-b)/2*(r*(1-2*s)+s*s)/(s*s*(1-s)**2)
def Hfun(s,r):
    sig=r+s
    return (b*sig+(1-b)/2)*iv.log(r/s)+(b*sig-(1+3*b)/2)*iv.log((1-r)/(1-s))+4*b*(s-r)+(1-b)/2*((1-r)/(1-s)-r/s)
def Hp(s): return Gss(s,r0)+Gsr(s,r0)
# h' upper bound on [.362, X] subdivision
for X in ['0.45','0.5','0.55','0.58','0.6']:
    N=50; mx=None
    lo0=iv.mpf(362)/1000; hi0=iv.mpf(X)
    for i in range(N):
        lo=lo0+(hi0-lo0)*i/N; hi=lo0+(hi0-lo0)*(i+1)/N
        v=Hp(iv.mpf([lo.a,hi.b]))
        if mx is None or v.b>mx: mx=v.b
    print("h' max upper [.362,",X,"]",mx)
for X in ['0.45','0.5','0.55','0.6','0.647']:
    print("h(",X,") iv",Hfun(iv.mpf(X),r0))
# centered h on [.55,.647]
for N in [20,50]:
    mx=None; lo0=iv.mpf(55)/100; hi0=iv.mpf(647)/1000
    for i in range(N):
        lo=lo0+(hi0-lo0)*i/N; hi=lo0+(hi0-lo0)*(i+1)/N; mid=(lo+hi)/2
        v=Hfun(iv.mpf([mid.a,mid.b]),r0)+Hp(iv.mpf([lo.a,hi.b]))*iv.mpf([(lo-mid).a,(hi-mid).b])
        if mx is None or v.b>mx: mx=v.b
    print("h centered max [.55,.647] N",N,mx)
