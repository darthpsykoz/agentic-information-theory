from math import comb, gcd
def K(r,n,j,x):
    return sum((-1)**i*(r-1)**(j-i)*comb(x,i)*comb(n-x,j-i) for i in range(0,j+1))
def vp(m,p):
    if m==0: return 10**9
    c=0
    while m%p==0: m//=p;c+=1
    return c
def factor(q):
    f={};d=2
    while d*d<=q:
        while q%d==0: f[d]=f.get(d,0)+1;q//=d
        d+=1
    if q>1: f[q]=f.get(q,0)+1
    return f
import sys
qs=[int(a) for a in sys.argv[1].split(',')]
NMAX=int(sys.argv[2])
for q in qs:
    fq=factor(q)
    for n in range(2,NMAX):
        V=1+n*(q-1)
        if pow(q,n,V): continue
        if V%q: continue  # Lloyd
        x=V//q
        res=[]
        okHR=True; okSym=True
        for p,e in fq.items():
            a=vp(V,p); r=p**e
            if a>n-x+1: okHR=False
            g=0
            for j in range(n+1):
                g=gcd(g,comb(n,j)*(r-1)**j-K(r,n,j,x))
            k=vp(g,p)
            res.append((p,a,n-x+1,k))
            if a>k: okSym=False
        print(q,n,x,V,res,"HR" if okHR else "HRfail","SYM" if okSym else "SYMfail")
