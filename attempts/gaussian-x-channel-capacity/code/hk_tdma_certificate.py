"""Rigorous (directed-margin Decimal) branch-and-bound certificate:
   G*(x,y) <= ln(1+2P) - 2P*lam  on [0,X]^2 minus the two near-TDMA boxes,
   and dG*/dy < 0 on the near-TDMA box [17,23]x[0,1] (symmetric box by x<->y symmetry).
   alpha=1/2, P=10: a=1/4, lam=1/21, m=a/lam=21/4."""
from decimal import Decimal as D, getcontext
import sys
getcontext().prec=40
EPS=D('1e-30')     # absolute safety margin per transcendental evaluation (ln is correctly rounded, err<=0.5ulp~1e-39)
a=D(1)/D(4); P=D(10); lam=D(1)/(1+2*P); m=a/lam
T=(1+2*P).ln()-2*P*lam
def phi_up(s):   # phi(s) upper bound, phi increasing
    return (s.ln()+EPS) if s>=m else (m.ln()+EPS-1+s/m+EPS)
def ln_lo(s): return s.ln()-EPS
def G_up(x0,x1,y0,y1):
    return (phi_up(1+x1+a*y1)-ln_lo(1+a*y0)+phi_up(1+y1+a*x1)-ln_lo(1+a*x0)-lam*(x0+y0))
def dGy_up(x0,x1,y0,y1):
    return a/max(1+x0+a*y0,m) - a/(1+a*y1) + 1/max(1+y0+a*x0,m) - lam + EPS
def inside(b,box):
    return b[0]>=box[0] and b[1]<=box[1] and b[2]>=box[2] and b[3]<=box[3]
X=D(150)
E1=(D(17),D(23),D(0),D(1)); E2=(D(0),D(1),D(17),D(23))
stack=[(D(0),X,D(0),X)]; nbox=0; worst=None; maxdepth=0
while stack:
    b=stack.pop()
    if inside(b,E1) or inside(b,E2): continue
    nbox+=1
    u=G_up(*b)
    if u<T:
        gap=T-u
        if worst is None or gap<worst[0]: worst=(gap,b)
        continue
    x0,x1,y0,y1=b
    if x1-x0<D('1e-6') and y1-y0<D('1e-6'):
        print("FAIL",b,u-T); sys.exit(1)
    if x1-x0>=y1-y0:
        xm=(x0+x1)/2; stack+= [(x0,xm,y0,y1),(xm,x1,y0,y1)]
    else:
        ym=(y0+y1)/2; stack+= [(x0,x1,y0,ym),(x0,x1,ym,y1)]
print("boxes",nbox,"min slack outside exclusion",worst[0],"at",[float(t) for t in worst[1]])
# derivative check on E1 (subdivide)
def dcheck(b,depth=0):
    u=dGy_up(*b)
    if u<0: return 1
    if depth>30: raise SystemExit("deriv FAIL %s"%(b,))
    x0,x1,y0,y1=b; xm=(x0+x1)/2; ym=(y0+y1)/2
    return sum(dcheck(c,depth+1) for c in [(x0,xm,y0,ym),(xm,x1,y0,ym),(x0,xm,ym,y1),(xm,x1,ym,y1)])
print("deriv boxes",dcheck(E1),"max dG/dy bound on E1 (coarse)",dGy_up(*E1))
print("T* =",T)
