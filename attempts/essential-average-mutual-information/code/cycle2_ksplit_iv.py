"""Rigorous mpmath-iv enclosures: D2=R2-R3>0, D1=R1-R3>0 on
P in [31/1000,47/100], q2 in [0,9P/100], e in [0,1-P], m=1-P-e, n=1-q2.
D2 = A/6 + 2G(P+m/2,(1+q2)/2)/3 - G(P+m/3,(1+2q2)/3)
D1 = 2A/3 + W(P+m)/3 - G(P+m/3,(1+2q2)/3), W(s)=G(s,1)
A = S^2/3-(2b/3)mB(n,m), S=n-m, b=5907/10000.
Main m>=1/50: centered form D(mid)+grad(box).(box-mid), adaptive subdivision.
Boxes (P,q2,m) clipped to superset of feasible: q2<=9P_hi/100, m<=1-P_lo.
Tail m in [0,1/50]: naive iv + h=mB(n,m) in [0,m_hi(-log m_hi+m_hi)].
"""
from mpmath import iv
from fractions import Fraction as Fr
import sys, time
iv.dps = 30
b = iv.mpf(5907)/10000

def IV(fr):  # exact rational -> iv enclosure
    return iv.mpf(fr.numerator)/iv.mpf(fr.denominator)
def IVbox(lo, hi):
    return iv.mpf([IV(lo).a, IV(hi).b])

def Biv(x, r): return x*iv.log(x/r)-x+r
def Giv(s, r):
    a = (1-b)/2+b*s
    return a*Biv(r, s)+(1-a)*Biv(1-r, 1-s)-(r-s)**2
def Gsiv(s, r):
    a = (1-b)/2+b*s
    return b*Biv(r, s)-b*Biv(1-r, 1-s)+a*(1-r/s)+(1-a)*((1-r)/(1-s)-1)+2*(r-s)
def Griv(s, r):
    a = (1-b)/2+b*s
    return a*iv.log(r/s)-(1-a)*iv.log((1-r)/(1-s))-2*(r-s)
def Wiv(s):  # G(s,1)
    a = (1-b)/2+b*s
    return a*(-iv.log(s)-1+s)+(1-a)*(1-s)-(1-s)**2
def Wpiv(s):
    a = (1-b)/2+b*s
    return b*(-iv.log(s)-1+s)+a*(1-1/s)-b*(1-s)-(1-a)+2*(1-s)

def D_and_grad(kind, P, q2, m):
    n = 1-q2; S = n-m; L = iv.log(n/m)
    A = S*S/3-(2*b/3)*m*Biv(n, m)
    Am = -(2*(1-2*b)/3)*S-(2*b/3)*n*L
    An = 2*S/3-(2*b/3)*m*L
    s3 = P+m/3; r3 = (1+2*q2)/3
    if kind == 2:
        s2 = P+m/2; r2 = (1+q2)/2
        D = A/6+2*Giv(s2, r2)/3-Giv(s3, r3)
        gP = 2*Gsiv(s2, r2)/3-Gsiv(s3, r3)
        gq = -An/6+Griv(s2, r2)/3-2*Griv(s3, r3)/3
        gm = Am/6+Gsiv(s2, r2)/3-Gsiv(s3, r3)/3
    else:
        s = P+m
        D = 2*A/3+Wiv(s)/3-Giv(s3, r3)
        gP = Wpiv(s)/3-Gsiv(s3, r3)
        gq = -2*An/3-2*Griv(s3, r3)/3
        gm = 2*Am/3+Wpiv(s)/3-Gsiv(s3, r3)/3
    return D, (gP, gq, gm)

def clip(box):
    (plo, phi), (qlo, qhi), (mlo, mhi) = box
    qhi = min(qhi, Fr(9, 100)*phi)
    mhi = min(mhi, 1-plo)
    if qlo > qhi or mlo > mhi: return None
    return ((plo, phi), (qlo, qhi), (mlo, mhi))

def centered_lower(kind, box):
    mids = [(lo+hi)/2 for lo, hi in box]
    Dmid, _ = D_and_grad(kind, *[IV(x) for x in mids])
    _, grad = D_and_grad(kind, *[IVbox(lo, hi) for lo, hi in box])
    tot = Dmid
    contribs = []
    for (lo, hi), mid, g in zip(box, mids, grad):
        d = IVbox(lo-mid, hi-mid)
        tot = tot+g*d
        contribs.append(float(abs(g.b-g.a))*float(hi-lo) if False else
                        max(abs(float(g.a)), abs(float(g.b)))*float(hi-lo))
    return tot, contribs

def run_main(kind, budget=200000):
    init = ((Fr(31,1000), Fr(47,100)), (Fr(0), Fr(423,10000)), (Fr(1,50), Fr(969,1000)))
    stack = [(init, 0)]; certified = 0; min_lower = None; maxdepth = 0; t0 = time.time()
    while stack:
        box, depth = stack.pop()
        box = clip(box)
        if box is None: continue
        val, contribs = centered_lower(kind, box)
        if val.a > 0:
            certified += 1
            if min_lower is None or val.a < min_lower: min_lower = val.a
            maxdepth = max(maxdepth, depth)
            continue
        if certified+len(stack) > budget:
            print(f"D{kind} main BUDGET EXCEEDED certified={certified} stack={len(stack)}")
            return False
        k = max(range(3), key=lambda i: contribs[i])
        lo, hi = box[k]; mid = (lo+hi)/2
        for part in [(lo, mid), (mid, hi)]:
            nb = list(box); nb[k] = part; stack.append((tuple(nb), depth+1))
    print(f"D{kind} main m>=1/50: certified boxes={certified} maxdepth={maxdepth} "
          f"min box lower={min_lower} time={time.time()-t0:.1f}s")
    return True

def tail_lower(kind, box):
    (plo, phi), (qlo, qhi), (mlo, mhi) = box
    P = IVbox(plo, phi); q2 = IVbox(qlo, qhi); m = IVbox(mlo, mhi)
    n = 1-q2; S = n-m
    # h=mB(n,m) <= m(-log m+m) increasing on (0,1/50]; h>=0
    mh = IV(mhi)
    h_hi = mh*(-iv.log(mh)+mh)
    A_lo = S.a**2/3-(2*b/3)*h_hi  # S>0 on tail; iv arithmetic outward
    s3 = P+m/3; r3 = (1+2*q2)/3
    if kind == 2:
        s2 = P+m/2; r2 = (1+q2)/2
        return A_lo/6+2*Giv(s2, r2).a/3-Giv(s3, r3).b
    else:
        return 2*A_lo/3+Wiv(P+m).a/3-Giv(s3, r3).b

def run_tail(kind, budget=200000):
    init = ((Fr(31,1000), Fr(47,100)), (Fr(0), Fr(423,10000)), (Fr(0), Fr(1,50)))
    stack = [(init, 0)]; certified = 0; min_lower = None; maxdepth = 0; t0 = time.time()
    while stack:
        box, depth = stack.pop()
        box = clip(box)
        if box is None: continue
        val = tail_lower(kind, box).a
        if val > 0:
            certified += 1
            if min_lower is None or val < min_lower: min_lower = val
            maxdepth = max(maxdepth, depth)
            continue
        if certified+len(stack) > budget:
            print(f"D{kind} tail BUDGET EXCEEDED certified={certified} stack={len(stack)}")
            return False
        # split widest scaled dim
        widths = [float(hi-lo) for lo, hi in box]
        k = max(range(3), key=lambda i: widths[i])
        lo, hi = box[k]; mid = (lo+hi)/2
        for part in [(lo, mid), (mid, hi)]:
            nb = list(box); nb[k] = part; stack.append((tuple(nb), depth+1))
    print(f"D{kind} tail m<1/50: certified boxes={certified} maxdepth={maxdepth} "
          f"min box lower={min_lower} time={time.time()-t0:.1f}s")
    return True

if __name__ == "__main__":
    # point enclosures at corner P=31/1000,q2=279/100000,e=0 (m=969/1000)
    P = IV(Fr(31,1000)); q2 = IV(Fr(279,100000)); m = IV(Fr(969,1000))
    for kind in [2, 1]:
        D, g = D_and_grad(kind, P, q2, m)
        print(f"D{kind} corner iv", D, "grad iv", g)
    kinds = [int(x) for x in sys.argv[1:]] or [2, 1]
    for kind in kinds:
        run_main(kind); run_tail(kind)
