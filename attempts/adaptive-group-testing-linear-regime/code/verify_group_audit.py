"""Independent interval audit of the two scheduled converses and finite correction.
Run with python3 -B verify_group_audit.py (Python >=3.10, stdlib only).
"""
from functools import cache, lru_cache
from itertools import product, combinations_with_replacement

if not __debug__:
    raise RuntimeError("assertions required")
S = 10**18


class Box:
    __slots__ = ("l", "h")

    def __init__(self, l, h):
        assert l <= h
        self.l, self.h = l, h

    def __neg__(self):
        return Box(-self.h, -self.l)

    def __add__(self, b):
        b = point(b)
        return Box(self.l+b.l, self.h+b.h)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        if isinstance(b, int):
            return Box(self.l*b, self.h*b) if b >= 0 else -self*(-b)
        vals = (self.l*b.l, self.h*b.l, self.l*b.h, self.h*b.h)
        return Box(min(vals)//S, (max(vals)+S-1)//S)

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = point(b)
        assert b.l > 0
        lo = b.h if self.l >= 0 else b.l
        hi = b.l if self.h >= 0 else b.h
        return Box(self.l*S//lo, (self.h*S+hi-1)//hi)

    def __pow__(self, n):
        assert n >= 0 and self.l >= 0
        if n == 0:
            return point(1)
        f = S**(n-1)
        return Box(self.l**n//f, (self.h**n+f-1)//f)


def point(x):
    if isinstance(x, Box):
        return x
    assert isinstance(x, int)
    return Box(x*S, x*S)


def dec(x):
    # x is a string of digits following the decimal point
    return point(int(x))/10**len(x)


def ln12(a, b):
    """Integer lower sum for 2 atanh((a-b)/(a+b)) through exponent 39."""
    assert b <= a <= 2*b and 18*S < 8*41*3**41
    z, w = a-b, a+b
    # Lower/upper powers at scale S.  Each sum term is divided separately.
    zl, zh = z*S//w, (z*S+w-1)//w
    t, u = 0, 0
    for k in range(1, 41, 2):
        t += (2*zl)//k
        u += (2*zh+k-1)//k
        zl, zh = zl*z*z//(w*w), (zh*z*z+w*w-1)//(w*w)
    return Box(t, u+1)


LN2 = ln12(2, 1)


@lru_cache(65536)
def lg(a):
    assert 0 < a <= S
    k = S.bit_length()-a.bit_length()
    k += (a << k) < S
    return ln12(a << k, S)/LN2 - k


def log2(x):
    return Box(lg(x.l).l, lg(x.h).h)


def slope(x):
    return log2(x)-log2(1-x)


def g(x):
    # Convex and minimized at 1/2. Evaluate only at point endpoints.
    def val(a):
        return 1+Box(a, a)*lg(a)+Box(S-a, S-a)*lg(S-a)
    u, v = val(x.l), val(x.h)
    lo = 0 if 2*x.l <= S <= 2*x.h else min(u.l, v.l)
    return Box(lo, max(u.h, v.h))


def basic(p, t, M, N, r, corner=None, top=False):
    q = 1-p
    u = q/(1+q)
    c = (2-q*q)/(1+q)
    B = c-1+g(q)+t*q
    D = g(u)+t*u+(1-u)*B
    L = B-t-slope(u)
    A = q*q*(D-2*t-slope(q*q))
    x = q*q*(N-D)/(N-D*q*q)
    z = x if corner is None else corner
    checks = [B-t*q, D, M-B, N-D, M-q*(slope(r)+t), L,
              N-(q-u)*L-p*M, N+u*L-M, A+2*u*M, A+M-N,
              -slope(z)-2*t, slope(z)+2*t+N/(q*q)-D,
              g(z)+slope(z)*(x-z)+2*t*x-B]
    if not top:
        checks.append(g(r)+slope(r)*(q-r)+t*q-B)
    return q, u, c, B, D, checks


def pair(p, finite, top=False, corner=False):
    if finite and p.h <= dec("31").h:
        t, M = dec("008"), dec("21")
        N = dec("211")+dec("65")*(p-dec("2928"))
        r = dec("54")
    else:
        t = dec("024") if p.h <= dec("33").h else point(0)
        M, N = dec("46"), dec("35")
        r = 1-p if top else dec("60")
    q, u, c, B, D, checks = basic(p, t, M, N, r, dec("38") if corner else None, top)
    yield from checks
    yield D-B
    yield dec("07")-D
    v = u+(q-u)*D/N
    for k, x, b in [(2,q*v,2*D),(3,q*q*v,3*D),(3,q**3,3*B),(4,q**4,4*D)]:
        yield -slope(x)-k*t
        yield g(x)+k*t*x-b
    H = (1-c) if finite else point(0)
    for k in range(5,11):
        yield g(q**k)-k*D-H
    W = dec("72")
    yield g(W**11)-11*(dec("07")*W**11+dec("46")*W**10)-H
    if not finite:
        return
    K = H/(1+q)
    a, b = (q-q**3)/(1-q**3), (q*q-q**3)/(1-q**3)
    s = g(q**3)+3*t*q**3-3*B
    d, f = K-s/(1-q**3), 2*K*q**3/(1-q**3)
    yield s
    yield s-d-f*q**4
    yield K-d-f*q*q
    yield H-d-f
    yield g(b)-H
    yield g(a*q)+2*t*a*q-B+a*q*(D+K)-K
    yield g(a*u)-D-K
    yield g(u*q)+2*t*u*q-B-D-K
    yield g(u*u)-2*D-K
    yield g(u*q*q)-3*D-H
    yield g(a*q*q)-2*B-H
    yield g(q**4)-4*B-H
    yield g(u*q**3)-4*D-H


@cache
def upsets(n):
    # Slice recursively on the last coordinate. The zero slice is
    # contained in the one slice. Words are tuples of bits.
    if n == 0:
        return (frozenset(),frozenset({()}))
    return tuple(frozenset(x+(i,) for i,part in enumerate((a,b)) for x in part)
                 for a in upsets(n-1) for b in upsets(n-1) if a <= b)


@cache
def triple_rows(pool, mark_d):
    n = max(3,max(pool)+1)
    rows = set()
    for E in upsets(n):
        if not E or any(not any(x[:3]) for x in E):
            continue
        neg = {x for x in E if not any(x[i] for i in pool)}
        row = [[0]*8 for _ in range(n+1)]
        for x in E:
            row[sum(x)][0] += 1
            row[sum(x)][1] += x in neg

        def add(F, J, sign):
            j = len(J)
            for x in F:
                fibre_size = sum(all(x[i] == z[i] for i in range(n) if i not in J)
                                 for z in F)
                size = 2 if j == 1 else (1 << j)-1
                assert 1 <= fibre_size <= size
                row[sum(x)][2*j] += sign
                if fibre_size < size:
                    row[sum(x)][2*j+1] -= sign
        add(E,(0,1,2),-1)
        if mark_d:
            add(E,(3,),-1)
        if pool != (0,1):
            add(neg,(1,2),1)
        if n == 4 and not mark_d:
            add(E-neg,(0,3),1)
        rows.add(tuple(map(tuple,row)))
    return sorted(rows)


cases = [((0,),False),((0,1),False),((0,3),True),((0,3),False)]


def triple(p, low):
    if low:
        t,M,C,O = map(dec,("02975","37259","03637","19573"))
        N = dec("23685")+dec("65")*(p-dec("2645"))
        tangents = ("50741","31523","41354","41319")
    else:
        t,M,C,O = map(dec,("03036","37108","03667","20895"))
        N = dec("23698")+dec("65")*(p-dec("265"))
        tangents = ("54100","29151","41240","40900")
    q,u,c,B,D,checks = basic(p,t,M,N,dec("57"))
    yield from checks
    yield O-C
    yield -slope(q**3)-3*t+C-O/q**3
    yield g(q**3)+3*t*q**3+(1-q**3)*C-3*B
    bases, penalties = (None,B,D,C), (None,M,N,O)
    for (pool,md),r in zip(cases,map(dec,tangents),strict=True):
        # g(r)-r*g'(r)=1+log2(1-r). Divide through by q^n.
        coeff = (1+log2(1-r),slope(r)+len(pool)*t,B,M,D,N,C,O)
        cache_cols = {}
        for row in triple_rows(pool,md):
            z = point(0)
            for col in reversed(row):
                if col not in cache_cols:
                    cache_cols[col] = sum((a*b for a,b in zip(coeff,col,strict=True) if b),point(0))
                z = z*(p/q)+cache_cols[col]
            yield z
    # Enumerate every queried position by its block type. The symbol 0
    # denotes an unmarked position, 4 is two positions in the same triple.
    for k in (2,3,4):
        for length in range(1,k+1):
            for word in combinations_with_replacement(range(5),length):
                if length+word.count(4) != k:
                    continue
                pat = tuple(w for w in word if w)
                if not pat or (k==2 and pat in ((1,),(1,1),(3,),(4,),(1,3))):
                    continue
                if k==3 and max(pat)==1:
                    continue
                cost = sum(bases[min(w,3)] for w in pat)
                bounds = []
                def offer(x,y,m,b):
                    v = slope(x)+k*t
                    if v.h <= 0:
                        extra = Box(0,max(0,(-v*y-m).h))
                        bounds.append(g(x)+k*t*x-cost-extra*b/m)
                offer(q**k,point(0),point(1),point(0))
                for w in set(pat)-{1}:
                    i, j = min(w,3), 1+(w==4)
                    x = q**(k-j)*(q**j-q**i)/(1-q**i)
                    offer(x,q**k-x,penalties[i],bases[i])
                if k==2 and pat==(3,3):
                    a = (q-q**3)/(1-q**3)
                    offer(a*a,(q-a)*(1+a)/2,O,2*C)
                yield max(bounds,key=lambda x:x.l,default=point(-1))
    for k in range(5,11):
        yield -slope(q**k)-k*t
        for b in bases[1:]:
            yield g(q**k)+k*t*q**k-k*b
    Q = dec("7355")
    for b,m in product(bases[1:],(M,N,O/q)):
        yield g(Q**11)-11*(b*Q**11+m*Q**10)


def sharper_quarter():
    q,t,B,M,D,N,C,O = map(dec,("75","0195","01934","40","0341","24","0273","385"))
    u = q/(1+q)
    a = (q-q**3)/(1-q**3)
    b = (q*q-q**3)/(1-q**3)
    assert (B-t*q-dec("004715")).l == 0
    assert 0 < B.l < C.l < D.l < N.l < M.l and C.h < O.l
    r = dec("55")
    L = B-t-slope(u)
    z = dec("54")
    A = q*q*(D-2*t-slope(z))
    v = u+(q-u)*D/N
    w = a+(q-a)*C/O
    j = a*a+(q-a)*(1+a)*C/O
    h = dec("545")
    x = q*a
    checks = [M-q*(slope(r)+t),g(r)+slope(r)*(q-r)+t*q-B,
              L,N-(q-u)*L-(1-q)*M,N+u*L-M,g(u)+t*u+(1-u)*B-D,
              t-5*t*t/14-B,A+2*u*M,A+M-N,
              g(z)+slope(z)*(q*q-z)+2*t*q*q+(1-q*q)*D-2*B,
              -slope(q**3)-3*t,g(q**3)+3*t*q**3-2*B,
              -slope(q**3)-3*t+C-(O-3*M*(1-q)*q*q/(1-q**3))/q**3,
              g(q**3)+3*t*q**3+(1-q**3)*C-3*B,
              slope(h)+t+D, g(h)+slope(h)*(a-h)+(t+D)*a-C,
              O-N*q-a*(slope(h)+t+D),
              -slope(x)-2*t-D, g(x)+(2*t+D)*x-B-C,
              O-N+(slope(x)+2*t+D)*q*(q-a),
              w-v, w*q-b-(q*q-b)*C/O]
    for k,y,cost in [(2,v*q,2*D),(2,j,2*C),(2,b+(q*q-b)*C/O,C),(3,w*q*q,3*D)]:
        checks.extend([-slope(y)-k*t,g(y)+y*k*t-cost])
    checks.extend([g(q**4)-4*B,g(w*q**3)-4*D])
    for k in range(5,11):
        checks.append(g(q**k)-k*D)
    for m in (M,N,O/q):
        checks.append(g(q**11)-11*(D*q**11+m*q**10))
    for i,v in enumerate(checks):
        assert v.l > 0,(i,v.l,v.h)
    print("p=1/4 new gap 4715/1000000 passed")


def quarter():
    q,r,M,t,B = map(dec,("75","55","30","0102","01015"))
    assert (B-t*q-dec("0025")).l == 0
    checks = [10-14*LN2, t-5*t*t/14-B,M-q*(slope(r)+t),
              g(r)+slope(r)*(q-r)+t*q-B, g(q*q)+2*t*q*q-2*B,
              2*q*M/(1+q)-q*q*(slope(q*q)+2*t),g(q**3)+3*t*q**3-3*B,
              -slope(q**3)-3*t,g(q**4)-4*B,g(q**5)-10*B]
    Q = dec("80")
    checks.append(g(Q**11)-11*(dec("02")*Q**11+M*Q**10))
    assert min(x.l for x in checks)>0


def certify(lo,hi,fun,*args):
    stack = [(dec(lo).l,dec(hi).h)]
    count = 0
    while stack:
        l,h = stack.pop()
        for i,x in enumerate(fun(Box(l,h),*args)):
            if x.l <= 0:
                assert l+1 < h, (fun.__name__,args,i,l,h,x.l,x.h)
                mid = (l+h)//2
                stack.extend(((l,mid),(mid,h)))
                break
        else:
            count += 1
    print(fun.__name__,args,lo,hi,count,flush=True)


if __name__ == "__main__":
    quarter()
    sharper_quarter()
    assert (2*(1-dec("29289"))**2-1).l > 0
    assert ((1-dec("382"))**2-dec("382")).h < 0
    assert (12*dec("8")-11).h < 0
    certify("28","33",pair,False)
    certify("29289","31",pair,True)
    certify("31","33",pair,True)
    certify("33","36",pair,True)
    certify("36","376",pair,True,False,True)
    certify("376","382",pair,True,True,True)
    counts = [len(triple_rows(*args)) for args in cases]
    assert counts == [13,11,65,58]
    print("local rows",counts,flush=True)
    certify("2645","266",triple,True)
    certify("266","28",triple,False)
    print("All interval checks passed.")
