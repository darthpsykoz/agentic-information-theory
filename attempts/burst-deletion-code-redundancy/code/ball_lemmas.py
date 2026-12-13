"""Exact brute-force checks of the structural lemmas (Claims 1-3) for small parameters.
Claim 1: |I_b(y)| = 2^{b-1}(m+2) for every y in {0,1}^m; canonical forms (p=m or c_0 != y_p) are injective.
Claim 2: the map pi(x) = (P_r(x) xor P_0(x))_{r=1..b-1} (P_r = parity of residue class r mod b)
         splits every I_b(y) into 2^{b-1} fibres of size exactly m+2.
Claim 3: inside a fibre, the type-e elements listed by increasing canonical p have
         T_e(x) = sum_i i*(x_i xor e_{i mod b}) strictly decreasing by exactly b."""
from itertools import product
def canon(y,b):
    m=len(y); out=[]
    for p in range(m+1):
        for c in product((0,1),repeat=b):
            if p==m or c[0]!=y[p]: out.append((p,c,y[:p]+c+y[p:]))
    return out
def P(x,b,r): return sum(x[r::b])%2
for b in range(1,5):
    for m in range(0,10-b):
        for y in product((0,1),repeat=m):
            C=canon(y,b); X=[t[2] for t in C]
            full={y[:p]+c+y[p:] for p in range(m+1) for c in product((0,1),repeat=b)}
            assert len(X)==len(set(X))==len(full)==2**(b-1)*(m+2)          # Claim 1
            fib={}
            for p,c,x in C:
                key=tuple(P(x,b,r)^P(x,b,0) for r in range(1,b))
                d=tuple(c[(r-p)%b] for r in range(b))                    # residue-indexed content
                fib.setdefault(key,[]).append((p,d,x))
            assert len(fib)==2**(b-1) and all(len(v)==m+2 for v in fib.values())   # Claim 2
            for v in fib.values():                                         # Claim 3
                types={}
                for p,d,x in v: types.setdefault(d,[]).append((p,x))
                assert len(types)==2
                for e,lst in types.items():
                    lst.sort()
                    T=[sum(i*(x[i]^e[i%b]) for i in range(len(x))) for p,x in lst]
                    assert all(T[k]-T[k+1]==b for k in range(len(T)-1)), (y,e,T)
    print("b =",b,"checked m <=",9-b)
