from itertools import product
def words(n): return [tuple((v>>(n-1-i))&1 for i in range(n)) for v in range(2**n)]
def toint(x):
    v=0
    for t in x: v=2*v+t
    return v
def del_ball(x,b):
    n=len(x); return {x[:p]+x[p+b:] for p in range(n-b+1)}
def ins_ball(y,b):
    S=set()
    for p in range(len(y)+1):
        for c in product((0,1),repeat=b):
            S.add(y[:p]+c+y[p:])
    return S
