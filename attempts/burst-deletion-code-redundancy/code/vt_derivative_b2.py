# Check: L_a(n) = {x: sum_{i=1}^n i*(x_i xor x_{i+1}) = a mod 2n}, x_{n+1}=0, is perfect for exact 2-bursts;
# also test whether it corrects a single deletion.
from itertools import product
def S(x):
    n=len(x); return sum((i+1)*(x[i]^(x[i+1] if i+1<n else 0)) for i in range(n))%(2*n)
def insball(y,b):
    return {y[:p]+c+y[p:] for p in range(len(y)+1) for c in product((0,1),repeat=b)}
for n in range(2,15):
    ok=True
    for y in product((0,1),repeat=n-2):
        sy=sorted(S(x) for x in insball(y,2))
        if sy!=list(range(2*n)): ok=False;break
    single=[]
    for a in range(2*n):
        C=[x for x in product((0,1),repeat=n) if S(x)==a]
        seen={}; good=True
        for x in C:
            for p in range(n):
                yy=x[:p]+x[p+1:]
                if seen.setdefault(yy,x)!=x: good=False
        single.append(good)
    print(n,"perfect(exact-2):",ok,"classes also correcting 1 deletion:",sum(single),"/",2*n,flush=True)
