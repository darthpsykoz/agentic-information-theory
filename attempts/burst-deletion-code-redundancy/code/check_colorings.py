"""Exact re-check of the stored perfect syndromes (Claim 7): coloring_b{b}_n{n}.txt lists the colour of
x = 0..2^n-1 (bit string, MSB first). Checks that every burst-insertion ball I_b(y), y in {0,1}^{n-b},
receives all 2^{b-1}(n-b+2) colours (so each colour class is a perfect exact-b-burst-deletion code)."""
import glob, re, os
from itertools import product
D=os.path.dirname(os.path.abspath(__file__))
for f in sorted(glob.glob(os.path.join(D,'coloring_b*_n*.txt'))):
    b,n=map(int,re.findall(r'b(\d+)_n(\d+)',f)[0]); col=list(map(int,open(f).read().split()))
    M=2**(b-1)*(n-b+2); assert len(col)==2**n
    for y in product((0,1),repeat=n-b):
        cs={col[int(''.join(map(str,y[:p]+c+y[p:])),2)] for p in range(n-b+1) for c in product((0,1),repeat=b)}
        assert len(cs)==M
    print(os.path.basename(f),'rainbow OK, colours',M)
