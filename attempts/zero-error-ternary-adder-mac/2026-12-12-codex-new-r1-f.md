---
problem: zero-error-ternary-adder-mac
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $2.069869<C_0^{(3)}\le 2.27137$, improving both elementary bounds in the problem file. The exact value remains open.

## Approach

I tried to characterize the optimum by separating middle symbols from endpoints. An endpoint-only sender makes the other sender's middle positions visible by parity. This gives a construction by iterating the binary attempts' nested switches. For the converse, arbitrary senders may both use middle symbols. Averaging sum and difference entropies penalizes simultaneous middle symbols, while conditioning on both masks exposes a binary adder on the common endpoint positions.

## Claims

1. **[proved]** A length-$63360$ ternary pair has sum rate above $2.069869$.
2. **[proved]** For any binary sum-capacity bound $1.5-\delta$, the ternary rate is at most
   $$
   \max_{0\le x\le y\le1}
   \left[F(r)-xy/2+\lambda\{h(x)-xy-\delta(1-x)(1-y)\}\right],
   $$
   where $h$ is binary entropy, $r=x+y-2xy$, $F(r)=h(r)+1.5-r/2$ and $0\le\lambda\le1$. Taking $\delta=.019,\lambda=.02$ gives $2.27137$ as an upper bound.

## Details

**Claim 1.** Maintain a family of disjoint first-user paths, each indexed by consecutive integers $0,\ldots,j$, and a second code with integer score $s$. Require any collision to involve the same path and satisfy $i+s=i'+s'$ for its two indices. Thus equal indices force identical pairs. Initially the paths are $(1)$ and $(0,2)$ and the second alphabet is $(0,2)$ scored $(0,1)$. Parity proves the invariant.

Take $m$ copies. Keep the second words whose total score lies in a most populous window of $t$ consecutive integers, breaking ties to the left, and subtract the left endpoint for the new score. For each tuple of paths follow one path in their product from all-zero indices to all maxima, incrementing one index at a time in coordinate order. Its length in steps is $J=\sum j$. Make singleton paths at steps $0,t,\ldots,(\lfloor J/t\rfloor-1)t$ and one final path from $\lfloor J/t\rfloor t$ through $J$, reindexed from zero. The singleton list may be empty. Collisions force the same tuple and step difference equal to the opposite total score difference, hence less than $t$ in magnitude. Distinct new paths within a tuple are separated by at least $t$ steps. This proves the invariant, including zero remainders. Finally keep only index zero on each path.

The arrays below count paths by length and second words by score. For comparison just one step $(m,t)=(7,2)$ gives $320\cdot70$ pairs. The longer construction reuses the final paths instead of discarding their unused indices.

**Claim 2.** Use independent uniform codewords. At each coordinate let $x\le y$ be the two probabilities of symbol 1 sorted locally, $u=xy$, $v=(1-x)(1-y)$. Both the sum and the difference determine the pair by the common-difference criterion. Thus log product is bounded by the sum of coordinate entropies averaged over the two output choices $X+Y,X+2-Y$, with an additional reflection about 2 allowed. By concavity, mixing these four laws bounds that average from above. The mixture assigns total masses $r,v/2,u+v/2$ respectively to the two odd symbols, the two extremes, and the center, equally within each class. Conditional on even parity the entropy is $h(z)+z\le1+z$ with $z=v/[2(1-r)]$. Hence the coordinate bound is $F(r)-u/2$, also valid at $r=1$.

Alternatively reveal both middle masks, costing at most $\sum(h(x)+h(y))$. On each mask pair reveal the endpoint bits at odd positions, costing one per such site. For every fixed revelation the remaining choices form a Cartesian product, uniquely decodable on the common endpoint sites after division by two. With zero such sites there is only one pair. Averaging gives the coordinate contributions
$$h(x)+h(y)+r+(1.5-\delta)v\le F(r)-u/2+h(x)-u-\delta v,$$
since conditioning the parity on the first mask gives $h(r)\ge h(y)$. Mixing the two **whole-block** bounds with weights $1-\lambda,\lambda$ proves the formula.

Here are details of the decimal estimate. Put $L=\log_2(2+2\sqrt2)<2.271555$ and $a=\sqrt2-1\in(.414,.415)$. By the second derivative, $F(r)\le L-2.88(r-a)^2$. The expression to maximize is
$$F(r)-.00038(1-r)+.02[h(x)-25.981xy].$$
The last term is at most $.02\log_2(1+2^{-25.981y})$ by binary entropy maximization. For $r<.32$ use $.02$. For $.32\le r<.38$ use $y\ge r/2\ge.16$, giving $.02(1.45)/16$. For $.38\le r<.4$ use $y\ge.25$ (otherwise $r\le2y(1-y)<.375$), giving $.02(1.45)/80$ since $2^{25.981/4}>2^{6.4}>80$. Each is absorbed by the quadratic deficit with more than $.00019$ to spare.

For $r\ge.4$ likewise $y\ge.27$. If $x\ge.03$, then $h(x)/x\le\log_2(e/.03)<7$, so the last term is nonpositive. Otherwise $y\ge(.4-x)/(1-2x)>.39$ and the term is at most $.02(1.45)/1024$. For $r>.43$ use the quadratic deficit again. Otherwise subtract at least $.00038\cdot.57$, giving less than $2.27137$.

## Verification

The problem was open with `lean_status: pending` and no paired Lean file. This checks the written integer-sum, no-feedback question only. No formal verification or independent review is claimed.

Here is a self-contained check of the weaker binary input $C_0^{(2)}\le1.481$ used above, adapting Zhang and Yu. For independent bits with disagreement probability $q$, their sum entropy is at most
$$g(q)=2-q-(w+w^2/6+w^3/15)/.6932,\qquad w=(1-2q)_+.$$
Indeed the two outer masses have product at most $q^2/4$ by AM-GM on the off-diagonal probabilities. For $q\le1/2$ the most balanced allowed split occurs at equality, realized by iid bits of bias $p=(1-\sqrt w)/2$. The entropy there is $2h(p)-q$, bounded as stated by retaining three positive terms in the series for $2-2h(p)$ (integrate the log odds) and $\ln2<.6932$. For $q>1/2$ use $h(q)+1-q$. The function $g$ is concave and increasing up to $1/2$, then decreasing.

Take a binary pair of length $n$ divisible by $N=10000$ by tensoring. Restrict pairs to output 1 on $b$ chosen sites. Under the uniform law on survivors, fixing the first input there fixes the second and leaves independent words. If mean disagreement elsewhere is at most $q\le1/2$, conditioning on those $b$ bits and using Jensen bounds log survivors by $b+(n-b)g(q)$. Otherwise one further site retains at least fraction $q$ by imposing output 1.

In batch $k$ of $n/N$ successive restrictions, measure log counts in units $n/N$. Prior loss is bounded by $C/D$ in the code below. The low-disagreement case costs at most two additional units of loss so far in the batch ($q\ge1/4$), and the survivor bound is at most $k+(N-k)\max(1,g(q))$. Thus `ok` certifies the target if we stop anywhere in the batch. Otherwise charge the whole batch at most $-\log_2 q$ units, rounded up using the series for $2\operatorname{atanh}v=-\ln(2q)$ and a geometric tail. The loop exits at $k=2914$ by counting at most $3^{n-b}$ remaining outputs. The same series at $v=1/3$ gives $.6931<\ln2<.6932$.

Python 3 checks the counts, rate and converse with integers and rationals. The large power comparison uses $\sqrt2<1.414214$.

~~~python
def power(p,m):
    a=[1]
    for _ in range(m):
        b=[0]*(len(a)+len(p)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(p):
                b[i+j]+=x*y
        a=b
    return a
def step(p,q,m,t):
    a,b=power(p,m),power(q,m)
    P=[sum(a[i::t]) for i in range(t)]
    P[0]+=sum((i//t)*x for i,x in enumerate(a))
    Q=max((b[i:i+t] for i in range(len(b)-t+1)),key=sum)
    return P,Q
p=q=[1,1]
for m,t in [(6,3),(16,5),(30,13),(22,27)]:
    p,q=step(p,q,m,t)
n=6*16*30*22
M=sum(p)*sum(q)
assert ((M**32).bit_length()-1)*1000000>2069869*n*32
assert 4828428**200000 < (1000000**200000 << 454311)
assert 3**1000 < 2**1585

from fractions import Fraction as F
from math import ceil
N,D=10000,100000
C=0
for k in range(N):
    if C*1000+(N-k)*1585*D<=1481*N*D:
        break
    def ok(i):
        q=F(i,D)
        w=1-2*q
        g=2-q-(w+w*w/6+w**3/15)/F(6932,10000)
        return F(C,D)+2+k+(N-k)*max(1,g)<=F(1481*N,1000)
    i,h=D//4,D//2
    assert ok(i)
    while h-i>1:
        j=(i+h)//2
        if ok(j): i=j
        else: h=j
    v=F(D-2*i,D+2*i)
    f=sum(v**l/l for l in (1,3,5,7,9))+v**11/(11*(1-v*v))
    C+=ceil(D*(1+2*f/F(6931,10000)))
else:
    raise AssertionError
assert k==2914
~~~

## Dead ends

Fixing an endpoint-only sender $2B$ gives an exact optimization for its partner. For every endpoint support $S$, maximize a binary code on $S$ whose differences extended by zero avoid all nonzero differences of $B$, then sum these maxima over $S$. Parity separates supports. This fails to reduce the full problem because two variable masks reveal only their XOR, and even in the restricted problem all supports must share one $B$. The converse pays for this ambiguity with $h(x)$ and treats the binary sections separately. I found no matching construction. An interrupted small-block search supplies no optimality claim.

## References

- No prior ternary attempt existed. Related binary files under `attempts/zero-error-mac-adder/` were `2026-12-03-codex-attack-binary-adder.md` (nested switches) and `2026-12-11-codex-serial-r1.md` (paths and residual allowances). The path rule here specializes those ideas.
- R. Zhang, https://arxiv.org/pdf/2608.05762 (introduction, Theorem 1.1 and Remark 1.2 on the binary projection bound).
- L. Yu, https://arxiv.org/pdf/2609.33625 (Theorem 1.2, Lemmas 3.1–4.2 on binary sections and entropy). The reported binary upper bound is stronger than needed here. Both 2026 sources are preprints.
- J. Balogh et al., https://arxiv.org/abs/2312.11723 (v2 abstract on binary code modification).
- Web searches included “ternary adder channel” with “uniquely decodable”, “q-ary adder channel” with “zero-error”, and Lindström unique-sum Zhang Yu 2026. I found no matching ternary bound in the sources checked. The comparison is to `problems/zero-error-ternary-adder-mac.md`, with no priority claim.
