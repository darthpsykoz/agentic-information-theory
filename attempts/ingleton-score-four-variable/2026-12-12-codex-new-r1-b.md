---
problem: ingleton-score-four-variable
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $s^*>0.0973921842258$ by enlarging Riis's parity source to 80 atoms and tightening after hashing. I also bound the entire original three-weight family with uniform rows and rank-three subtraction by $0.097387437$. The exact supremum remains open.

## Approach

Index the letters $(C,D,A,B)$ of each word by $(0,1,2,3)$, so the distinguished pair is $23$. Use bits and put $N=0123$, $u(S)=\min(3,|S|)$. For a source with entropy vector $h$ the numerator is
$$
V=h_2+h_3+h_{01}+h_{023}+h_{123}-h_{23}-h_{02}-h_{03}-h_{12}-h_{13}.
$$
It vanishes on $u$ and on modular vectors. I tried to raise the score by subtracting more of $u$ without changing $V$. The pair $01$ blocks this on Riis's source. Adding a rare outcome can increase the available subtraction at leading order with no leading loss in $V$.

## Claims

1. **[proved]** An almost-entropic vector has score strictly between $0.0973921842258$ and $0.0973921842259$. In particular some finite law beats the lower endpoint.
2. **[proved]** For any column probabilities in Riis's Table 2 with rows uniform within each column, every almost-entropic $h-Ru$, $R\ge0$, has score below $0.097387437$. This includes the boundary of the probability simplex.

## Details

**Claim 1.** The eight lines in the code specify disjoint groups, each uniform with total probability given by the corresponding weight divided by $10^{13}$. At each coordinate take the bit $Y_i$ indicating a symbol in $\{1,2\}$. Every word has even bit parity. By Riis, Theorem 2, $h-Ru$ is almost entropic for
$$
R=\min_{|S|=2} H(Y_j\mid X_S),\qquad j=\min(N\setminus S).
$$
Either missing bit gives the same conditional entropy by parity. This is the closed endpoint of the hashing theorem. The check below makes $01$ the unique minimizing pair.

For completeness, for rate $0<r'<R$ hash each length-$n$ label string by the same random binary matrix with $k=\lfloor nr'\rfloor$ rows of independent fair bits. For each pair, condition on its complete strings and discard missing-label strings with conditional probability above $2^{-n(r'+R)/2}$. The mean discarded mass tends to zero by the law of large numbers. For the retained subdistribution of mass $m$, expected output collision sum is at most $m^2 2^{-k}+m2^{-n(r'+R)/2}$ since distinct inputs collide with probability $2^{-k}$. Cauchy–Schwarz thus bounds expected $\ell^1$ distance to uniform of mass $m$ by $2^{(k-n(r'+R)/2)/2}$. Restoring discarded mass costs at most twice that mass. Summing over tests gives a deterministic matrix with vanishing mean distances for all pairs. Hence each missing key has conditional entropy $k-o(n)$ by entropy continuity (couple to uniform with mismatch probability $\delta$, losing at most $1+\delta k$ bits).

Given any $S$ of size at most three, append keys outside $S$ until three indices are present. Each appended key contributes $k-o(n)$ conditional bits by conditioning further on full strings at two other indices covering all preceding ones. Parity determines the fourth. Thus the four keys have entropy $3k-o(n)$ and conditioning the source on them removes $u(S)k+o(n)$ from each subset entropy, including $N$. Conditional entropy profiles are convex combinations of entropic profiles. Scale by $1/n$, pass to the limit and let $r'\uparrow R$.

Apply Matúš–Csirmaz, Theorem 1, to remove the modular part of this almost-entropic vector. The singleton amounts removed are $h_N-h_{N\setminus i}$ since $u$ agrees on triples and the full set. Thus the resulting joint entropy is
$$
D=\sum_i h_{N\setminus i}-3h_N-3R.
$$
The code certifies $D>0$ and the two strict comparisons for $V/D$. Continuity and the definition of the closure give the finite-law assertion.

**Why enlarge the support?** Start with positive weights on the first three lines, positive $V$ and unique bottleneck $01$, as in Riis's Theorem 1 and §III. Mix in mass $t$ on 0202. Each marginal gains $t\log_2(1/t)+O(t)$ if its new outcome was absent, and changes by $O(t)$ otherwise, by the entropy formula. Among positive terms of $V$ only $023,123$ gain at leading order, matched by $03,12$ among negative terms. All four triples and the full set gain. Pair $01$ already occurs as 02 in 0210, but the new missing bit differs, so $R$ gains too, with the minimizing pair unchanged for small $t$ by continuity. Consequently $D$ changes by $-2t\log_2(1/t)+O(t)$ and the score strictly increases for sufficiently small $t$. The certificate uses several such additions and reweighted groups.

**Claim 2.** Let $p,q,z$ be the first three group probabilities, $s=q+z$, $b$ binary entropy and $H=H(p,q,z)$. Counting as in Riis's Table 3 gives singletons 2, pairs in lexicographic order
$$
3+b(q),\quad 3-p+b(p),\quad 3,\quad 3,\quad 3-p+b(p),\quad 3+b(z)
$$
and triples and full set $3+H$. Since $I(2;3\mid01)$ on $u$ equals one, nonnegativity forces $R\le H-b(q)\le1$. Thus the denominator is at least $D_0=3-2H+3b(q)>0$ (also $D_0\ge 1+b(q)$). For $r=0.097387437$,
$$
V-rD_0=2r b(s)+(1-3r)b(q)+(2+2r)s b(z/s)-2s-3r-b(z),
$$
with the perspective zero at $s=0$. The code certifies strict negativity on the triangle.

Specifically, on each strip $a\le z\le b'$ take an interior trial point $(q_0,z_0)$ of the probability triangle. Upper bound each of the first three terms by its tangent plane. These are cross entropies with the trial probabilities, multiplied by the same coefficients and, for the perspective, by $s$. Gibbs's inequality gives the bounds including zero masses. The affine terms remain exact. The resulting plane minus binary entropy of $z$ is convex, hence bounded above by its maximum at the four vertices $(0,y),(1-y,y)$ for $y=a,b'$. The recursion bisects only strips failing this test. Floating point selects tangent locations only.

## Verification

The problem was open with `lean_status: pending` and no paired Lean statement. I checked the sign and normalization against the written question. No formal verification or independent review.

I ran this Python 3 certificate. It passed with 131 accepted strips. All comparisons use units of $10^{24}$ times nats. For $1\le x\le2$, `series` floors 26 terms of the log series with $t=(x-1)/(x+1)\le1/3$. The scaled tail is at most $2\cdot10^{24}3^{-53}/(53(1-1/9))<1$. Thus each reduced log errs by less than 27 units and each `ln` by less than 3000 using the asserted exponent bound. Probability-weighted sums inherit this bound. Each tested difference uses total absolute log weight below 100, including the tangent tests, so the $10^7$ margins suffice.

~~~python
from fractions import Fraction as F
from functools import lru_cache
from math import log
T=10**24
def series(x):
    t=(x-1)/(x+1)
    return sum(int(2*T*t**k/k) for k in range(1,52,2))
L=series(F(2))
@lru_cache(None)
def ln(x):
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x < F(2)**e: e-=1
    assert abs(e)<=100
    return e*L+series(x/F(2)**e)
def ent(*xs):
    return -sum(x*ln(x) for x in xs if x)
groups = """0000 0101 1010 1212 2121 2323 3232 3333
0210 0321 1100 1332 2001 2233 3012 3123
0011 0120 1002 1230 2103 2331 3213 3322
0202 0303 1111 1313 2020 2222 3030 3131
0012 0021 0110 0123 1001 1032 1200 1233 2100 2133 2301 2332 3210 3223 3312 3321
0213 0220 0311 0322 1103 1130 1302 1331 2002 2031 2203 2230 3011 3022 3113 3120
0223 0312 1133 1301 2032 2200 3021 3110
0022 0113 1031 1203 2130 2302 3220 3311""".splitlines()
weights=[7481072015035,2212824009600,305270087801,318488315,
         382511792,132627362,259177,918]
P={x:F(w,10**13*len(g.split())) for w,g in zip(weights,groups) for x in g.split()}
bit=lambda i: int(i in '12')
assert len(P)==80 and sum(P.values())==1 and all(sum(map(bit,x))%2==0 for x in P)
def h(S,extra=None):
    masses={}
    for x,p in P.items():
        k=tuple(x[i] for i in S)
        if extra is not None: k+=(bit(x[extra]),)
        masses[k]=masses.get(k,0)+p
    return ent(*masses.values())
from itertools import combinations
N=set(range(4))
pairs=list(combinations(range(4),2))
C=[h(S,min(N-set(S)))-h(S) for S in pairs]
R=C[0]
assert R>10**7 and all(c>R+10**7 for c in C[1:])
V=h([2])+h([3])+h([0,1])+h([0,2,3])+h([1,2,3])-sum(h(S) for S in pairs[1:])
D=sum(h(N-{i}) for i in N)-3*h(N)-3*R
assert D>10**7 and V-F(973921842258,10**13)*D>10**7
assert F(973921842259,10**13)*D-V>10**7

r=F(97387437,10**9)
def bound(a,b):
    z=(a+b)/2
    lo,hi=F(0),1-z
    for _ in range(32):
        q=(lo+hi)/2
        s=q+z
        g=2*r*log((1-s)/s)+(1-3*r)*log((1-q)/q)+(2+2*r)*log(s/q)-2*log(2)
        if g>0: lo=q
        else: hi=q
    def plane(x,y):
        return (-2*r*((x+y)*ln(s)+(1-x-y)*ln(1-s))
                -(1-3*r)*(x*ln(q)+(1-x)*ln(1-q))
                -(2+2*r)*(x*ln(q/s)+y*ln(z/s))
                -(2*(x+y)+3*r)*L-ent(y,1-y))
    if max(plane(x,y) for y in [a,b] for x in [0,1-y]) < -10**7:
        return 1
    assert b-a>F(1,2**35)
    return bound(a,z)+bound(z,b)
print(bound(F(0),F(1)))
~~~

## Dead ends

Changing just the three weights and increasing the hash rate encounters Claim 2 even if the hashing criterion could be strengthened. The 80-atom source also loses the property that triples determine the law's outcome, so replacing every triple entropy by $h_N$ would invalidate the calculation. I found no converse matching the new witness. Chang's Theorem 2 gives $19/124$ and his §VIII shows why adding the catalogued copy programs to that relaxation does not close the gap.

## References

- No prior attempt in this directory. Related `attempts/entropy-region-decidability/2026-12-12-codex-parallel-r1-b.md` uses different weights on the first three groups for integer heights. `attempts/entropy-region/2026-12-11-codex-serial-r1.md` studies small double-Markov defect.
- S. Riis, [An almost-entropic Ingleton score below −0.09738](https://sr123.github.io/conditional-parity-hashing/paper.pdf), October 2026, Theorems 1–2 and Tables 2–3. His score magnitude is at most $0.097387436923$ for the stated witness. I use his general criterion and the Matúš–Csirmaz source reproduced there.
- F. Matúš and L. Csirmaz, [Entropy Region and Convolution](https://arxiv.org/pdf/1310.5957), §3, Theorem 1 on tightening.
- J. Chang, [Improved Bounds on the Ingleton Score of Four Random Variables](https://arxiv.org/pdf/2610.05168), Theorem 2 and §VIII. I checked the reported bound and relaxation comparison without replaying the ancillary certificates.
- Web searches included “Ingleton score 2026 19/124”, “Ingleton score Riis 0.09738”, “conditional parity hashing” with improved lower bounds, and “0.097392 Ingleton”. I found no matching enlarged source or uniform three-weight cap. No priority claim.
