---
problem: sandglass-conjecture
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $|\mathcal A||\mathcal B|\le 2.2368^n$ by applying a projection bound and a noisy-union bound to the same correlated pair. This improves the base $2.23949$ in Costa's Theorem 1.1 if the argument checks out. The conjectured base $2$ remains open.

## Approach

Minimizing expected union size makes the union identify the sampled pair, but costs mutual information. I instead penalize union size in an entropy maximization. The resulting coupling retains uniform marginals, so the original projection fibers still bound conditional entropy. The gain is that the two estimates now constrain the same probability of a vacant coordinate.

## Claims

1. **[proved]** For nonempty recovering families, the coupling below gives simultaneous bounds $R\le\sum_i P_i$ and $R\le\sum_i F_i$ on $R=\ln(|\mathcal A||\mathcal B|)$.
2. **[proved]** Every recovering pair on $[n]$ has product at most $2.2368^n$ (finite rational certificate below).

## Details

**Proof of 1.** Use nats and binary entropy $h$. Fix $s=0.6534$, $K=-\ln(1-s)$, $L=\ln(9/4)$. Among couplings of uniform $X\in\mathcal A,Y\in\mathcal B$, maximize
$H(X,Y)-K\,\mathbb E|U|$, where $U=X\cup Y$.
A maximizer exists by compactness and is positive since mixing in a small fraction $\epsilon$ of the independent law gains order $\epsilon\ln(1/\epsilon)$ at any zeros against $O(\epsilon)$ elsewhere. Row and column multipliers thus give masses $r_X t_Y(1-s)^{|U|}$.

Write $x=\Pr(i\in X),y=\Pr(i\in Y),d=\Pr(i\notin U)$ locally, with $p=1-y-d,q=1-x-d$ the two difference probabilities. Comparison with independence gives
$$
I(X;Y)\le K\sum_i [d-(1-x)(1-y)].
$$
Set
$$
3P_i=L(2-x-y)+p h(x)+q h(y)+h(p)+h(q)
       +2K[d-(1-x)(1-y)].
$$

Indeed, $Z=X\setminus Y$ fixes $X=C$. For $Z=S$ let $\mathcal D$ be all $B\in\mathcal B$ with $C\setminus B=S$. Restrict $\mathcal A$ to its largest fiber on $S$, of size at least $|\mathcal A|\exp(-\sum_{i\in S}h(x_i))$ by marginal entropy subadditivity and the maximum atom bound. Delete $C$ from both this fiber and $\mathcal D$. On $C$ all $B\in\mathcal D$ equal $C\setminus S$, so the first difference there is constant. This proves injectivity on the first fiber by fixing $B$, and cancellation for that difference. The second projection is injective since $B$ is fixed on $C$ across the fiber, and for fixed original $A$ the second difference on $C$ is fixed too. Thus the projected pair is cancellative, as in Mond–Souza–Versteegen. Fang–Huang's Theorem 1.1 bounds its product by $\exp(L(n-|C|))$. Consequently
$$
H(Y\mid Z=S)\le\ln|\mathcal D|\le L(n-|C|)-H(X)+\sum_{i\in S}h(x_i).
$$
Average and use $R-I(X;Y)=H(Z)+H(Y\mid Z)$ and $H(Z)\le\sum_i h(p)$. Adding the swapped inequality gives $3R-2I(X;Y)$ bounded by the sum of the first five terms of $3P_i$. This proves the first estimate without requiring conditional uniformity.

For the second, put
$$
c=(1-s)\ln(1-s)+(2s-1)\ln(2s-1)-s\ln s,\qquad F_i=2[h(sd)+cd].
$$
Adapt Fang–Huang §2. Enlarge $U$ to $M$ by adding each absent coordinate independently with probability $1-s$. Joint masses at $X,Y,M$ are proportional for fixed $M$ to $r_X t_Y\,1_{X\subseteq M}1_{Y\subseteq M}$, so $X,Y$ are conditionally independent given $M$. Since $U,X$ determine $Y$ by cancellation and conversely with the roles swapped,
$$
R=\sum_{T\in\{X,Y\}}\big[H(M)-H(M\mid T)+H(U\mid M,T)\big]
$$
where the sum counts both roles. In each bracket use the chain rule, subadditivity for $H(M)$ and drop all conditioning except $T,M_{\le i}$ for the last entropy at $i$. Given $T,M_{<i}$ let $r=\Pr(U_i=0\mid T,M_{<i})$. Fresh noise makes the resulting contribution
$$
h(sd)+\mathbb E[h(r)+r h(s)-2h(sr)]\le h(sd)+cd.
$$
Indeed the derivative of $[h(r)-2h(sr)]/r$ has sign $\ln((1-r)/(1-sr)^2)$, hence the maximum occurs at $(2s-1)/s^2$. Substitution gives $c-h(s)$, and $r=0$ follows by continuity before division. Now $\mathbb E r=d$.

**Proof of 2.** Empty families and $n=0$ are immediate. In a smallest counterexample for $\rho=2.2368$, fixing both bits and deleting the coordinate preserves recovery. Choosing both majority bits therefore gives
$\rho\max(x,1-x)\max(y,1-y)<1$ at every coordinate (Costa, Lemma 4.1). In particular $x,y\in[.1,.9]$.

Use Costa's Theorem 3.6, equations (13), (25)–(26), converted to nats, with $l=.2787,t=.3558$. This separate estimate uses independent uniform draws with the same marginals. It gives $R\le\sum_i W_i$ for $W_i=w(x,y)+w(y,x)$, where
$$
(1+2t-l)w(x,y)=(1+t-\max(l,x))h(x(1-y))
 +(x-l)_+(1-y)h(x)
 +[(l-x)_++(1-x)(t-\max(l,x))_+]h(y).
$$
The certificate proves $.2673P_i+.6327F_i+.1W_i<\ln\rho$ throughout the allowed domain. Summing contradicts the counterexample.

Here is how the certificate eliminates $d$. On $[a,b]\times[f,g]$ bound the nonnegative factors of $w$ separately, with entropy maxima at the nearest point to $1/2$. Bound $p h(x)$ by $p A$ with $A$ an upper bound on $h(x)$. For $h(p)$ take the tangent at $v$ chosen in the code. The tangent is $-p\ln v-(1-p)\ln(1-v)$, so lower logs give an upper line for all feasible $p$. The sum with $p A$ is affine in $y,d$ and its maximizing $y$ endpoint depends only on the slope. Repeat for $q$. For $h(sd)$ use the same upper tangent at $su$ minus $2s^2(d-u)^2$, valid since $h''\le-4$, including endpoints by continuity. Thus the weighted bound is at most
$V+J(d-u)-2(1.2654)s^2(d-u)^2$.
Maximizing over all real $d$ gives the test below. The two signs in $K[d-(1-x)(1-y)]$ use opposite rounding directions.

For the log enclosure, double the argument $m\le7$ times to $z\in[1,3]$. Sum 36 terms of $2\operatorname{atanh}((z-1)/(z+1))$. The tail is at most $2(1/2)^{73}/(73(1-1/4))$. With scale $S$, flooring the ratio costs at most $(2j+1)/S$ in power $2j+1$, the recurrence adds at most $j/S$, and flooring the quotient adds at most $1/S$. Even summing twice these errors over all terms plus the tail costs less than $10^{-17}$. Subtracting $m$ upper bounds on $\ln 2$ thus leaves total error below $10^{-16}$.

```python
from fractions import Fraction as D
from functools import lru_cache
@lru_cache(None)
def lo(x):
    assert D('.01') <= x <= 3
    m = 0
    while x < 1:
        x *= 2
        m += 1
    S = 10**22
    v = int(S*((x-1)/(x+1)))
    a = v
    b = 0
    for j in range(36):
        b += a//(2*j+1)
        a = a*v*v//(S*S)
    return D(2*b,S) - m*(lo(D(2))+D('1e-17')) if m else D(2*b,S)
def hi(x):
    return lo(x)+D('1e-16')
s,l,t,u,rho = map(D,('.6534','.2787','.3558','.45','2.2368'))
L,K,k0 = hi(D('2.25')), -lo(1-s), -hi(1-s)
c = (1-s)*hi(1-s)+(2*s-1)*hi(2*s-1)-s*lo(s)
@lru_cache(None)
def H(z):
    return -z*lo(z)-(1-z)*lo(1-z)
def top(a,b):
    return H(max(a,min(b,D('.5'))))
def slope(z):
    return lo(1-z)-lo(z)
def part(a,b,f,g):
    A,B = top(a,b),top(f,g)
    W = ((1+t-max(l,a))*top(a*(1-g),b*(1-f))
         + max(0,b-l)*(1-f)*A + (max(0,l-a)
         +(1-a)*max(0,t-max(l,a)))*B)/(1+2*t-l)
    v = max(D('.07'),1-(f+g)/2-u)
    j = slope(v)
    p = 1-u-(f if j+A>=0 else g)
    return W,H(v)+j*(p-v)+p*A+L*(1-a),-j-A
def check(a,b,f,g):
    if a>g or rho*max(a,1-b,D('.5'))*max(f,1-g,D('.5'))>1:
        return 0
    w,p,j = part(a,b,f,g)
    z,q,k = part(f,g,a,b)
    V = (w+z)/10+(p+q+2*K*u-2*k0*(1-b)*(1-g))*D('.0891')+D('1.2654')*(H(s*u)+c*u)
    J = (j+k+2*K)*D('.0891')+D('1.2654')*(s*slope(s*u)+c)
    if V+J*J/(D('10.1232')*s*s)<bound:
        return 1
    assert b-a>D('1e-8'),(a,b,f,g,V,J)
    m,n = (a+b)/2,(f+g)/2
    return sum(check(x,y,r,v) for x,y in [(a,m),(m,b)] for r,v in [(f,n),(n,g)])
bound=lo(rho)
print(check(*map(D,('.1','.9','.1','.9'))))
```

## Verification

I ran the inline Python 3 code with assertions enabled. It returned 6233 accepted boxes, excluding symmetry and majority prunes. The initial square covers all possible minimal-counterexample marginals. The tangent estimates only need nonnegativity of the actual probabilities, even when extrapolated to $d=u$ to compute the intercept. I rechecked the factor $2I$ and both projection injections. No independent review. The problem has `lean_status: pending` and no frozen Lean statement, so I used the two difference implications in `problems/sandglass-conjecture.md` directly.

## Dead ends

A coupling minimizing $\mathbb E|U|$ has distinct unions on its support. Two different edges with equal union could exchange a little mass onto the crossed edges, whose unions are strictly smaller by cancellation. This gives $R-I\le n\ln 2$, with the wrong sign for discarding $I$. Independence can lose injectivity already for $\mathcal A=\{13,124\},\mathcal B=\{24,134\}$ (digits denote elements). The first differences by row are $(13,\varnothing),(1,2)$ and the second by column are $(24,\varnothing),(4,3)$, yet both diagonal unions are full. The penalized coupling controls the loss but does not close the gap to $2$.

## References

- No earlier files in `attempts/sandglass-conjecture/`. Repository search also found the AND–OR citation in `attempts/dm-interference-channel-capacity/2026-12-02-codex-solve-wave2.md`.
- [Mond, Souza and Versteegen, arXiv:2508.21819v1](https://arxiv.org/pdf/2508.21819), introduction and Theorem 1.2. I checked the projection construction via Costa's Proposition 3.7 and proved the needed form above.
- [Fang and Huang, arXiv:2609.01483v2](https://arxiv.org/pdf/2609.01483), Theorem 1.1 and §2, especially the conditional independence construction.
- [Costa, arXiv:2610.03851v1](https://arxiv.org/pdf/2610.03851), Theorem 1.1, §§3–4 including Remark 4.4. The reported barrier at $2.2394$ concerns combinations of his marginal estimates. Here both $P$ and $F$ use an additional shared coupling statistic.
- Web searches for “sandglass conjecture recovering pairs 2026”, “cancellative pairs Chang hypercontractivity Fang Huang”, “recovering pairs 2.23949 2.2368” and “sandglass conjecture Sinkhorn” found no stronger bound or this combination. This is a limited comparison, not a priority claim.
