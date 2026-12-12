---
problem: mutual-f-information-subadditivity
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I obtain a necessary and sufficient analytic condition by bilinear majorization for all convex generators. It uses matrices of unbounded order. If $f$ is differentiable at 1, there is a fixed-size scalar test, and every failure has a witness with at most four latent states and two binary observations.

## Approach

Write $X=(X_1,X_2)$ and call the outputs $Y,Z$. Each individual likelihood ratio depends only on its own input. Conversely take $X_1=X_2=X$. Thus the problem is exactly subadditivity for $Y,Z$ conditionally independent given $X$. Fixing the joint output law permits a supporting plane argument. In the differentiable case, instead make one output rare in each observation, taking the two limits successively.

## Claims

1. **[proved]** For any convex $f$ in the question, the following matrix test is necessary and sufficient. Write $\bar a=n^{-1}\sum_i a_i$, $S_n=\{a>0:\bar a=1\}$, and $\langle M,N\rangle=n^{-2}\sum_{ij}M_{ij}N_{ij}$. For every $n\ge2$ and every positive **rational** matrix $C$ with all row and column averages 1, there must exist a real matrix $H$ with $\langle H,C\rangle=0$ such that for all $a,b\in S_n$,
   $$
   \frac1{n^2}\sum_{ij} C_{ij} f(a_i b_j/C_{ij})
   \le \overline{f(a)}+\overline{f(b)}+\langle H,ab^T\rangle. \tag{M}
   $$
   Equivalently use the conjugate test below. Neither test quantifies over mixtures or channels.

2. **[proved]** Suppose only that $f$ is differentiable at 1. Subadditivity is equivalent to differentiability everywhere on $(0,\infty)$, existence of finite $k=f''(1)$, and the following inequality for positive pairs $(A,B)$ on at most four atoms with $EA=EB=1$. Put $c=EAB$, $d=c-1$ and
   $$
   F(A,B)=cE f(AB/c)-E f(A)-E f(B),\qquad
   T(A,B)=E[A(B-1)f'(A)]+d E[f(A)-Af'(A)].
   $$
   The test is
   $$
   F(A,B)\le T(A,B)+T(B,A)-k d. \tag{R}
   $$
   Even necessity uses only binary observations on at most four states.

## Details

**Common boundary argument.** Drop null input states and unused output symbols. Strictly positive conditional laws suffice. If $f(0)=+\infty$, a remaining conditional zero gives infinite right side. Otherwise mix each conditional law with arbitrarily little uniform noise. For prior masses $p_x>0$ all ratios lie in $[0,1/\min p_x]$, so vanishing joint output columns contribute zero in the limit by boundedness. The same continuity holds under small changes of a strictly positive prior.

**Proof of 1.** For sufficiency first take rational positive priors and channels, dense by continuity. Split each output symbol uniformly into copies to give both marginals the same uniform law on $n$ symbols, using a common denominator $n\ge2$. This preserves every ratio on copies and hence all three informations. Write $a,b$ for the two conditional rows scaled by $n$ at a random state, so $C=E[ab^T]$ is rational. Averaging (M) gives the result.

For necessity fix $C$ and let $G(a,b)$ be the left side of (M) minus the two univariate averages. On the open simplex of positive matrices $D$ of overall average 1, let $U(D)$ be the supremum of averages of $G$ over finite mixtures of $ab^T$ with barycenter $D$. Every $D$ has such a representation. Indeed, with $J$ the all-ones matrix, let $P=(1-\epsilon)I+\epsilon J/n$. For sufficiently small positive $\epsilon$, $P^{-1}DP^{-T}$ is positive with sum $n^2$. Its entries divided by $n^2$ are weights for outer products of columns of $nP$.

At barycenter $C$ the row and column averages force $Ea=Eb=\mathbf 1$. Taking mixture labels as states and rows $a/n,b/n$ as conditional laws therefore gives uniform marginals and joint law $C/n^2$. Subadditivity gives $U(C)\le0$. Mixing representations gives concavity of $U$, and it is finite everywhere. Otherwise mix an unbounded sequence at $D$ with a fixed representation of $(C-tD)/(1-t)$ for small fixed $t>0$, contradicting the bound at $C$. The supporting hyperplane theorem for finite concave functions on relatively open convex sets now gives
$$
G(a,b)\le U(ab^T)\le U(C)+\langle H,ab^T-C\rangle .
$$
Subtracting $\langle H,C\rangle J$ from $H$ gives (M). No maximizer or boundary regularity is required.

For a purely transform-based version put $f^*(s)=\sup_{x>0}(sx-f(x))$ and
$$
L_n(w)=\inf_t\{t+\overline{f^*(w-t)}\},\qquad
M_n(V)=\sup_{b\in S_n}\{L_n(Vb/n)-\overline{f(b)}\}.
$$
With the same $C,H$, (M) is equivalent to
$$
M_n(V-H)\le \langle C,f^*(V)\rangle\quad\text{for all real matrices }V
$$
with entrywise conjugation. Indeed $L_n(w)=\sup_{a\in S_n}\overline{wa-f(a)}$ (entrywise products). The supremum with $\bar a=r$ is concave in $r>0$ by mixing vectors and finite by Jensen’s upper bound $r\max_i w_i-f(r)$, so its supporting slope at 1 supplies the minimizing $t$ by unconstrained coordinatewise maximization. Finally expand each $f(a_i b_j/C_{ij})$ by its supporting lines and interchange suprema.

**Proof of 2.** Subtract $f'(1)(x-1)$ without changing the tests or informations. On a fixed positive prior, the likelihood columns $A_y=P(y\mid X)/P(y)$ have mean 1 and satisfy $\sum_y P(y)A_y=1$ pointwise. Conversely any such collection gives a channel. Similarly for $B_z$. The joint minus separate information equals
$$
\sum_{y,z}P(y)P(z) F(A_y,B_z).
$$
If (R) holds on four atoms it holds on any finite support. Freeze $c$ and maximize the difference of its sides over weights preserving the four moments of $1,A,B,AB$ on that support. The objective is linear, and an extreme maximizer has at most four positive weights by linear dependence. Averaging (R) then gives subadditivity since both $T$ terms and $d$ average to zero.

For necessity assume the binary tests on at most four states. First a corner at $r\ne1$ is impossible. Take two states with first mass $p<\min(1,1/r)$, a column $A=(r,(1-pr)/(1-p))$ of small weight $q$ and complement $(1-qA)/(1-q)$. Take equiprobable second columns $1\pm t v$ with $Ev=0$, $v$ nonconstant. For each first column $D$ the joint contribution
$$
(1+t m)E f\big(D(1+t v)/(1+t m)\big),\qquad m=EDv,
$$
is convex in $t$ by perspective convexity. For $D=A$ its right minus left derivative at zero is at least $pr|v_1-m|(f'_+(r)-f'_-(r))>0$, since $m$ is a strict weighted average. Thus symmetrization gains at least a positive multiple of $t$, while the second information is $o(t)$. This contradiction gives differentiability, hence continuity of $f'$.

Fix the binary second observation. For any column $A$ use weight $q\downarrow0$ and the same complement formula. Since
$\frac{d}{dt}F(B,1+t(A-1))|_{t=0}=T(B,A)$,
division by $q$ and passage to the limit give
$$
\sum_z P(z) K(A,B_z)\le0,\qquad K(A,B)=F(A,B)-T(B,A).
$$

To force $f''(1)$ take three uniform states, $v=(1,0,-1)$, $A=1\pm h(1,-1,0)$ for fixed $0<h<1$, and $B_z=1+t v,1-s v$ with weights $s/(s+t),t/(s+t)$. For $u\to0$,
$$
K(A,1+u v)=u\,\partial_u F(A,1+u v)|_{u=0}
-E[(A-1)f'(1+u v)]+o(|u|).
$$
Indeed the discarded terms of $T$ are $o(|u|)$ since $f(1)=f'(1)=0$. Multiply the averaged inequality by $(s+t)/(st)$. The linear terms cancel and the two signs give
$$
\mp\frac h3\left(\frac{f'(1+t)}t-\frac{f'(1-s)}{-s}\right)\le o(1).
$$
As $s,t\downarrow0$ independently the difference tends to zero, forcing a common finite limit by the Cauchy criterion.

Finally use second column $B$ of weight $q$ and complement $1-q(B-1)/(1-q)$ in the inequality for $K$. Its derivative in the second slot at 1 along $B-1$ is $T(A,B)-k d$ by the same expansion with $v=B-1$, since $E[(A-1)(B-1)]=d$. Divide by $q$ and let $q\downarrow0$ to get (R).

## Verification

First attempt. The directory was absent, the problem open and `lean_status: pending`. No paired frozen statement was found. These are unverified mathematical arguments against the written question only.

For $x\log x$ the right side of (R) minus the left is $c\log c-c+1$. For $(x-1)^2$ independent nonconstant $A,B$ give $d=T(A,B)=T(B,A)=0$ and $F=\mathrm{Var}(A)\mathrm{Var}(B)>0$. All hockey sticks $(x-\gamma)_+-(1-\gamma)_+$ with $0<\gamma\ne1$ fail by the corner argument.

For $f=|x-1|$ take prior $(s/2,s/2,1-s)$ and two conditionally independent observations each deterministic 0, deterministic 1, or fair respectively. The output pair has diagonal masses $(1+s)/4$ and off-diagonal masses $(1-s)/4$. The joint information is $s(3-s)/2+(1-s)s$ versus $2s$ separately, a violation for $0<s<1/3$. Exact arithmetic check below also varies the fair probability to $q$ with prior $(sq,s(1-q),1-s)$.

```python
from fractions import Fraction as Q
for s in (Q(1,2), Q(1,10), Q(1,100)):
    for q in (Q(1,2), Q(1,5), Q(1,10)):
        p = [s*q, s*(1-q), 1-s]
        cols = [(q, [1/q,0,1]), (1-q, [0,1/(1-q),1])]
        def E(x):
            return sum(i*j for i,j in zip(x,p))
        def dev(x):
            return E([abs(i-E(x)) for i in x])
        gap = sum(u*v*(dev([i*j for i,j in zip(a,b)])-dev(a)-dev(b))
                  for u,a in cols for v,b in cols)
        assert gap == 2*q*(1-q)*s*(1-3*s)
```

## Dead ends

A simultaneous rare-output Taylor expansion presupposes curvature at 1. The successive limits recover it, but at a corner at 1 the weak observation itself costs first order, and the complementary derivative need not be linear. I have no fixed-size test there. (M) still applies, with unbounded matrix size. No SDPI characterization is claimed.

## References

- No prior filenames for this problem. Repository search for mutual f-information, subadditive f-divergences and 2610.21231 found the symmetry-restricted discussion in `attempts/sbm-multi-community-threshold/2026-12-05-gemini-4-neon-hybrid-kl-chi2-converse.md`.
- Polyanskiy and Wu, [author book draft](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), §7.8, pp. 135–136, including TV failure and symmetric KL additivity.
- Abin and Gohari, [arXiv:2610.21231v1](https://arxiv.org/pdf/2610.21231), introduction and §II, Definition 1, Theorem 1 and Example 1. Their smooth differential test is sufficient. (R) gives both directions under differentiability at one point.
- Checked abstracts of [Abin et al.](https://arxiv.org/abs/2601.15639) on variational information, [Cruz, Calmon and Yu](https://arxiv.org/abs/2608.28556) on product-measure composition, and [Lasserre](https://arxiv.org/abs/1009.0125) on moment tests for positivity. Web searches included “mutual f-information” with “subadditivity”, “necessary sufficient”, “binary rare outputs”, “bilinear majorant” and “total variation”. I found neither criterion in the sources checked. Priority is unverified.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
