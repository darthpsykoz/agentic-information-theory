---
problem: constant-weight-code-rate
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

The proposed universal equality is false, as already shown by Zinov'ev and Ericson in 1987. I derive a uniform sparse regime where even the liminf beats Johnson GV, determine the gap there to additive $o(\omega t)$ in a subregime, and bound how far heterogeneous concatenations can go using only block minimum distances. The exact rate in general remains open.

## Approach

Write $\delta=2\omega(1-t)$, so $\omega<t<1$ and the allowed pairwise intersection is about $t$ times the weight. Compare packing of subsets with one-hot encoding of algebraic-geometric codes. To test whether richer inner codes can close the residual gap, allow different alphabets at every coordinate and puncture the outer code subject to a weighted distance budget.

## Claims

Use natural logs, $L=\ln(1/\omega)$, and let $S_+,S_-,J$ denote respectively the catalog rate, its liminf analogue and Johnson GV, each multiplied by $(\ln 2)/\omega$ (nats per one). Put
$$
F(t)=-t\ln t-2(1-t)\ln(1-t)-t.
$$

1. **[proved]** For every prime $p$ with $p^2\le1/\omega$,
   $$
   (t-1/(p-1))\ln(p^2)\le S_-\le S_+\le tL+t+(1-t)\ln(1-t).
   $$
   For example $\omega=\delta=1/101^2$ gives $S_->J$. For every fixed $\epsilon>0$ and $0<b<1$ with $F(b)>0$, this strict inequality holds throughout $(2+\epsilon)\sqrt\omega\le t\le b$ for all sufficiently small $\omega$.

2. **[proved]** If $\omega\to0$, $t\to0$ and $\sqrt\omega L=o(t)$, then
   $$
   S_\pm=tL+o(t),\qquad S_\pm-J=t\ln(1/t)+t+o(t).
   $$
   In particular for $t=\omega^\alpha$, $0<\alpha<1/2$, the rate divided by Johnson GV tends to $1/(1-\alpha)$.

3. **[proved]** Partition length $n$ into blocks of lengths $m_i$, each with a binary inner alphabet of size $Q_i$, constant weight $b_i$ and minimum distance $2r_i$ (take $r_i=0$ for singletons). Let $W=\sum b_i=\lfloor\omega n\rfloor$ and $\max_i\ln Q_i=o(n)$. Allow any outer code $C$ satisfying
   $$
   2\sum_{i:x_i\ne y_i}r_i\ge\lfloor\delta n\rfloor\qquad(x\ne y\in C).
   $$
   With $f_n=W^{-1}\sum_{b_i\ge2}b_i$, for fixed parameters,
   $$
   \frac{\ln|C|}{W}\le tL-t f_n\left(\frac{1-t}{2}L-1\right)+o(1).
   $$
   Thus for fixed $0<t<1$ the best asymptotic rate per one certified this way is $tL+o(1)$ as $\omega\to0$. Any family within $o(1)$ of this value must have $\limsup_n f_n=o(1/L)$ as $\omega\to0$ if its rates attain that accuracy in liminf.

## Details

**Lower and upper bounds.** Set $w=\lfloor\omega n\rfloor$, $D=\lceil\lfloor\delta n\rfloor/2\rceil$ and $k=w-D+1$. Eventually $1\le k\le w$ and $k/w\to t$. No two supports share a $k$-subset, so $A\le\binom nk/\binom wk$. Stirling gives $S_+\le h(\omega t)/\omega-h(t)$, where $h$ is entropy in nats. Use $h(u)\le u\ln(1/u)+u$.

For every large $w$, choose the least prime $\ell\ne p$ above $12(w+1)/(p-1)$. The prime number theorem gives $\ell\sim12w/(p-1)$ for fixed $p$. By Randriam's Lemma 5, $X_0(\ell)$ over $\mathbb F_{p^2}$ has genus $g\le(\ell+1)/12$ and at least $(p-1)(\ell+1)/12\ge w+1$ rational points. Reserve one point $P$ and evaluate the Riemann–Roch space of $(k-1)P$ at $w$ others. Its dimension is at least $k-g$, and distinct functions agree at most $k-1$ times by the degree of the pole divisor of their difference. Thus evaluation is injective. Replace each symbol by its distinct unit vector of length $p^2$ and pad with zeros to $n$. The weight is $w$ and distance at least $2D$. This proves the liminf assertion, including when the lower estimate is vacuous.

**Comparison.** Put $x=1-t$ and $u=x\omega/(1-\omega)$. Writing $h(z)=z\ln(1/z)+z+e(z)$ gives $-z^2\le e(z)\le0$ from $z\le-\ln(1-z)\le z/(1-z)$. Hence
$$
J=tL-F(t)-x\ln(1-\omega)+
\frac{e(\omega)-(1-\omega)e(u)}{\omega}
=tL-F(t)+O(\omega)
$$
uniformly, with upper error at most $(x+x^2)\omega/(1-\omega)\le2\omega/(1-\omega)$. At $p=101$, $\omega=p^{-2}$ and $t=1/2$, $F(t)=\tfrac32\ln2-\tfrac12>1/4$, while $L/100<1/10$ and $2\omega/(1-\omega)<1/100$. Here $\ln2>1/2$ by integration and $101<e^5$ by the exponential series.

Now use the largest prime $p\le\omega^{-1/2}$. By the prime number theorem $a=L-\ln(p^2)=o(1)$ and $\ln(p^2)/(p-1)\sim\sqrt\omega L$. Thus
$$
S_- - J\ge F(t)-at-\ln(p^2)/(p-1)-2\omega/(1-\omega).
$$
The right side is concave in $t$, so check the endpoints. At $b$ it tends to $F(b)>0$. At $t=(2+\epsilon)\sqrt\omega$, use $F(t)=t\ln(1/t)+t+O(t^2)$ to obtain $(\epsilon/2+o(1))\sqrt\omega L$. This proves Claim 1. Under Claim 2's assumptions the lower loss $at+\ln(p^2)/(p-1)$ is $o(t)$ and the upper excess $t+(1-t)\ln(1-t)$ is $O(t^2)$. Substitution gives both expansions and the ratio.

**Weighted puncturing.** Let $\rho=(D-1)/W$, $s=1-\rho$, $X=n/W$. Eventually $0<\rho<1$. Puncturing blocks of total cost $\sum r_i\le D-1$ leaves an injective projection. Maximize the discarded sum of $\ln Q_i$ subject to this cost, first fractionally. Sorting by decreasing value per cost and taking a prefix, with at most one split block, is optimal by exchange (discard zero-cost blocks freely). Rounding down loses at most $\max_i\ln Q_i$. In particular the feasible fractions $\min(1,\rho b_i/r_i)$ give
$$
\ln|C|\le \sum_{r_i>0}(1-\rho b_i/r_i)_+\ln Q_i+\max_i\ln Q_i.
$$

For one summand write $b=b_i,r=r_i,v=m_i/b$. At $b=1$ it is at most $s\ln v$. For $b\ge2$ it is at most
$$
s b A(\ln v+1),\qquad A=1-\rho/2.
$$
Indeed, subset packing with $j=b-r+1$ gives $Q_i\le\binom{m_i}j/\binom bj\le(ev)^j$ using $\binom bj\ge(b/j)^j$. A positive term requires $r>\rho b$. For $r\ge2$, $r-1\ge r/2$ gives $j\le Ab$ and the multiplier is at most $s$. For $r=1$, $(1-\rho b)_+\le sA$ directly.

Use $\ln v\le\ln X-1+v/X$ for unit weights. For heavier blocks,
$$
A(\ln v+1)-v/X\le A\ln(AX)\le A\ln X
$$
by maximizing at $v=AX$. These estimates also bound zero contributions from singleton alphabets of positive weight since $\ln X-1+v/X\ge\ln v\ge0$. Summing with $\sum_{b_i>0}m_i\le n$ yields
$$
\ln|C|\le sW\big[\ln X-f_n((\rho/2)\ln X-1)\big]+\max_i\ln Q_i.
$$
Taking $n\to\infty$ proves Claim 3. The one-hot construction satisfies its hypothesis with $f_n=0$ and comes within $at+\ln(p^2)/(p-1)=o(1)$ of $tL$ in the sparse limit.

## Verification

First attempt. The directory was absent and the problem open. The catalog has `lean_status: pending` and I found no frozen statement, so all checks concern the written question only. I checked odd distance rounding, spare evaluation points, arbitrary zero padding, singleton blocks and the one-block rounding loss. The order of limits is $n\to\infty$ first. No numerical experiment or formal verification is used.

## Dead ends

For fixed $t$, subset packing leaves a positive allowance $t+(1-t)\ln(1-t)$ above the one-hot leading term. Claim 3 blocks recovering any constant part of that allowance by varying inner codes under the stated distance test. Actual symbol-pair distances may exceed block minima, and a single exponentially large alphabet defeats the rounding estimate. The general rate, equality of the two limits at fixed parameters and the range of strict GV improvement outside the proved region remain undetermined here.

## References

- No prior file for this problem. I checked `attempts/gilbert-varshamov-binary/2026-12-03-codex-attack-gv.md` for the related Caro–Wei obstruction. Its complete type classes and neighborhood sums differ from the arbitrary outer codes and minimum-distance test here.
- [Zinov'ev and Ericson, 1987](https://www.mathnet.ru/eng/ppi769), abstract, and [Fu, Vinck and Shen, 1998](https://www.uni-due.de/imperia/md/content/dc/fu-1998.pdf), Construction A and indexed p. 6 discussion of the one-hot TVZ improvement. These predate the catalog equality question.
- [H. Randriam, Lemma 5, equations (22)–(23)](https://arxiv.org/pdf/1801.01055) for the modular curve estimates.
- I searched for “constant-weight codes” with “TVZ”, “Zinoviev Gilbert asymptotic”, “optimal inner code”, “sparse Johnson bound” and “2026”. I checked the abstracts of [Alrabiah and Guruswami](https://arxiv.org/abs/2608.09347) and [Akhiiarov et al.](https://arxiv.org/abs/2609.23869) on upper bounds, [Cohen and Manket](https://eccc.weizmann.ac.il/report/2026/272/) on alphabet restriction and [Liu and Shangguan](https://arxiv.org/abs/2401.00733) on fixed parameters. I did not find the mixed-block penalty or uniform gap formulation in these checks. I make no priority claim or claim of improving general upper bounds.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
