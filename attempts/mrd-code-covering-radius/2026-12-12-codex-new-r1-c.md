---
problem: mrd-code-covering-radius
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

No parameters permit $\rho>n-k$. The known maximality bound answers that question but leaves smaller radii undetermined. I derive a uniform estimate for the fraction of matrices far from any MRD code, yielding the exact spectrum $\{n-k\}$ even below the first-moment threshold in a growing range.

## Approach

View matrices as maps $V=\mathbb F_q^n\to\mathbb F_q^m$ and choose a uniform matrix $A$. Count $t$-spaces on which $A$ agrees with a codeword. Restrict inclusion-exclusion to families forming a direct sum, where independence is exact. Bound the cost of omitted families by exposing just one additional space.

## Claims

1. **[proved]** For all stated parameters, even without additivity, $\rho\le n-k$, with equality attainable.
2. **[proved]** For $m>n$, $k<t\le n$, put $Q=q^m$, $N={n\brack t}_q$ (the number of $t$-spaces), $\lambda=NQ^{k-t}$, and $L=n$ if $t=k+1$, otherwise $L=\min(n,m-n)$. For every integer $1\le R\le L/(2t^2)$,
   $$
   \left|\Pr[\min_{B\in\mathcal C}\operatorname{rank}(A-B)>n-t]-e^{-\lambda}\right|
   \le 2\lambda^R/R!+(6+4\lambda)e^\lambda q^{-L/2}.
   $$
3. **[proved]** If $R=\lfloor L/(2t^2)\rfloor\ge6$ and $\lambda\le R/4$, every such code has $\rho\ge n-t+1$. For $t=k+1$ this forces the singleton spectrum $\{n-k\}$. For fixed $q,k$ and integer $c$, at $m=t(n-t)+c$ with $t=k+1$, the fraction at distance $n-k$ tends uniformly over codes to
   $$
   \exp\left(-q^{-c}\bigg/\prod_{i=1}^t(1-q^{-i})\right).
   $$

## Details

**Claim 1.** Restriction to any $k$-space is injective on $\mathcal C$ by distance $n-k+1$, hence bijective by size. Matching $A$ there suffices. A uniform codeword thus has independent uniform values on any list of at most $k$ independent vectors. For attainment embed $V$ in $\mathbb F_Q$ and restrict the maps $\sum_{i=0}^{k-1}a_i x^{q^i}$ with coefficients in $\mathbb F_Q$. The polynomial root bound gives kernel dimension at most $k-1$ for nonzero differences, hence an MRD code by Singleton. The map $x^{q^k}$ has distance at least $n-k$ by the same argument.

**Claim 2.** Call a $t$-space good if it admits agreement. Its probability is $p=Q^{k-t}$ by injectivity. The event in the claim is absence of good spaces by rank-nullity. Let $Y_s$ count unordered direct-sum families of $s$ good spaces, $Y_0=1$. Put $\epsilon=q^{-L/2}$. For $s\le R$,
$$
0\le\lambda^s/s!-\mathbb E Y_s\le 2s\epsilon\,\lambda^s/s!.
$$
Indeed, for $s$ independent uniform choices the probability of failing directness is at most $2s\epsilon$. A uniform $t$-space meets a fixed $a$-space nontrivially with probability at most $(q^a-1)(q^t-1)/(q^n-1)\le2q^{a+t-n}$ by counting common nonzero vectors. Here $a+t\le st\le L/2$. On a direct sum the agreement events are independent.

For $1\le s<R$ let $Z_s$ count such families with one distinguished additional good space $W$ outside the family meeting its sum $S$ nontrivially. We show
$$
\mathbb E Z_s\le(6+2\lambda)\epsilon\,\mathbb E Y_s.
$$
Choose a uniform ordered direct family and condition on goodness. Its distribution stays uniform since the conditioning has probability $p^s$. On each summand the restriction of $A$ comes from an independent uniform codeword $B_i$. Values on a complementary basis remain independent uniform. Write $j=\dim(W\cap S)$.

- For $1\le j\le k$, exactly $Q^{k-j}$ codewords fit the intersection, giving probability $p$ after extension. Such spaces contribute at most $2\lambda\epsilon$ since $(s+1)t\le Rt$.
- For $k<j<t$, at most one codeword fits, giving probability at most $Q^{-(t-j)}$. Choosing a basis of the intersection and extending it bounds the count by $q^{jst+(t-j)n}$. Summing gives at most $q^{st^2}\sum_{h\ge1}q^{-h(m-n)}\le2\epsilon$ when this case occurs.
- For $W\subseteq S$, realize the family by a uniform injection $F:(\mathbb F_q^t)^s\to V$ on the coordinate blocks. There are at most $q^{st^2}$ choices of the abstract $t$-space $T=F^{-1}W$, excluding blocks. We bound its agreement probability averaged over $F$ and the $B_i$.

Write $P_i$ for block projections on $T$ and $F_i$ for block embeddings. On $T$ the map is $\sum_i B_i F_i P_i$. If all projection ranks are at most $k$, the summands come from independent uniform maps on the projected spaces. Their sum is uniform since every map on $T$ extends to the direct sum of those spaces. This gives probability $p\le q^{-n}$.

Otherwise relabel so $\operatorname{rank}P_1>k$ and $P_2\ne0$, possible since $T$ is not a block. Choose a functional $\ell$ on block two nonzero on $P_2T$, and $v\in T$ with $\ell(P_2v)=1$. On $\ker(\ell P_2)$ in $T$ the first projection still has rank at least $k$. Select $k$ vectors there with independent first projections. Expose $F$ on all other blocks and on $\ker\ell$ in block two. The remaining image $x=F_2P_2v$ is uniform outside the exposed $(st-1)$-space.

The values at the selected vectors determine a unique candidate codeword $D$. Conditional on the exposed embedding and all $B_i$ except $B_1$, these values are uniform by Claim 1, so $D$ is uniform and independent of $B_2$ given the exposed embedding. After also fixing $B_1$, agreement at $v$ requires $(B_2-D)x=b$ for a fixed $b$. Its probability is bounded by $|\ker(B_2-D)|/(q^n-q^{st-1})$. Averaging the numerator gives $1+(q^n-1)/Q$ by testing each nonzero vector. Thus the probability is at most $4q^{-n}$, including $D=B_2$. All internal spaces together contribute at most $4q^{st^2-n}\le4\epsilon$, proving the estimate for $Z_s$.

Finally, $\sum_{s=0}^{R-1}(-1)^sY_s$ differs from the indicator of no good space by at most $Y_R+\sum_{s=1}^{R-1}Z_s$. Indeed, if there is a good space, fix one and pair families by toggling it. An unpaired family either extends directly to size $R$ or fails directness upon insertion. Taking expectations, replacing direct counts by $\lambda^s/s!$, and using the Taylor remainder $\lambda^R/R!$ proves the bound.

**Claim 3.** Divide the error by $e^{-\lambda}$. Using $R!\ge(R/e)^R$ and $L\ge8R$ bounds the ratio by
$$
2(e^{5/4}/4)^R+(6+R)e^{R/2}2^{-4R}
<2(7/8)^R+(6+R)8^{-R}<1
$$
for $R\ge6$. The limit follows from the Gaussian binomial product and Claim 2 with maximal $R$. More generally for fixed $q,k$, $t=k+1$, the criterion works for all sufficiently large $n$ with $m\ge t(n-t)-\log_q n+C_{q,k}$ for a sufficiently large constant, since $\lambda\le q^{t(n-t)-m}/\prod_{i=1}^t(1-q^{-i})$.

## Verification

First attempt. The directory was absent and searches for MRD codes and rank metric in problems, attempts and Lean modules found no paired proof or related attempt. The problem has `lean_status: pending`, so no frozen statement was available for comparison or verification. I checked the conditioning order, $s=1$ (no internal extra space), and $k=n-1$ (radius one by Claim 1 and properness, with no truncation required). No numerical evidence or independent review is claimed.

## Dead ends

Adding a point at distance $\ge d$ would violate Singleton. The proposed equivalence presupposes a lower bound that needs proof. Even the stated square equality fails by Byrne–Ravagnani's binary $4\times4$ example with $d=4,\rho=2$. That example alone says nothing about strict deficits for $m>n$.

The union bound requires $\lambda<1$ to force a missed point. At $t=k+1$, $m=t(n-t)$ its limiting mean for fixed $q,k$ exceeds one. Even the expected number of codewords at distance exactly $n-t$ tends to the same value (multiply $\lambda$ by $\prod_{i=0}^{n-t-1}(1-q^{i-m})$ for injectivity on the quotient). The direct-sum estimate loses control when $R$ is small or $\lambda$ too large. The full rectangular spectrum below $n-k$ remains undetermined here.

## References

- No earlier attempt filenames. Local statement in [mrd-code-covering-radius.md](../../problems/mrd-code-covering-radius.md).
- Gadouleau and Yan, [Packing and Covering Properties of Rank Metric Codes](https://arxiv.org/pdf/cs/0701098), §§II–III and Corollaries 8–9, maximality and Gabidulin comparisons.
- Byrne and Ravagnani, [Covering Radius of Matrix Codes Endowed with the Rank Metric](https://arxiv.org/pdf/1608.08755), §6, Corollary 33 and Example 34. Claim 1's upper bound is explicit there.
- Gruica, Ravagnani, Sheekey and Zullo, [Generalised Evasive Subspaces](https://arxiv.org/pdf/2207.01027), v2, §6, Proposition 6.5 through Theorem 6.7. For $k=1$ their incidence count at full graph dimension needs $\lambda<1$ for positivity. Claim 3 also covers growing $\lambda$ and arbitrary $k$ in its range.
- Marino, Neri and Vallefuoco, [Covering radius of rank-metric codes via covering lifts and clubs](https://arxiv.org/pdf/2610.11926), v1, introduction and main results there, concerning extension-field-linear codes.
- Web searches included “MRD codes covering radius smaller than d-1”, “MRD covering radius scattered”, “MRD Poisson deep holes rank metric” and “MRD codes covering radius lower bound evasive”. I found no matching direct-sum estimate in the material checked. No priority claim.
