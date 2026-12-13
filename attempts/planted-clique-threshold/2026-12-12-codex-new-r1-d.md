---
problem: planted-clique-threshold
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I tried to beat the square-root barrier using signed graph counts admitting small tree decompositions. For every fixed exponent gap I get a matching leading-order treewidth requirement for moment separation and a sharp polynomial degree threshold with a bounded transition window. The polynomial-time hypothesis remains open.

## Approach

Use the written fixed-size model with $k=\lfloor n^{1/2-\varepsilon}\rfloor$, $0<\varepsilon<1/2$ fixed, $a=\ln(n/k^2)$ and $b=a/\ln 2$. For a space of real statistics define
$$
R=\sup_f\frac{(\mathbb E_1 f-\mathbb E_0 f)^2}
{\max(\operatorname{Var}_0 f,\operatorname{Var}_1 f)}
$$
over nonconstant members (empty supremum zero). Divergence gives successful midpoint tests by Chebyshev. In the Walsh basis on signs $X_e=2A_e-1$, restrict either the treewidth of each Fourier edge set with nonzero coefficient or its edge count (polynomial degree). Weights need not be symmetric.

## Claims

1. **[proved]** With arbitrary degree and treewidth at most $w$, $R=o(1)$ for $w\le b-2\log_2 b$, while $R\to\infty$ for $w\ge\lceil b+5\log_2 b\rceil$.
2. **[proved]** Write $R_D$ for degree at most $D$, $S_D$ for the same optimum using only null variance (projected chi-square), and $D_*=\min\{D:S_D\ge1\}$. For binary entropy $h$ in nats let $p_*$ maximize $h(p)/\sqrt p$ on $(0,1]$, $c=2p_*/h(p_*)^2$, $\rho=(1-p_*)/p_*$. Then
   $$
   D_*=c(a+\ln a)^2+O(a),\qquad
   R_D=(1+o(1))S_D,\quad S_{D+1}/S_D\to\rho
   \quad (|D-D_*|=o(a)).
   $$
   Thus $R_D\to\infty$ iff $D-D_*\to+\infty$ and $R_D\to0$ iff $D-D_*\to-\infty$.

## Details

**Common calculation.** A character on $v$ incident vertices has planted mean $(k)_v/(n)_v$ (falling factorials). By orthogonality and Cauchy–Schwarz the null-only optimum sums squared means over allowed nonempty characters. A relabeling-invariant block of $B$ graphs per $v$-set without isolates contributes
$$
W=B\binom{k}{v}^2/\binom{n}{v}\le B e^{-av}/v!,
$$
since $(k-i)^2/(n-i)\le k^2/n$ for $0\le i<k$. For $v>k$ it vanishes. For polylogarithmic $v$ the bound is accurate to relative $o(1)$ since $v^2/k=o(1)$.

Let $F$ sum these characters once each, with mean shift $\mu=B\binom{k}{v}$ and null variance $V=B\binom nv$. Fix the clique. Removing internal edges leaves orthogonal characters except when residual edge sets coincide. The conditional mean is constant. Every contributing variance pair has the same $r\ge1$ outside vertices since none is isolated. Put $t=v-r$. Let $q_r$ bound the probability of residual equality for independent uniform block members on two fixed supports with the same outsiders and arbitrary inside $t$-sets. Counting ordered pairs gives the planted variance contribution
$$
V_r\le\binom{n-k}r\binom kt^2 B^2 q_r,\qquad
V_r/\mu^2\le(1+o(1))e^{ar}(v!/t!)^2 q_r/r!.
$$
The second bound is uniform for polylogarithmic $v$. Also $V_v=B\binom{n-k}v=(1-o(1))V$.

**Treewidth.** There are at most $v![4(w+1)2^w]^v$ labeled graphs of width at most $w$. Use the elimination definition (fill remaining neighbors into a clique before deleting each vertex, with at most $w$ remaining neighbors). In reverse order start with a complete bag of $\min(v,w+1)$ vertices. Each new vertex attaches to a $w$-subset of an existing bag containing its required later neighbors, forming a child bag. This works inductively since every clique of the completion lies in a bag, including every new clique through the added vertex. Encode the ordered rooted tree by a parenthesis traversal, labels in traversal order with ordered root, and the omitted parent position per child (inherit order and append). Finally select a subset of at most $wv$ completion edges. The null-only bound therefore sums a geometric series from $v=2$ with ratio $4(w+1)2^{w-b}=o(1)$ in the lower range.

For the upper range take $w=\lceil b+5\log_2 b\rceil$, $v=w^2$. Choose $w$ hubs and allow all edges touching them. Keep graphs with hub degrees above $w$ and no isolates. Hubs are identifiable and
$B=(1-o(1))\binom vw 2^{m(v)}$, where $m(u)=\binom u2-\binom{(u-w)_+}2$. Indeed under uniform edge choices the failure probability is at most $v2^{-w}+w2^{-(v-1)}\sum_{j\le w}\binom{v-1}j=o(1)$. Bags containing the hubs and one other vertex witness width at most $w$.

Given the first character, each second hub choice leaves at most $m(t)$ free internal edges. Thus $q_r\le(1+o(1))2^{m(t)-m(v)}$. Nondecreasing increments give $m(v)-m(t)\ge r m(v)/v\ge r(w-1)$. The planted variance divided by $\mu^2$ is at most $(1+o(1))\sum_{r\ge1}(v^2 2^{b-w+1})^r/r!=o(1)$. The $r=v$ term controls null variance too.

**Degree crossover.** Put $M_u=\binom u2$. The derivative of $h(p)/\sqrt p$ has sign given by $g=2ph'-h=-p\ln p+(1+p)\ln(1-p)$. Its derivative $g'=h'-2/(1-p)$ strictly decreases, $g(0+)=0$, and $g(1/5)>0>g(1/4)$, giving a unique optimum between these points.

Sum $W$ over blocks $(v,j)$ with exactly $1\le j\le D$ edges, $2\le v\le2D$. For $p=j/M_v$, $B\le\exp(M_v h(p))$, so
$$
\ln W\le v\left[\sqrt{j/c}\,\frac{h(p)/\sqrt p}{h(p_*)/\sqrt{p_*}}-a-\ln v+1\right].
$$
For $D\sim ca^2$ the total outside any fixed neighborhood of
$(p,j/D,v/a)=(p_*,1,2/h(p_*))$ is $O(e^{-\Omega(a)})$. Indeed the first term in brackets is at most $(1-\eta)a$ there for some fixed $\eta>0$, since approaching the maximum forces the three limits by uniqueness and $j=pM_v$. There are only $O(D^2)$ blocks.

At $\sqrt{D/c}=a+\ln a-C+o(1)$ for sufficiently large fixed $C$, even inside a small neighborhood the bracket is bounded above by a negative constant. Conversely at $a+\ln a+C+o(1)$ take $j=D$ and $v$ nearest $\sqrt{2D/p_*}$. Here $p=p_*+O(1/a)$ and $B=(1-o(1))\binom{M_v}j$ since isolation costs at most $v(1-p)^{v-1}$ by sampling without replacement. Stirling gives $\ln W/v=\sqrt{D/c}-a-\ln v+O(1)$ using $M_v/v=(v-1)/2$, with error bounded independently of fixed $C$. This proves the location by monotonicity, allowing integer rounding.

For $D\sim ca^2$ retain $v/a$ in a small fixed neighborhood of $2/h(p_*)$. There $x=D/M_v$ stays strictly between zero and $1/2$, bounded away from both. The cumulative graph count through $D$ is uniformly
$$
(1+o(1))\binom{M_v}D\frac{1-x}{1-2x}.
$$
Indeed the downward binomial ratios are bounded away from one on the low side, tend to $x/(1-x)$ up to $o(1)$ at each fixed offset, and isolation loss there is negligible. Thus for any small fixed $\delta>0$, shrinking the neighborhood first, the retained cumulative ratios from $D$ to $D+1$ are within $\delta$ of $\rho$. For some $\gamma>0$ this gives
$$
(\rho-\delta)S_D-e^{-\gamma a}\le S_{D+1}
\le(\rho+\delta)S_D+e^{-\gamma a}.
$$
At the crossing $1\le S_{D_*}\le\rho+o(1)$. Iterating the upper inequality forward and rearranging it backward over $o(a)$ steps yields $|\ln S_D|=o(a)$ throughout the claimed window (the accumulated additive errors remain exponentially small). Hence the ratio tends to $\rho$.

**Planted variance in the window.** Retain blocks in a sufficiently small fixed neighborhood of the three limits. For $1\le t\le v/2$, at most $2^{M_t}$ completions per second support give $q_r\le2^{M_t}/B$, hence
$$
V_r/V\le(1+o(1))v^t e^{-at}2^{M_t}/(t!)^2\le e^{-\Omega(at)}
$$
since $a/v$ is near $h(p_*)/2>\ln(2)/4$.
For $1\le r<v/2$, align the inside sets by any bijection fixing their intersection. Residual equality implies agreement on all $M_v-M_t$ positions touching outsiders, even when the inside sets differ. Generate two independent Bernoulli-$p$ graphs and condition each on exactly $j$ edges and no isolates. Each conditioning costs $O(v)$ by Stirling and the isolation bound. Therefore
$$
q_r\le O(v^2)\exp[-H_2(p)(M_v-M_t)],\qquad H_2(p)=-\ln(p^2+(1-p)^2).
$$
Now $M_v-M_t\ge r(3v/4-1/2)$ and $3H_2(1/5)>2h(1/4)$ by direct substitution. Both entropies increase up to $1/2$. The common bound gives $V_r/\mu^2\le e^{-\Omega(ar)}$, absorbing $v^{2r}$ and the conditioning cost.

Sum the retained $F$'s weighted by $\mu/V$. The mean shift and null variance both equal the retained mass $(1-o(1))S_D$. Terms wholly outside the clique remain orthogonal across blocks and contribute at most this variance. All mixed terms together have negligible variance by Cauchy–Schwarz over $O(D^2)$ blocks, since per weighted block it is at most $e^{-\Omega(a)}(W+W^2)$ and $S_D=\exp(o(a))$. This proves optimality since $R_D\le S_D$. Monotonicity, the fixed-offset ratios and the crossing bounds give both iff statements, including oscillating degree sequences.

## Verification

First attempt. The directory was absent, status open, and `lean_status: pending`. No paired frozen Lean statement was found, so only the written model was checked. I rechecked the floor via the exact falling factorials, disjoint and identical inside supports in the collision bound, and the all-outside variance separately. No independent review or numerical evidence.

## Dead ends

The fixed-width speedup fails for moment separation even allowing every size and arbitrary weights. The successful construction uses growing width, and direct enumeration already visits $\binom nw$ hub choices. The degree construction likewise gives no polynomial-time evaluation. The lower bounds cannot exclude a successful threshold with rare extreme outliers spoiling the moments, much less an arbitrary efficient test. I found no worst-case reduction closing this gap.

## References

- No prior attempt filenames. Related local hits include `problems/spiked-tensor-pca-threshold.md`, `problems/sparse-pca-computational-gap.md` (cross-references) and `hypotheses/low-degree-chi-square-free-energy-computational-gap.md` (its $D^*$ convention, without assuming its barrier law).
- D. Kunisky and S. Mao, https://arxiv.org/pdf/2609.24780 (Sept. 2026), §§1.4–1.5, 3.1.3–3.1.4, especially Theorems 1.7 and 3.7. They give fixed-width algorithms at constant times $\sqrt n$ and strong separation for sufficiently rich families satisfying a connectivity condition at some exponent gap. Here the width grows, the converse covers arbitrary Fourier weights, and the degree calculation optimizes over all supports for each fixed gap.
- A. S. Wein, https://arxiv.org/pdf/2506.10748, Definition 3.6, Theorem 3.7 and ensuing discussion (survey, binomial planting, lower bound $o((\log n/\log\log n)^2)$). J. Mardia, K. A. Verchand and A. S. Wein, https://proceedings.mlr.press/v247/mardia24a.html (COLT 2024 abstract, nonadaptive partial observation).
- Web searches included “planted clique 2026 polynomial time breakthrough hardness”, “planted clique sharp low-degree log squared detection”, “planted clique degree complexity” and “planted clique sharp low-degree likelihood ratio entropy”. Also checked the abstract of I. Choi, P. Patil and A. Rinaldo, https://arxiv.org/abs/2610.41995 (polynomial-order Gaussian thresholds and model transfer). I did not locate these two windows in the checked material. No priority claim.
