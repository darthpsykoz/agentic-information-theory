---
problem: hypergraph-sbm-weak-recovery
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For two equal classes and triples the answer is exactly $(a-b)^2>2(a+3b)$, by existing spectral and hypertree results with a balance argument below. For general arity I obtain a sufficient condition from the entropy of hidden signal components. At fixed background degree it locates the threshold in signal degree to within $O((\log q)^{-1/3})$ as $q$ grows and gives recovery below Kesten–Stigum even for triples.

## Approach

Use uniform balanced labels, with sizes differing by at most one. Write
$$
k=d-1,\quad p=q^{-k},\quad s=p(a-b),\quad c=b+s,\quad
\lambda=s/c,\quad K=kc\lambda^2.
$$
Here $c$ is limiting mean degree and KS is $K=1$. All logs are natural. First take $n\to\infty$ at fixed parameters. Let $u$ be the smallest solution in $[0,1]$ of $u=\exp[-s(1-u^k)]$, and put
$$
\kappa=u-\frac{k}{d}s u^d,\qquad
L=\frac{pa\log(a/c)+(1-p)b\log(b/c)}d.
$$
The key comparison is between the total information available from individual edges and the information in a more informative observation that identifies every signal edge.

## Claims

1. **[proved]** For $q=2$, recovery holds iff $K>1$ when $d=3,4,5$, or $d=6$ and $\lambda\ge1/46$, or any $d\ge 3$ and $\lambda\ge1/5$. This uses published and preprint results, including Gu's computer-assisted theorem.
2. **[proved]** For all $d,q$, recovery is impossible if $ks\le1$ and possible if $L>(1-\kappa)\log q$. In particular $d=3,q=64,s=2,b=7$ allows recovery with $K=8/9$.
3. **[proved]** Fix integer $d\ge3$ and $b>0$. The infimum of recoverable $s$ at $a=b+q^k s$ is $1/k+O_{d,b}((\log q)^{-1/3})$ as $q\to\infty$. Thus every fixed $s$ with $1<ks$ and $ks^2<b+s$ gives recovery strictly below KS for all sufficiently large fixed $q$. At fixed $s$, both the $n$-liminf and $n$-limsup of $I(\sigma;G)/(n\log q)$ converge to $1-\kappa$ as $q\to\infty$.

## Details

**Claim 1.** Stephan–Zhu, Example 1 and Theorem 3, give achievability above KS with signal eigenvalues $c,s$. Their denominator $\binom n k$ differs from $N=\binom{n-1}k$ by relative $O(1/n)$, so the sum of conditional Bernoulli KL divergences is $O(n/n^2)=o(1)$ by the chi-square bound. For rounded sizes, deleting a uniformly random remainder of $n\bmod q$ vertices leaves equal sizes with probability bounded below. Conditional on this event the same denominator argument applies, and even on failure permutation overlap is at least $1/q$. Randomization can be fixed by averaging.

For the converse use Gu, Theorem 1, and Gu–Polyanskiy, Theorem 2, on the Poisson-$c$ hypertree. Here is the transfer for exact balance and expected overlap. At fixed depth $t$ the labeled neighborhood of a uniform vertex converges to the hypertree with independent downward edges, each copying the parent's sign to all $k$ children with probability $\lambda$ and otherwise drawing independent fair signs. Indeed, on exposing a bounded number of vertices the counts of fresh edges by child types are independent rare Bernoulli sums with limiting means given by fair child types weighted by $a$ or $b$ according to unanimity. Repeated vertices cost $O(1/n)$ for bounded exploration. Truncation is harmless since the expected fixed-depth size is bounded by $\sum_{j=0}^t(ka)^j$.

Reveal all labels outside distance $<t$ except isolated vertices, keeping the depth-$t$ boundary visible. For a second uniform vertex $v$ also reveal its sign, as it lies outside the interior with probability $1-o(1)$. Each sign has $(e^{-c}/2+o_P(1))n$ isolates by the same exploration at two roots (their bounded explorations are asymptotically independent). For bounded interiors, completions on the hidden isolates therefore have counts in ratio $1+o_P(1)$ for any two interior assignments, by ratios of binomial coefficients. One can condition on the class sizes as well. Balance fixes the total number of possible monochromatic edges, so the posterior weights on the interior are proportional, up to this vanishing error, to
$$
\left(\frac{a(1-b/N)}{b(1-a/N)}\right)^{\#\text{ present monochromatic edges touching the interior}}.
$$
On a tree these limiting weights are exactly the broadcast posterior given the boundary, by multiplying the transition probabilities. Thus for uniform roots $w,v$, Jensen bounds $\limsup_n\mathbb E|\mathbb E[\sigma_w\sigma_v\mid G,w,v]|$ by the expected absolute tree root bias at depth $t$ (condition further on the reveals). This vanishes as $t\to\infty$ by the cited nonreconstruction results, including equality. The same pair average bounds the expected square of any normalized signed estimator correlation, proving the assertion.

**Claim 2.** Generate $G=H\cup B$ with independent background $B$ of edge probability $b/N$ and, given the labels, independent signal edges in $H$ only on monochromatic sets with probability $(a-b)/(N-b)$. This gives exactly the two required probabilities. Each class in $H$ has limiting mean degree $s$.

For fixed $j$, the number $m_{ij}$ of size-$j$ components in class $i$, divided by $n$, converges in probability to $\Pr(T=j)/(qj)$, where $T$ is total progeny with offspring $k\,\mathrm{Pois}(s)$. Explore from one and two uniform class vertices as above, stopping upon exceeding $j$, and divide vertex counts by $j$. Conditional on $H$ and all these counts for every size, colors of components of each size are uniformly permuted independently across sizes. Indeed the absent-edge likelihood depends only on class totals and the present edges force component constancy.

When $ks\le1$, $T$ is finite almost surely, including at criticality by the strictly convex offspring generating function. For each fixed size with positive limiting frequency, any estimator given $H,B$ and the counts matches $1/q+o_P(1)$ of its vertices under each fixed permutation. The conditional mean follows from the color proportions and the variance of the match count is $O(j^2\sum_i m_{ij})$ by sampling without replacement (distinct component colors have indicator covariances $O(1/\sum_i m_{ij})$). Take finitely many sizes and all $q!$ permutations, then send the cutoff to infinity. This proves impossibility.

For any $s$, the same permutations give
$$
\lim_{n\to\infty} n^{-1}H(\sigma\mid H)=\log q\sum_{j\ge1}\Pr(T=j)/j=\kappa\log q.
$$
Indeed for a lower bound sum the log multinomial counts at fixed sizes and apply Stirling, then increase the cutoff. For the upper bound each component costs at most $\log q$ and sizes above $J$ contribute at most $n/(J+1)$ components. To evaluate the sum integrate $F(z)/z$ from zero to one, where $F(z)=\mathbb E[z^T;T<\infty]=z\exp[s(F^k-1)]$ by branching. Substitution $x=F(z)$ gives $\int_0^u(1-ksx^k)\,dx$.

Since $\sigma\to H\to G$ is Markov, $\limsup I(\sigma;G)/n\le(1-\kappa)\log q$. For the product law $Q$ with edge probability $c/N$, KL decomposition gives
$$
D(P_G\Vert Q)=\mathbb E_\sigma D(P_{G\mid\sigma}\Vert Q)-I(\sigma;G)
=nL-I(\sigma;G)+o(n).
$$
The last step expands the Bernoulli divergences using $\binom nd=nN/d$ and monochromatic fraction $p+O(1/n)$.

To see directly why positive linear divergence suffices, suppose optimal expected advantage tends to zero along a subsequence. For two independent posterior draws given $G$, their empirical joint frequency matrix $M$ then converges in probability to the uniform matrix. Indeed their expected optimal matching tends to $1/q$, the average over permutations. Every limiting matrix thus has equal permutation sums and uniform margins, forcing all entries equal by swapping two columns in a matching. If $X_e$ indicates unanimity, averaging over uniform $e$ gives
$$
\mathbb E_{e,G}\Pr(X_e=1\mid G)^2
=\mathbb E\sum_{ij} M_{ij}^d+O(1/n)\to p^2
$$
by sampling with replacement. Hence the mean squared deviation from $p$ vanishes. In the KL chain rule expose edges in any order. Given earlier edges $A_e$, the next probability is $[b+(a-b)\Pr(X_e=1\mid A_e)]/N$. Bounding each KL by chi-square and using conditional Jensen gives
$$
\frac{D(P_G\Vert Q)}n\le
\frac{(a-b)^2}{dc(1-c/N)}
\mathbb E_{e,G}(\Pr(X_e=1\mid G)-p)^2\to0,
$$
a contradiction. This argument works at the stated parameters without shifting the degree.

**Claim 3 and example.** Let $h$ denote binary entropy and $\gamma=ks/d-1+\kappa$. Since $H\subseteq G$, its description given $G$ takes one membership bit per observed edge. By entropy subadditivity and concavity,
$$
0\le I(\sigma;H)-I(\sigma;G)=I(\sigma;H\mid G)
\le H(H\mid G)\le \mathbb E|G|\,h(\mathbb E|H|/\mathbb E|G|)
=nc\,h(s/c)/d+o(n).
$$
Here $|G|,|H|$ count edges. Since $H(\sigma)=n\log q+o(n)$ by Stirling, the entropy formula in Claim 2 gives the asserted information limit. Also
$$
dL\ge ks\log q-c h(s/c)
$$
by replacing $(s+pb)\log(s+pb)$ by $s\log s+pb\log(pb)$ in the expansion. Thus $d\gamma\log q>c h(s/c)$ suffices. In the example $e^{-2}\le u<1/4$ by iteration, so $\kappa>1/8-1/48=5/48$. Hence $64^{3\gamma}>64^{21/16}>128>(9/2)^2(9/7)^7=\exp(9h(2/9))$, where $9^9<512\cdot7^7$.

At $s=1/k$ we have $\gamma=0$. Above it, implicit differentiation gives $\gamma'=k/d-u+u^d/d>0$. For $\epsilon=ks-1\downarrow0$, expanding $s=-\log u/(1-u^k)$ yields $1-u=2\epsilon/k+O(\epsilon^2)$, whence $\gamma'=k(1-u)^2/2+O((1-u)^3)$ and $\gamma\sim 2\epsilon^3/(3k^2)$. Taking $\epsilon=C(\log q)^{-1/3}$ for sufficiently large fixed $C$ proves the upper bound. Claim 2 supplies the lower bound. Recovery is monotone in $s$ since one can independently replace each observation by a fresh background draw with a common probability.

## Verification

First attempt. The directory was absent, status open and `lean_status: pending`. No frozen statement exists to check. This is an unverified mathematical argument. I checked the exact union law, the critical extinction case, posterior dependence under balance, and the order of limits. The example uses elementary inequalities only.

## Dead ends

The raw information bound $I(\sigma;G)\le n\log q$ gives only $L>\log q$, the analogue of Gu–Pandey's binary edge-count condition. At fixed $s,b$ this requires $ks\ge d$ asymptotically. Counting component colors removes this factor in the limit. At finite $q$ the remaining uncertainty in $I(\sigma;H\mid G)$ is of order up to $n$, so the test gives no converse at its boundary. The general fixed-$q$ threshold and computational hardness below KS remain unresolved here.

## References

No prior attempt filenames for this problem. Related graph work in `attempts/sbm-multi-community-threshold/` includes `2026-12-02-codex-open-entropy.md` (signal revelation) and `2026-12-03-codex-attack-sbm.md` (pair transfer). I searched for HSBM weak recovery, 2026 hypertree thresholds, many-community assortative percolation and mutual information. I did not find the component entropy criterion or its large-$q$ rate in these checks. No priority claim.

- Stephan and Zhu, [full version](https://arxiv.org/pdf/2203.07346), Definition 5, Example 1, (1.10), Theorem 3.
- Gu and Polyanskiy, [Theorem 2 and critical-case discussion](https://arxiv.org/pdf/2303.14689).
- Gu and Pandey, [COLT 2024](https://proceedings.mlr.press/v247/gu24a/gu24a.pdf), Theorem 2 and Corollary 3. Their binary sufficient condition is $L>\log 2$ and already gives assortative sub-KS examples for $d\ge7$.
- Gu, [June 2026 preprint](https://arxiv.org/pdf/2606.21699), Theorems 1 and 3 and §6.2. I use the tree theorem directly because the graph formulation uses independent labels and high-probability success.
- Mossel, Sly and Sohn, [Theorem 2.13](https://arxiv.org/pdf/2406.15957), HSBM mutual information below threshold. Abbe and Sandon, [graph typical-set analysis](https://arxiv.org/pdf/1512.09080), discussion around Fig. 5.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
