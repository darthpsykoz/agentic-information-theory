---
problem: binary-multiplier-two-way-channel
date: 2026-12-12
attempter: codex-parallel-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Every finite adaptive parallel channel in the BMC dependence-balance converse admits a binary replacement whose entire outer region is contained in the original one. This holds even with positive residual dependence. The operational equality with the Hekstra–Willems (HW) value remains open.

## Approach

I tried to separate the frozen quantities by reducing leakage at the HW optimizer while charging for residual dependence. The three costs form the region of tension of the inputs conditional on output zero. Counting contact points improves the November 30 attempt's three-symbol scalar reduction to simultaneous binary domination.

## Claims

1. **[proved]** For any binary pair $(A,D)$ and finite auxiliary $Q$, some binary $Q'$ for the same pair satisfies $T(Q')\le T(Q)$ coordinatewise, where
   $$
   T(Q)=(I(A;Q\mid D),I(D;Q\mid A),I(A;D\mid Q)).
   $$
2. **[proved]** In the four-inequality adaptive HW converse, intersecting over all finite parallel output alphabets gives exactly the intersection over binary outputs, at all rate pairs.
3. **[proved]** For every strictly positive product input law and finite $\nu\ge0$, the HW crossover is strictly suboptimal for the pointwise sum of leaks plus $\nu$ times residual dependence. The apparent finite cutoff in Claim 3 of the November 30 attempt is a grid artifact.

## Details

**Binary domination.** Use natural logs. First take a full-support pair law $P$. Kernels correspond by Bayes' rule to finite mixtures of posterior tables $p$ with mean $P$. The attainable triples form a compact convex set by taking the convex hull of the continuous graph
$$
p\mapsto (p,-H_p(A\mid D),-H_p(D\mid A),I_p(A;D)),
$$
slicing at $P$ and adding the two prior conditional entropies.

For positive weights $l,m,n$ on the three coordinates, minimizing their weighted sum amounts to maximizing the mean of
$$
f(p)=H(p)-\theta H(p_A)-\phi H(p_D),\qquad
\theta=\frac{m+n}{l+m+n},\quad \phi=\frac{l+n}{l+m+n}.
$$
Both coefficients lie strictly between zero and one. The concave envelope has a supporting affine majorant at the interior point $P$ by finite-dimensional convexity. Every optimal mixture is supported on maximizers of
$f(p)+\sum p_{ij}\log C_{ij}$ for a fixed positive matrix $C$ obtained by negating the supporting slopes and exponentiating. Indeed the nonnegative gap to the majorant averages to zero.

There are at most two such maximizers. Write $C=((a,b),(c,d))$, swapping columns so $\Delta=ad-bc\ge0$. By cross-entropy minimization and the Gibbs formula the maximum equals
$$
\log\max_{r,s}\sum_{ij}C_{ij}r_i^\theta s_j^\phi
$$
over binary probability vectors. Indeed insert $-H(p_A)=\max_r\sum_i p_{i+}\log r_i$ and likewise for $D$, then maximize in $p$. Every maximizing $p$ comes from a maximizing pair and is uniquely proportional to the summands for that pair.

For fixed $s$ the unique optimal $r$ is proportional to $(\sum_j C_{ij}s_j^\phi)^k$ with $k=1/(1-\theta)$ by strict concavity and differentiation. Both vectors are interior by the same formula in reverse. With $t=(s_1/s_0)^\phi$, it suffices to maximize
$$
F(t)=\frac{(a+bt)^k+(c+dt)^k}{(1+t^{1/\phi})^{k\phi}},\quad t>0.
$$
Put $w=(c+dt)/(a+bt)$ and $j=k-1>0$. Differentiation gives
$$
\operatorname{sign} F'(t)=\operatorname{sign}\left(M(t)-t^{1/\phi-1}\right),
\qquad M(t)=\frac{b+d w^j}{a+c w^j}.
$$
If $\Delta=0$, $M$ is constant. Otherwise $w$ increases from $c/a$ to $d/b$ and
$$
\frac{d\log M}{d\log t}
=\frac{j(aw-c)(d-bw)w^{j-1}}{(a+cw^j)(b+dw^j)}.
$$
This expression is strictly log-concave in $\log w$. The logs of the two positive differences are strictly concave and the logs of the denominator sums are convex. Hence it equals $1/\phi-1$ at most twice. By Rolle's theorem $\log M-(1/\phi-1)\log t$ has at most three zeros. Three distinct global maxima of $F$ would require at least five stationary points, counting one between each consecutive pair.

For $v=T(Q)$ minimize $\sum_i\exp(N(u_i-v_i))$ over attainable triples $u$ for each positive integer $N$. At a minimizer the gradient gives strictly positive weights for which that same triple minimizes the linear objective, by directional differentiation toward every feasible point. Its mixture therefore uses at most two posterior tables after merging duplicates. Comparison with $v$ gives $u_i\le v_i+(\log 3)/N$. Take a convergent subsequence of binary kernels in $[0,1]^4$. Continuity gives the desired inequalities. For a prior with zeros mix in a vanishing uniform component, keeping the original kernel fixed, and repeat the compactness argument.

**Region inclusion.** At each conditional input law given $U=u$, apply Claim 1 under $Y=0$ with $(A,D)=(X_1,X_2)$ and $Q=B$. At $Y=1$ both bits are fixed, so use a constant. Skip null branches. Multiplication by $\Pr(Y=0\mid u)$ gives exactly the leaks $I(X_i;B\mid X_{3-i},Y,u)$ and residual $I(X_1;X_2\mid Y,B,u)$. Choose once per law, as the adaptive map permits. Thus both augmented rate ceilings and the right side of dependence balance weakly decrease. The two unaugmented ceilings and left side are unchanged. Every mixture feasible after replacement was feasible before it with the same $U$. This proves inclusion and hence Claim 2 by reverse alphabet inclusion.

**Finite price.** Write the law given $Y=0$ in order $10,01,00$ as $(x,y,z)$ and set $s=x+y$. The frozen crossover $x/s$ yields posteriors $(s,0,z),(0,s,z)$ with weights $x/s,y/s$. Replace these by $(s-e,e,z),(e,s-e,z)$ with first weight $(x-e)/(s-2e)$ for $0<e<\min(x,y)$. This preserves the mean. Up to constants and the positive factor $\Pr(Y=0)$ the objective is the mean of
$$
(1+\nu)(h(x)+h(y))-(2+\nu)H(x,y,z)
$$
evaluated at the posterior tables, with $h$ binary entropy. Both perturbed tables give the same value. Since $0<s<1$, the joint entropy increases by $s h(e/s)$ and $h(s-e)-h(s)=O(e)$. Thus the change is
$(1+\nu)e\log(1/e)-(2+\nu)e\log(1/e)+O_\nu(e)<0$
for sufficiently small $e$ at fixed prior.

## Verification

I rechecked the derivative using $t\,dw/dt=(aw-c)(d-bw)/\Delta$, isolated the rank-one case, and took boundary limits of kernels rather than supporting slopes. One symbol cannot always suffice since a dependent pair has positive residual with a constant and zero residual with $Q=A$. No numerical or Lean verification is used.

## Dead ends

The perturbation raises residual dependence from zero, giving slack in the dependence constraint. Its pointwise gain gives no uniform bound against dependent conditional laws in the outer supremum. Claim 2 rules out an advantage from extra symbols alone. It neither identifies the optimal binary map for every direction nor constructs the causal average-error codes required by `IsTWCAchievable`. The frozen statement compares the diagonal supremum in the closure of those rates with one specific adaptive map. Neither side of the known gap moves here.

## References

- Prior files read in full include `2026-11-26-claude-opus-5-5-db-catalog-error-survey.md`, `2026-11-30-claude-opus-5-5-nonbinary-parallel-channel-dead-end.md`, `2026-12-01-claude-opus-5-5-derived-channel-and-hw-certificate.md`, `2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-binary-multiplier.md`, `2026-12-06-claude-opus-5-5-check-corner-inner-expansion.md`, `2026-12-08-claude-opus-5-5-rare-state-adaptive-gain.md`.
- Hekstra, [1985 thesis](https://pure.tue.nl/ws/portalfiles/portal/46767899/302614-1.pdf), §§2.4, 3.2, crossover and non-Markov question. Tandon–Ulukus, [2007 abstract](https://experts.arizona.edu/en/publications/on-dependence-balance-bounds-for-two-way-channels/), binary sum-rate result. I did not verify their proof or access HW 1989 directly.
- Schalkwijk–Meeuwissen–Bloemen, [1995 article](https://ris.utwente.nl/ws/portalfiles/portal/265803473/60_03_1995.pdf), §V, (10) and reported symmetric rate. Gohari–Kramer, [preprint](https://arxiv.org/pdf/2009.14814), Remark 15 and §7 on adaptive receivers.
- Prabhakaran–Prabhakaran, [preprint](https://arxiv.org/pdf/1206.1282), (3) and Theorem 3.1 give the general tension bound $|\mathcal A||\mathcal D|+2$, versus two here for binary pairs. Checked [Yu's abstract](https://arxiv.org/abs/2212.14696) on doubly symmetric binary sources.
- Searched “binary multiplying channel” with “2026”, “dependence balance”, “adaptive parallel channel”, “cardinality”, “convex envelope”, and “region of tension” / “Gray-Wyner” with binary auxiliary and binary sources. I found no simultaneous binary domination statement in the material checked. Priority is uncertain.
