---
problem: sparse-pca-computational-gap
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I tried to replace exhaustive search by adaptive projections followed by polynomial statistics. Throughout the stated gap I get an unconditional total variation bound for this strategy, allowing arbitrary postprocessing and polynomially growing degrees. General polynomial-time hardness remains open.

## Approach

Use the written $p=n$, $k=\lfloor n^\alpha\rfloor$, $\lambda=n^{-\gamma}$ and strict exponent inequalities. Write the data as $Z$ or $Z+S$ with $Z$ standard Gaussian in $\mathbb R^{n^2}$ and $S=\sqrt\lambda\,g v^\top$ independent of $Z$, with $g$ an independent standard Gaussian in $\mathbb R^n$. This gives exactly the shared-spike covariance model. Put
$$
A=\log(n/k^2),\qquad m=k^2/(n\lambda^2),\qquad M=(m A^3)^{-1/4}.
$$
Here $A\asymp\log n$ and $m=n^{2\alpha+2\gamma-1}(1+o(1))$ grows polynomially. The idea is to control the projection of the shift onto the span of the statistic gradients *along the whole interpolation*. Gaussian rotations then bound the change of any bounded decision function.

## Claims

1. **[proved]** The exhaustive signed scan succeeds.
2. **[proved]** Allow $q$ adaptive scalar linear measurements of the data, then one batch of real polynomials in all data entries chosen from that transcript, with sum of degrees at most $D$. For arbitrary measurable choices, the joint transcript laws under the two hypotheses have total variation distance
   $$
   O\big(\sqrt{q\lambda/n}+DM\big).
   $$
   This holds even appending $(g,v)$ to the final transcript, drawn independently of the data under the null and hidden during measurement. Thus for $q=o(n/\lambda)$ and $D=o((m A^3)^{1/4})$ every decision has error sum $1+o(1)$. Independent randomization is allowed.

## Details

**Scan.** Reject if any candidate unit spike $w$ has $\|Xw\|^2/n>1+\lambda/2$. Under the null the chi-square Chernoff bound gives error at most $2^k\binom nk e^{-c n\lambda^2}=o(1)$ since $1-2\gamma>\alpha$. Under planting the true direction gives $(1+\lambda)\chi_n^2/n$ and the missed detection probability is $o(1)$.

**Shift moments.** We first prove the polynomial bound for $Z+S$ versus $Z$, also allowing replacement of $S$ by any fixed orthogonal projection of it (including restriction to that subspace), and padding by zero coordinates with fresh standard noise. Keep the name $S$. Its covariance is bounded by $(\lambda/n)I$ by the signs. For $1\le j\le n$, define $b_j=\|\mathbb E S^{\otimes 2j}\|_F^{1/(2j)}$. Then
$$
b_j\le C M j\, w_j,\qquad w_j=\min(j/A,A/j)^{1/4}.
$$
Indeed projection contracts tensor norms. Before projection $b_j^{4j}=\mathbb E\langle S,S'\rangle^{2j}$ for an independent copy. The $L^{2j}$ norm of $g^\top g'$ is at most $C\sqrt{nj}$ by conditioning on $g$ and using $\mathbb E\|g\|^{2j}=\prod_{i<j}(n+2i)$ starting at $i=0$. The support intersection size $T$ bounds $k|v^\top v'|$ and satisfies $\mathbb E\binom Tl=\binom kl^2/\binom nl\le e^{-Al}/l!$, hence $\mathbb E e^{AT}\le e$. On $T\ge1$ use $T^{2j}\le (4j/(eA))^{2j}e^{AT-A/2}$. Thus
$b_j\le C m^{-1/4}j^{3/4}A^{-1/2}e^{-A/(8j)}$, giving the display. In particular, contracting any tensor $B$ against $j$ copies of $S$ has root mean square norm at most $b_j^j\|B\|_F$, by flattening the moment tensor and bounding operator norm by Frobenius norm.

**Relative derivatives.** For a nonzero vector polynomial $U$ of degree at most $D\ge1$ and standard Gaussian $Z$,
$$
\Pr(\|\nabla U(Z)\|_F>u\|U(Z)\|)\le CD/u.
$$
Here is a rotation proof with the linear dependence on degree. For scalar $f$, rotate $Z$ with an independent copy $Y$ and write $h(\theta)=f(Z\cos\theta+Y\sin\theta)$. Almost surely it is a nonzero trigonometric polynomial. Factoring $z^D h$ on $z=e^{i\theta}$ gives $|h|=c\prod_{\ell\le 2D}|1-a_\ell z|$ with $|a_\ell|\le1$ by reflecting roots as needed. Thus $h'/h$ is half the imaginary part of $H(z)=\sum_\ell(1+a_\ell z)/(1-a_\ell z)$ away from zeros. Since $\Re H\ge0$ in the disk, $\Re(H/(u+H))$ is nonnegative, bounded by one and at least $1/2$ when $|H|\ge u$. Its circular mean is at most $2D/u$ by evaluation at zero and radial limits. Rotation invariance gives the tail bound for $|\nabla f(Z)\cdot Y|/|f(Z)|$. Apply this to $f=a\cdot U$ with independent standard Gaussian $a$. Conditional on $Z$, $a^\top\nabla U\,Y$ has second moment $\|\nabla U\|_F^2$ and fourth moment at most nine times its square by Gaussian conditioning. With constant probability its absolute value exceeds half its RMS while $|a\cdot U|\le 20\|U\|$ by Paley–Zygmund and Markov, proving the bound (zero derivative is trivial).

Consequently there is a random $K=K(Z)\ge1$ with $\Pr(K>x)\le C/x$ for $x\ge1$ such that simultaneously for $1\le j\le\deg U$,
$$
\|\nabla^j U\|_F\le (CDK/w_j)^j\|U\|.
$$
Indeed let $R_i=\|\nabla^{i+1}U\|_F/(D\|\nabla^iU\|_F)$ up to degree minus one, zero thereafter. Denominators used are nonzero almost surely. For dyadic $L\ge1$, $(L^{-1}\sum_{i<L}\sqrt{R_i})^2$ has tail at most $C/x$ at $x\ge1$. Indeed the expected excess of each square root above $\sqrt x/2$ is $O(1/\sqrt x)$ by integration, so apply Markov to the average excess. Take $K$ as the maximum of one and these quantities weighted by $w_L$ since $\sum_L w_L=O(1)$ over dyadic $L$. Apply AM–GM to the first $j$ square roots using $j\le L<2j$.

**Moving gradient span.** Drop constant outputs and write the remaining polynomial map as $F=(f_1,\ldots,f_r)$. We may assume $1\le r\le D$ and $DM$ small, hence $D+1\le n$. Add $\varepsilon$ times separate fresh Gaussian coordinates to the outputs, regarding this as part of $F$ on the padded space. This gives full row rank everywhere. Use
$$
U=\nabla f_1\wedge\cdots\wedge\nabla f_r,\quad
U(Z+tS)=\sum_{j\ge0}t^j U_j,\qquad
P_t=\text{orthogonal projection onto the gradient span at }Z+tS.
$$
Here $\deg U\le\sum_i(\deg f_i-1)\le D$ and $U_j=\nabla^j U(Z)[S^{\otimes j}]/j!$. Use orthonormal coordinate wedges. Interior multiplication $\iota_s$ deletes one factor with alternating signs weighted by its inner product with $s$. Thus $\|\iota_s U(Z+tS)\|=\|P_t s\|\|U(Z+tS)\|$ by choosing an adapted orthonormal basis. Polarization gives entries of $P_t$ as ratios of polynomials of degree at most $2D$ with denominator $\|U(Z+tS)\|^2$.

Let $Q=I-P_0$. Conditional on $Z$, the root mean squares of $\|U_j\|$ and $\|\iota_{QS}U_j\|$ for $j\ge1$ are bounded respectively by
$$
\frac{\|\nabla^j U\|_F}{j!} b_j^j,\qquad
\frac{\sqrt j\,\|\nabla^j U\|_F}{j!} b_{j+1}^{j+1}.
$$
For the latter, each derivative wedge has at most $j$ factors outside the original span after expansion in an adapted basis, since at most $j$ gradients can be differentiated. Summing squared contractions over an orthonormal basis of the complement therefore counts each squared wedge coefficient at most $j$ times. Apply the tensor bound with one extra slot for $QS$. This avoids a loss growing with $r$. Using $j!\ge(j/e)^j$ and $w_{j+1}\le 2w_j$, the bounds are at most $\|U_0\|(CDKM)^j$ and $M\|U_0\|(CDKM)^j$ respectively, absorbing polynomial factors in $j$.

Take the event $G$ defined by
$$
\|P_0 S\|\le M,\qquad
\sum_{j\ge1}2^j\big(\|U_j\|^2+M^{-2}\|\iota_{QS}U_j\|^2\big)\le\|U_0\|^2/4.
$$
The first failure costs at most $r\lambda/(nM^2)=O(DM)$ since $\lambda/n\le M^3$ eventually. For the second, when $DKM$ is sufficiently small sum the geometric series and use Markov, otherwise use one. The resulting expectation of $\min(1,C(DKM)^2)$ is $O(DM)$ by the tail of $K$. On $G$, Cauchy–Schwarz with $\sum_{j\ge1}2^{-j}=1$ gives $\|U(Z+tS)\|\ge\|U_0\|/2$ and $\|\iota_{QS}U(Z+tS)\|\le M\|U_0\|/2$ since $\iota_{QS}U_0=0$. Hence $\|P_t S\|\le2M$ for all $0\le t\le1$.

**Total variation.** Fix the latent variables and a smooth compactly supported test $\phi$ bounded by one on the output space. Write $h(Z)=\phi(F(Z+tS))$, $u=P_tS$. Then $\partial_t h=\nabla_Z h\cdot u$. With independent standard Gaussian $Y$ and $c=\mathbb E[N^2\mathbf1_{|N|\le1}]$ for standard normal $N$,
$$
c\,\mathbb E_Z[\mathbf1_G\partial_t h]
=\mathbb E_{Z,Y}\big[(\nabla_Z h\cdot Y)\,\mathbf1_G\,
(Y\cdot u)\mathbf1_{|Y\cdot u|\le\|u\|}\big].
$$
This follows by conditioning on $Z$, including $u=0$. Rotate $(Z,Y)$ to $(Z\cos\theta+Y\sin\theta,Y\cos\theta-Z\sin\theta)$ and average. The first factor becomes the angular derivative of $h$. The remaining weight has magnitude at most $2M$ and variation $O(DM)$ around the circle. Indeed $G$ and the cutoff use a constant number of polynomial inequalities of degree $O(D)$ after squaring and clearing positive denominators (all terms in the sum share the same projection denominator). On allowed arcs the weight is a ratio of trigonometric polynomials of degree $O(D)$ with positive denominator. The boundary equations and derivative numerator have $O(D)$ roots in total, ignoring identically zero equations, so there are $O(D)$ monotonic pieces and jumps. Integration by parts bounds the expectation by $O(DM)$ uniformly in $t$ and the latent variables.

Integrate in $t$ with the same $G$ throughout, charging $2\Pr(G^c\mid g,v)$ at the endpoints. Differentiation is integrable for fixed shift by polynomial growth. Smooth tests suffice by regularity of finite Borel measures. Average the conditional TV bound, then send $\varepsilon\downarrow0$ by lower semicontinuity under weak convergence of the joint laws. This also covers algebraically dependent outputs.

**Adaptive prefix.** Condition on the random seed. Orthogonalize each query against past queries, discarding redundant ones and normalizing. Conditional on the latent variables, successive fresh answers are unit Gaussians with means zero or $\langle a_i,S\rangle$ for the chosen directions $a_i$. Indeed after each answer the residual noise is standard Gaussian in the orthogonal complement by Gaussian independence, inductively for each transcript. The null-to-planted KL divergence of the prefix including the latent variables is at most $q\lambda/(2n)$ by the chain rule, since under the null $a_i$ is independent of $S$. By Pinsker we may replace the planted prefix and latent law by the null one at cost $O(\sqrt{q\lambda/n})$, keeping the planted conditional residual kernel. Now given the prefix the latent prior is untouched, and the residual is standard noise plus the orthogonally projected shift. Substitute the known answers in the chosen polynomials and apply the preceding bound in that complement. This proves the claim.

## Verification

First attempt. The directory was absent and status open. With `lean_status: pending` there is no frozen Lean statement, so I checked only the written question. I rechecked the floor in the overlap moments, the extra contraction slot, zero projected shift, dependent outputs and the direction of KL in the adaptive step. No computation or independent verification.

## Dead ends

I tried compressing the scan into a few high moments of candidate energies. Even exact evaluation of a collection of powers with total order $o(1/M)$ fails by Claim 2 since order $j$ has data degree $2j$. A low-degree mean bound alone leaves open thresholds whose underlying moments are dominated by rare tails. The rotation argument loses control once $DM$ is large, and a polynomial-time algorithm can already read all $n^2$ entries, exceeding the linear budget. I found no worst-case reduction. In particular, hardness for a composite alternative does not by itself imply hardness for this exact prior.

## References

- No prior attempt filenames. Related local files `attempts/planted-clique-threshold/2026-12-12-codex-new-r1-d.md` (moment versus threshold distinction) and `hypotheses/low-degree-chi-square-free-energy-computational-gap.md` (overlap moments for a different Wigner prior).
- Brennan and Bresler, https://arxiv.org/pdf/1902.07380, §1.2 and Appendix A on USPCA versus composite reductions. Ding, Kunisky, Wein and Bandeira, https://arxiv.org/pdf/1907.11635, Theorem 2.14 on Wishart low-degree likelihood ratios. The present degree range is more limited but controls arbitrary decisions on a joint output.
- Hsieh et al., https://arxiv.org/pdf/2601.05850, Theorems 1.2–1.3 and Remark 1.3 on symmetric polynomials and fixed subgraph counts. https://arxiv.org/pdf/2611.34728, Theorem 1.1 and Remark 1.3 on noisy GOE spectra. Here arbitrary polynomial lists are allowed under a degree budget, using the specific independent additive shift.
- Also checked the abstracts of https://arxiv.org/abs/2511.19398 (polynomial threshold tests for non-Gaussian component analysis), https://arxiv.org/abs/2603.00770 (streaming tradeoffs), https://arxiv.org/abs/2609.09701 (certification) and https://proceedings.mlr.press/v195/novikov23a.html (Wishart algorithms). For the Gaussian rotation and root count see Kane, https://arxiv.org/pdf/0912.2709, §2. The relative derivative estimate is proved above.
- Web searches included “sparse PCA worst case hardness without planted clique”, “sparse PCA sharp constant low-degree detection”, “PTF LDLR Gaussian additive”, “total variation low degree polynomial maps Gaussian random shift” and “sparse PCA adaptive linear measurements”. I did not locate this joint bound in the material checked. No priority claim.
