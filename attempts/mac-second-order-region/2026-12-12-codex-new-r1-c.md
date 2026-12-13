---
problem: mac-second-order-region
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Two 2026 preprints by Tan give the requested Gaussian region, superseding the problem file's open-gap assessment. I reduce the interior optimization to one scalar equation and derive a constraint on **every optimal code sequence**. Below half error, the original codebook covariances must approach a common two-subspace power allocation in normalized trace norm.

## Approach

Use nats, multiplying the question's rates and offsets by $\ln 2$. Put $S=P_1+P_2$, $q=1+S$, $C(a)=\tfrac12\ln(1+a)$, $V(a)=a(a+2)/(2(1+a)^2)$ and $z=\Phi^{-1}(\varepsilon)$ for standard normal CDF $\Phi$. Assume positive powers unless specified. To recover the original covariances, filter rows by success against all columns before extracting a rectangle. This yields two determinant bounds with the same row covariance, so it cancels.

## Claims

1. **[proved]** The Gaussian region is as given below by [I], [C] and the scalar Gaussian theorem. On the relative interior of the sum face, the minimizing profile in [I] is unique with at most two atoms for all powers and rates.
2. **[proved]** At any such interior point take a sequence achieving offsets on the optimal sum line. Write $K_j$ for the covariance of the **full** uniform user-$j$ codebook and $o_*(n)$ for a matrix of trace norm $o(n)$. Then $K_1+K_2=SI+o_*(n)$. For $z>0$, $K_j=P_jI+o_*(n)$. For $z<0$, relabel as in Claim 1. There are orthogonal projections $H_n$ of rank $nP_2/(S-x)+o(n)$ with
   $$
   K_1=xH_n+S(I-H_n)+o_*(n),\qquad K_2=(S-x)H_n+o_*(n).
   $$
   At $z=0$ the possible limiting empirical eigenvalue laws of $K_1$ are exactly all admissible profiles defined below.

## Details

**1. Region and optimizer.** For $R_1+R_2=C(S)$ with both individual constraints slack, [I, Def. 3, Thm. 4] gives
$$
L_1+L_2\le z\sqrt{V(S)+J_\varepsilon/q^2}.
$$
For $z>0$, $J_\varepsilon=P_1P_2$. Otherwise minimize $J=E[A(S-A)]$ over admissible laws on $[0,S]$ with $EA=P_1$, $EC(A)\ge R_1$, $EC(S-A)\ge R_2$. Relabel so $R_1\ge P_1 C(S)/S$. Define
$$
f(a)=\frac{C(S)-C(a)}{S-a}=\int_0^1 C'(a+t(S-a))\,dt,
\qquad f(x)=R_2/P_2.
$$
The integral extends to $S$ and makes $f$ strictly decreasing and strictly convex. Since $f(P_1)<R_2/P_2\le f(0)$ there is exactly one $x\in[0,P_1)$. Weight the law by $(S-A)/P_2$ to get a probability $w$. Then
$$
f(J/P_2)=f(E_w A)\le E_w f(A)=(C(S)-EC(A))/P_2\le f(x).
$$
Thus $J_{\min}=P_2x$ with equality possible only for mass $P_2/(S-x)$ at $x$ and the rest at $S$. This law meets the first rate with equality and the other by $C(a)+C(S-a)\ge C(S)$. This generalizes [I, Sec. II-E, footnote 1]. At the proportional-rate point $x=0$ either labeling gives the same physical split. The maximizer is uniquely constant since $J=P_1P_2-\operatorname{Var}A$.

At $R_1=C(P_1)$ and $R_1+R_2=C(S)$, [C, (18)–(21), Cor. 5] gives
$$
\Pr\{G_1\le-L_1,\ G_s\le-L_1-L_2\}\ge1-\varepsilon,
$$
for a centered Gaussian with variances $V(P_1),V(S)+P_1P_2/q^2$ and covariance $P_1(2+S)/(2(1+P_1)q)$. Swap users at the other corner.

If only user 1's upper constraint binds, the sole condition is $L_1\le z\sqrt{V(P_1)}$. Fix a favorable user-2 message and subtract its codeword for the [P] converse (use error $\varepsilon+\delta$ then let $\delta\downarrow0$). For strict inequality take the corner with sufficiently negative but finite second offset. The other user's first-order slack absorbs any finite requested offset, and closure gives equality. Swap for user 2. With all upper constraints slack even on an axis, a strictly larger achievable first-order pair gives every offset. If $P_j=0$ then $R_j=0$ and $L_j\le0$ since success is at most $1/M_j$. Set $M_j=1$ and use the scalar rule for the remaining user, or two singleton sets if both powers vanish.

**2. Transferring the converse to full codebooks.** Put $p=1-\varepsilon$. The offsets actually converge to the specified values and success tends to $p$. Indeed a fixed improvement in either offset or in success on a subsequence contradicts [I, (253)–(256)] applied there, since the optimal sum increases strictly with error even across $1/2$. For lower bounds on sizes first restrict uniformly to prescribed sizes with offsets decreased by arbitrarily small constants and retain a realization of at least the original success. The same subsequence argument bounds success by $p+o(1)$ on any rectangle losing $o(\sqrt n)$ log messages per user, keeping the decoder and counting discarded outputs as errors.

Any such rectangle with success at least $p-o(1)$ has discrepancy $o(1)$ in [I, (78)]. Indeed if a subrectangle's sum of success deviations from the rectangle mean divided by the rectangle size has absolute value $\ge c>0$, one of the four partition blocks has positive normalized deviation $\ge c/3$. Its relative size and success gain are both at least $c/3$, impossible. By [I, Prop. 11, (91)] its own covariance sum $T$ satisfies
$$
0\le nC(S)-\tfrac12\ln\det(I+T)=o(n).
$$
Thus $T=SI+o_*(n)$ since $\operatorname{tr}T\le nS$ and the tangent gap $C(S)+C'(S)(a-S)-C(a)$ summed over eigenvalues is $o(n)$. Outside any fixed neighborhood of $S$ the gap dominates a positive multiple of $|a-S|$ by strict concavity and linear growth.

This proves the sum assertion for the full code. Also [I, (90)] gives the individual half-log-determinant lower bounds $nR_j-o(n)$. Hence every weak limit of the empirical spectrum of $K_1$ is admissible. Indeed clipping $K_1$ at $S$ costs $o(n)$ in trace norm by $K_1\preceq T$, its trace is $nP_1-o(n)$ by the two power bounds, and $K_2$ differs from the complement of the clipped matrix by $o_*(n)$. The log determinant of identity plus a positive semidefinite matrix changes by at most the trace norm of the perturbation between such inputs, by integrating its derivative.

The row averages of the full success matrix converge in mean absolute deviation to $p$ by taking the positive and negative row deviations separately in the discrepancy bound. Keep a $1-o(1)$ fraction of rows $U$ all having average $\ge p-o(1)$ against **all** columns. Apply [I, Prop. 10] to $U$ times all columns with $\eta=n^{-1/3}$, obtaining $B_1\times B_2$ with discrepancy at most $\eta$, success $\ge p-o(1)$ and log losses $O(n^{1/3}\log n)$. Write $K'_j$ for its covariances. For this rectangle and for $B_1$ times all columns the preceding argument gives
$$
K'_1+K'_2=SI+o_*(n),\qquad K'_1+K_2=SI+o_*(n).
$$
Subtract and use the full-code identity to obtain $K'_j-K_j=o_*(n)$ for both users.

Now [I, Prop. 12 and (253)–(256)] applies to the extracted rectangle. Every limiting clipped diffuse profile must attain the relevant extremum for $z\ne0$, since a strict loss contradicts equality on the optimal line. The diffuse compression deletes $o(n)$ dimensions, which does not affect weak spectral limits by interlacing. Clipping and transfer to $K_1$ preserve the limits by the trace estimates above and the Hermitian eigenvalue inequality $\sum_i|\lambda_i(A)-\lambda_i(B)|\le\|A-B\|_*$ in sorted order. Uniqueness forces convergence by compactness after clipping. Rounding the clipped eigenvalues to the nearest support point costs $o(n)$ by weak convergence. Taking $H_n$ for the lower cluster proves the asserted rank and both identities.

**Realizability at half error.** Approximate any admissible law by finite laws using conditional means on fine bins, then contract slightly toward $P_1$ as in [I, Prop. 9]. Concavity gives strict rate slack and interior powers. For each fixed approximation round block lengths to within $O(1)$ of their proportions and shift all user-1 powers by a common $O(1/n)$, oppositely for user 2, to preserve means exactly. Independently draw each codeword block of length $m$ and power $a$ from $N(0,aI_m)$ conditioned on squared norm in $[ma-1,ma]$. Each conditioning costs only a polynomial factor by the chi-square density and Stirling's formula.

Take $\ln M_j=nR_j+\sqrt n L_j+o(1)$ with $L_1+L_2=0$. Test each candidate pair for each nonempty user subset $D$ by requiring log channel density relative to the **unconditioned** Gaussian output given the complementary words to exceed $\sum_{j\in D}\ln M_j+n^{1/4}$. Decode a unique passing pair. For competitors differing exactly on $D$, averaging the likelihood ratio over the independent wrong words gives at most a polynomial by removing conditioning, so their total error is $o(1)$ by Markov and union bounds. True individual tests pass with probability tending to one by strict slack (unconditioned Gaussian log ratios have exponentially small linear deviations by their finite local moment generating functions, still sufficient after conditioning). The true sum log ratio minus $nC(S)$ is
$$
\big[\langle X_1,X_2\rangle+\langle X_1+X_2,Z\rangle-S(\|Z\|^2-n)/2+O(1)\big]/q.
$$
Divided by $\sqrt n$ this tends to a centered nondegenerate normal. In each block represent the independent directions by normalized standard Gaussian vectors. Replacing normalization factors $\sqrt m/\|G\|$ by one costs $o_P(1)$ in the scaled inner products since each unnormalized product sum is $O_P(\sqrt m)$ and the radii divided by $\sqrt m$ differ from $\sqrt a$ by $O(1/m)$. The joint CLT for products and centered noise squares gives variance $(J+S+S^2/2)/q^2$ by pairwise uncorrelatedness. Thus ensemble error is at most $1/2+o(1)$.

The empirical second moment differs from its expectation in expected squared Frobenius norm by at most $(nP_j)^2/M_j$, and the empirical mean has expected squared norm at most $nP_j/M_j$. Both sizes are exponential. Hence with probability tending to one the covariances are within $o_*(n)$ of the prescribed block powers by spherical symmetry and $\|B\|_*\le\sqrt n\|B\|_F$. Conditioning on this good event preserves the error upper bound, yielding deterministic codes. A diagonal choice over approximations for all sufficiently large lengths gives the desired spectral limit.

## Verification

First attempt. The problem is marked open with **lean_status pending**. There is no frozen statement to compare or verify. I checked the definitions of achievability, units, average joint error, per-codeword constraints, quantile sign, proportional split and zero powers. I invoke the preprint converses as cited results. I did not independently verify their full proofs or establish priority. The general discrete MAC question remains outside this result.

## Dead ends

A scalar sum-channel converse loses the random cross term since the two individual power bounds do not impose energy $nS$ on the sum. Also, [I]'s rectangle can have vanishing mass, so its covariance alone says little about the original covariance. Filtering rows first makes the mixed rectangle usable. Vanishing operator-norm error would be false. Replacing a fraction $n^{-1/2}$ of one user's messages by a common full-power vector changes error by $o(1)$ but creates an eigenvalue of order at least $\sqrt n$ by between-group variance (choose the vector orthogonal to the retained mean).

## References

- No earlier attempt files. Repository searches for the problem ID, both arXiv IDs and Gaussian MAC dispersion found no parallel derivation. The related hypotheses/finite-blocklength-interference-tin-vs-hk-crossover.md concerns interference decoding.
- Web searches included “Gaussian MAC second order converse 2026 dispersion sum rate”, “Gaussian MAC power profiles second order optimal stability covariance spectral” and “Gaussian MAC second-order rigidity covariance codebooks”. I found the two-point example in [I] but no full-code rigidity statement in the material checked.
- [I] V. Y. F. Tan, [Second-Order Asymptotics for the Gaussian MAC on the Relative Interior of the Sum-Rate Face](https://arxiv.org/pdf/2609.18013v1), v1, September 2026. Checked Sec. II, profile approximation, Props. 10–12 and the concluding converse, especially (255).
- [C] V. Y. F. Tan, [Second-Order Asymptotics for the Gaussian Multiple-Access Channel at Corner Points](https://arxiv.org/pdf/2608.18231v1), v1, August 2026. Checked Def. 3, (18)–(25) and the converse outline.
- [P] Y. Polyanskiy, H. V. Poor and S. Verdú, [Channel Coding Rate in the Finite Blocklength Regime](https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf), author PDF, Thm. 54, maximal-power case.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
