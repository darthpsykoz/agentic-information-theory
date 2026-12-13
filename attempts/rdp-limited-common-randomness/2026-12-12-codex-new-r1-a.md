---
problem: rdp-limited-common-randomness
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For finite alphabets and quadratic vector Gaussians I get exact strong block formulas for TV, normalized KL in both directions, and normalized squared Wasserstein distance. Fixed TV interpolates linearly between perfect realism and classical coding, whereas source-first normalized KL imposes no penalty. The scalar Gaussian Wasserstein target is already answered by Qu et al.

## Approach

Write $p=P_X$, $Y=\hat X$, $Q=P_{Y^n}$, $S=R+R_c$, with logs in bits, private coins allowed and no product restriction on $Q$. For TV, split off the output mass concentrated on a source-rare set. For output-first KL, measure how much dependence a codebook of rate $S$ leaves in its output. For transport, synthesize a source-distributed reference at the decoder.

## Claims

Use a common finite alphabet of size $m$ and arbitrary finite distortion $d$. Let $A$ minimize $\mathbb E d(X,Y)$ over $X\sim p$, $X-U-Y$, $I(X;U)\le R$. This is classical distortion-rate by data processing and $U=Y$. Let $B$ add $Y\sim p$, $I(Y;U)\le S$. The region is $D$ at least the corresponding minimum below.

1. **[proved]** For unnormalized block TV the minimum is $(1-t)B+tA$, $t=\min(P,1)$. For $D_{\rm KL}(p^n\|Q)/n$ it is $A$, even at $P=0$ with the stated $o(1)$ slack.
2. **[proved]** For $D_{\rm KL}(Q\|p^n)/n$ use the minimization for $A$ with the extra constraint
   $$D_{\rm KL}(P_Y\|p)+[I(Y;U)-S]_+\le P.$$
3. **[proved]** For minimum expected additive transport cost divided by $n$, minimize $\mathbb E d(X,Y)$ with
   $$X,Z\sim p,\quad X-U-(Z,Y),\quad I(X;U)\le R,\quad I(Z;U)\le S,\quad \mathbb E c(Z,Y)\le P.$$
   Here $c$ is any finite nonnegative cost vanishing on the diagonal, including squared distance. All three claims allow $|U|\le 2m+3$.
4. **[proved]** The formulas extend by infima to countable alphabets with bounded costs for $P>0$, and to finite-dimensional Gaussians with squared error and quadratic transport. The Gaussian evaluations below are finite-dimensional.

## Details

**Common converse tool.** Write $L=(M,K)$ for message and seed and take independent uniform time $T$, $U=(L,T)$. For any block $V^n$,
$$n\{I(V_T;U)+D_{\rm KL}(P_{V_T}\|p)\}
\le I(V^n;L)+D_{\rm KL}(P_{V^n}\|p^n).$$
Indeed the left side sums conditional marginal divergences to $p$ averaged over $L$, and the right uses the conditional joint divergence. The difference is conditional total correlation. For $X^n$ the right side is at most $nR$ by seed independence. For $Y^n$ it is at most $nS+D_{\rm KL}(Q\|p^n)$, and dropping $L$ also gives $nD_{\rm KL}(P_{Y_T}\|p)\le D_{\rm KL}(Q\|p^n)$. Since $X^n-L-Y^n$, these prove the classical and Claim 2 converses. For Claim 3 attach $Z^n$ by an optimal transport kernel from $Y^n$ to $p^n$. The chain survives and the bound for $Z^n$ is $nS$.

For compactness, preserve the two marginals ($X$ and $Y$ or $Z$), their two conditional entropies and up to two costs by Carathéodory on the conditional product laws. This gives $2(m-1)+4+1$ atoms, also before taking limits with perturbed marginals. Entropies and costs are continuous and KL is lower semicontinuous.

**Claim 1 converse.** Put $E=\{y^n:Q(y^n)>2^{\sqrt n}p^n(y^n)\}$. Then $p^n(E)\le 2^{-\sqrt n}$ and $Q(E)\le P+o(1)$. Pass to a subsequence with $Q(E)\to b$. On either branch of probability $a$ bounded away from zero the chain survives because selection uses only $Y^n$. Under the conditional law,
$$D_{\rm KL}(P_{X^n K\mid\mathrm{branch}}\|p^n P_K^{\rm original})\le \log(1/a)$$
by domination. Expanding bounds the sum of source divergence and induced seed information, so the common tool for $X^n$ costs at most $nR+\log(1/a)$. On $E^c$ the conditional output divergence is at most $\sqrt n+\log(1/a)$ by construction. Thus the time marginals converge to $p$ on the required sides and both information budgets hold up to $o(1)$ on $E^c$. Compactness gives conditional distortion liminf at least $B$ there and at least $A$ on $E$. Vanishing branches contribute a nonnegative amount. Hence the limit inferior is at least $(1-b)B+bA\ge(1-t)B+tA$ along every such subsequence.

**Coding argument for Claims 1–3.** For $R>0$ take strict information inequalities where required by mixing with a small independent component ($X,Z$ independent with law $p$, $Y=Z$), including the selector in $U$. This preserves required marginals, perturbs costs continuously and cannot increase the Claim 2 penalty by convexity of marginal KL and of the averaged conditional KL minus $S$ (their maximum is the penalty). Use the full seed and $\lfloor 2^{nR}/2\rfloor$ messages per scheme, leaving room for a branch bit.

Draw independent $U^n(m,k)$ from $P_U^n$. In the ideal law choose both indices uniformly and pass the word through the memoryless conditional product law of $X$ and the decoder variables given $U$. For a channel to $V$ with marginal $q$, the mixture $F$ from $N$ words satisfies
$$\mathbb E D_{\rm KL}(F\|q^n)\le
\mathbb E\log(1+2^{\imath(U^n;V^n)}/N),$$
where $\imath$ is the log channel-to-marginal likelihood ratio under the target joint law. Condition on the selected word and output, then apply Jensen to the other words, each with mean likelihood ratio one. Divided by $n$ the bound tends to $[I(U;V)-\lim n^{-1}\log N]_+$ by bounded single-letter information density on its support and the law of large numbers. Above threshold even the undivided bound vanishes by exponential concentration of the bounded sum.

Apply this to $X$ within each seed, averaging over seeds. By Pinsker the ideal $(X^n,K)$ approaches the true product in expected TV. Use the ideal posterior of $M$ given the actual input and seed (arbitrary on null inputs), retaining the decoder channel. The same TV bound controls the entire law. Ideal per-letter expected costs concentrate about target values since they average bounded functions of independent codeword letters.

For $B$ or Claim 3 use all words to cover $Y$ or $Z$ respectively at rate $S$. Choose books with all TV and cost errors vanishing by Markov's inequality. Correct the covered actual marginal to $p^n$ by maximal coupling at the decoder, with vanishing probability of change. For transport only the reference $Z^n$ needs correction, giving the required coupling with the actual $Y^n$. For $A$ no output covering is needed.

For Claim 2 the ideal full-book output satisfies
$$n^{-1}\mathbb E D_{\rm KL}(F\|p^n)
= D_{\rm KL}(q\|p)+n^{-1}\mathbb E D_{\rm KL}(F\|q^n),\qquad q=P_Y,$$
since $\mathbb EF=q^n$. Restrict to books with vanishing input TV and distortion errors, an event of probability $1-o(1)$ for suitably slow tolerances. Nonnegativity gives a book there with normalized KL at most the displayed expectation divided by that probability. Transferring to the actual law costs $o(1)$ in normalized KL. Both laws stay on $\mathrm{supp}(p)^n$, normalized cross-entropy changes by at most TV times $\log(1/\min_{p(x)>0}p(x))$, and normalized entropy by at most $\mathrm{TV}\log m+1/n$ by coupling.

For TV choose the classical scheme with probability $t$ and the exact-output scheme otherwise, signaling the choice. For source-first KL replace the classical output by an independent $p^n$ sample with probability $1/n$, giving divergence at most $\log n$ and vanishing distortion change. At $R=0$, $X$ is independent of all decoder variables, so drop $U$ and draw the desired decoder law directly, including any mixture coin. Let the strictness perturbation tend to zero by diagonalization. These arguments include $R_c=0$.

**Claim 4, approximation.** For countable bounded costs use $P>0$ as asked. Isolate finitely many letters of mass at least $1-\epsilon$. Partition the rest by rounding the vectors of $d(x,y),c(x,y)$ over those isolated first arguments to mesh $\epsilon$, choosing one representative per cell. Replacing both letters by representatives changes either expected cost by at most $\epsilon+2M\epsilon$ when the first marginal is $p$ and costs are bounded by $M$. This works uniformly for blocks.

In either a code or a single-letter law one can project to cells (a projected encoder privately resamples the original source given its cells) or lift by independent sampling from $p$ within each cell, using its representative on null cells. TV and either KL contract in both operations by data processing, as do the single-letter information terms. Transport uses the projected or lifted coupling. Thus projecting a code gives the finite converse, whose optimizing law lifts back with vanishing cost errors. For transport absorb any excess $\delta$ by mixing with the independent zero-transport component with weight $\delta/(P+\delta)$. Conversely project a feasible law, apply finite coding and lift, sending $\epsilon$ to zero diagonally. For TV do this with the two endpoint laws separately. This is an approximation statement, with effective computation requiring accessible cell masses and tail bounds.

For a Gaussian, center and rotate into independent coordinates of variances $\lambda_i>0$ (constant coordinates can be projected away and restored). Use scalar cells of width at most $1/H$ inside $[-H,H]$ and two tail cells represented by $\pm H$. Projection increases root mean square distances by at most $2\sqrt{k}/H$ in dimension $k$ by nonexpansive clipping and rounding. Lifting adds $O(1/H)$ uniformly even for arbitrary cell probabilities, since for $G\sim N(0,\lambda_i)$,
$$\Pr(G-H>u\mid G>H)\le e^{-Hu/\lambda_i}\quad(u\ge0)$$
by shifting the Gaussian density, and likewise on the left. The same estimates hold for root costs averaged over a block. The preceding projection and lifting proof therefore applies, including to unbounded quadratic distortion. At zero transport budget a lifted law with $\mathbb E\|Z-Y\|^2=o(1)$ can simply use $Y=Z$ by the triangle inequality.

**Gaussian evaluation.** Put $a(r)=1-2^{-2r}$, $\psi(r,s)=\sqrt{a(r)a(s)}$. Use nonnegative allocations $\sum r_i\le R$, $\sum s_i\le S$. Then
$$A=\min\sum_i\lambda_i 2^{-2r_i},\qquad B=\min\sum_i2\lambda_i(1-\psi(r_i,s_i)).$$
For Claim 3 the known answer (Wang et al., Proposition 1) is
$$\min\left\{ F+[\sqrt{G}-\sqrt P]_+^2\right\},\quad
F=\sum_i\lambda_i2^{-2r_i},\quad G=\sum_i\lambda_i(1+a(r_i)-2\psi(r_i,s_i)).$$
Indeed take $r_i=I(X_i;U)$ and $s_i=I(Z_i;U)$, whose sums fit by independence across coordinates within each marginal. Writing $m=\mathbb E[X|U]$, Gaussian maximum entropy and Jensen give $\mathbb E m_i^2\le\lambda_i a(r_i)$ from $h(X_i|U)\le\tfrac12\log(2\pi e\,\mathbb E(X_i-m_i)^2)$. Reduce $r_i$ to equality in the moment bound. Similarly bound the conditional means of $Z$, giving $\mathbb E\|Z-m\|^2\ge G$ by Cauchy–Schwarz. Orthogonality splits distortion into $F+\mathbb E\|Y-m\|^2$, proving the bound by the triangle inequality. Use independent standard normal $U_i$, generate $X_i,Z_i$ with respective conditional means $\sqrt{\lambda_i a(r_i)}U_i,\sqrt{\lambda_i a(s_i)}U_i$ and independent Gaussian residuals restoring the variances. Move $Y$ from $Z$ toward $m$ by fraction $\min(1,\sqrt{P/G})$ (use $m$ if $G=0$). This attains the bound and gives both endpoints.

In the scalar case $R_c=0$ the minimum is $z^2+[z-\sqrt P]_+^2$, $z=\sigma 2^{-R}$ (Qu et al., Eq. 58). In fact $s=R$ minimizes $G$, then both $F$ and $G$ decrease up to $r=R$. Inverting gives
$$R^*=[\log(\sigma/z_D)]_+,\qquad z_D=
\begin{cases}\sqrt D&D\le P,\\
(\sqrt P+\sqrt{2D-P})/2&D>P .
\end{cases}$$
Zero variance needs no rate, and $D=0$ needs infinite rate for positive variance.

For Claim 2 **replace** the sum constraint on $s$ by the following penalty constraint and minimize over $v_i>0$ as well.
$$\min\sum_i(\lambda_i+v_i-2\sqrt{\lambda_i v_i}\,\psi(r_i,s_i)),\qquad
\sum_i \frac{v_i/\lambda_i-1-\ln(v_i/\lambda_i)}{2\ln 2}
+[\textstyle\sum_i s_i-S]_+\le P.$$
Indeed take $v_i=\mathbb E Y_i^2$, $w_i=\mathbb E\operatorname{Var}(Y_i|U)$ and $s_i=\tfrac12\log(v_i/w_i)$. Finite distortion and finite marginal and averaged conditional KL ensure finite moments and positive residual variances. Bounding $h(Y)$ and $h(Y|U)$ by sums of Gaussian entropies at $v_i$ and $w_i$ respectively bounds the marginal and averaged conditional KL from below by the displayed sum of variance penalties and that sum plus $\sum s_i$, respectively. Conditional independence and Cauchy–Schwarz give the objective lower bound as before. The Gaussian construction with $Y_i$ replacing $Z_i$ and variance $v_i$ realizes equality. The penalty keeps variances away from zero and infinity and bounds all $s_i$, so the minimum exists. In one dimension this realizes the expression of Xie et al., Eq. (15), for unrestricted block output after unit conversion. Indeed maximize $s$ at fixed $v$, and $v>\lambda$ is dominated by $v=\lambda$ since the objective increases there at fixed $s$.

## Verification

First attempt, no prior filenames. `problems/rdp-limited-common-randomness.md` was open with `lean_status: pending` and no paired frozen statement. Checked against the written question only, without formal or independent verification. Rechecked null symbols, zero rates, vanishing branches and singular Gaussian coordinates. At $R_c=0$ scalar TV gives $(2-t)\sigma^2 2^{-2R}$, recovering both endpoints. No numerics. Arbitrary unbounded countable costs and general nonquadratic Gaussian distortion remain outside this attempt.

## Dead ends

Conditioning on a successful distortion event can destroy $X^n-L-Y^n$. Selecting by output alone preserves it, but treating the seed as still independent would miss the $\log(1/a)$ correction. Requiring i.i.d. output also loses feasible codes. For fair bits and $Q=(p^n+\delta_{0^n})/2$, source-first KL is at most one bit while the sum of marginal KLs grows linearly. Thus the tensorization step in Chen et al., Eq. (26), cannot be invoked in that orientation. At zero rate and distortion $d(x,y)=y$ on bits, a mixture with weight $1/n$ on $p^n$ achieves vanishing distortion and normalized source-first KL. Product output with vanishing normalized source-first KL forces average distortion to $1/2$ by Pinsker.

## References

- Repository check found `hypotheses/rate-distortion-perception-wasserstein-barycenter-law.md`, which distinguishes information RDP from limited randomness and already points to Qu et al.
- [Wagner, Theorem 2 and Proposition 1](https://arxiv.org/pdf/2202.04147), perfect and vanishing-TV endpoints. [Chen et al., Theorems 9–10](https://arxiv.org/pdf/2204.06049), tensorization assumptions and product-output inner bound.
- [Qu, Chen, Yu and Xu, Definition 1, Sec. II-A and Theorem 2](https://arxiv.org/pdf/2504.17236), block normalization and scalar solution, crediting [Yan, Wen and Liu](https://proceedings.mlr.press/v162/yan22b.html) at zero shared rate. [Wang et al., Proposition 1 and Theorem 1](https://arxiv.org/pdf/2611.04693), vector allocation and perception threshold.
- [Xie et al., Definition 1 and Theorems 1–3](https://arxiv.org/pdf/2409.02388), i.i.d. output explicitly required. Claim 2 allows dependence at a KL cost and does not settle their restricted optimization.
- Web searches combined “rate-distortion-perception” and “limited common randomness” with “nonvanishing total variation”, “strong converse”, “sequence-level KL”, “i.i.d. output” and “optimal transport” through 2026. I did not locate the fixed-TV interpolation or Claim 2 coding formula in the sources checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
