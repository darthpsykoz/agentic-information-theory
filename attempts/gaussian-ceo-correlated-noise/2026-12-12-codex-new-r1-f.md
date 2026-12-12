---
problem: gaussian-ceo-correlated-noise
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Universal Gaussian Berger–Tung (BT) optimality is false by an application of Krithivasan–Pradhan lattice coding. I bound the worst common rate increment needed to reach Gaussian BT at each fixed noise correlation to within half a bit per sensor. At $\rho=1/2$ half a bit suffices for every rate split, and the gap is zero when the sensor standard deviations are within a factor of two.

## Approach

Regress out the part of $X$ invisible even to a centralized encoder. The remaining problem is a Gaussian linear function, whose coefficient signs determine whether the known $\mu$-sum converse applies. For differences, combine two conditional entropy-power inequalities with a sum-rate converse, then choose the Gaussian error covariance at the requested rate split.

## Claims

1. **[proved]** With $\sigma_1=\sigma_2=1$, $\sigma_X^2=1/100$, $\rho=-9/10$ and $D=17/2000$, the pair $(2,5/2)$ is achievable and outside the specified Gaussian region.
2. **[proved]** Let $G(\rho)$ be the supremum over all positive variances, $D$ and $R\in\mathcal R(D)$ of the least $g\ge0$ with $R+(g,g)\in\mathcal R_{\rm BT}^{\rm G}(D)$. In bits per sample, with $t=|\rho|$, define
   $$
   L=\begin{cases}
   \max\{1,t/\sqrt{1-t^2}\},&\rho>0,\\
   \max\{1,\tfrac12\sqrt{(1+t)/(1-t)}\},&\rho<0.
   \end{cases}
   \qquad
   \tfrac12\log_2 L\ \le G(\rho)\le\ \tfrac12\log_2(2L).
   $$
   Thus the gap grows as $\tfrac14\log_2(1/(1-t))+O(1)$ at either end. Strict separation occurs for some parameters at every $\rho>1/\sqrt2$ and every $\rho<-3/5$.
3. **[proved]** Order the sensors so $u=\sigma_1^2\le v=\sigma_2^2$, and put $s=\sigma_X^2$, $k=\rho\sqrt{uv}$. Gaussian BT is exact at all rates if $s+k\ge0$ and $k\le u$.

## Details

**Reduction and Claim 3.** Put $H=u+v-2k$, $\Delta=sH+uv-k^2$. Gaussian regression gives
$$
X=\frac{s}{\Delta}[(v-k)Y_1+(u-k)Y_2]+W,\qquad
D_0=\operatorname{Var}W=s(uv-k^2)/\Delta,
$$
with $W$ independent of the observations. Every code's MSE splits into $D_0$ plus the MSE for the displayed linear part. This also holds for the Gaussian tests. Normalize each observation to unit variance and flip the second sign if $s+k<0$, obtaining $A,B$ of correlation $r=|s+k|/\sqrt{(s+u)(s+v)}<1$. Divide the linear part by $a=s(v-k)\sqrt{s+u}/\Delta>0$ and use distortion $d=(D-D_0)/a^2$. These invertible local changes preserve all rates and the Gaussian test family up to rescaling.

Under Claim 3 the coefficients are nonnegative. For $r>0$ this is Wagner–Tavildar–Viswanath Appendix C, including the one-helper boundary (zero second coefficient). For $r=0$ the messages leave independent conditional laws, so MMSEs add and separate Gaussian rate-distortion coding is optimal. At or below the floor no finite rates suffice by the centralized Gaussian rate-distortion bound. At $D\ge s$ silence suffices. Infinite test noise is interpreted by closure, increasing an active precision slightly if needed to preserve a binding distortion.

**Difference case.** In all remaining cases the normalized target and its variance are
$$
T=A-cB,\quad c=\frac{|u-k|}{v-k}\sqrt{\frac{s+v}{s+u}}>0,\qquad
V=1+c^2-2rc,\quad \alpha=1-r^2.
$$
Take $0<d<V$. Write $x=2^{-2R_1}$, $y=2^{-2R_2}$. For a Gaussian test with total mutual information $J$, put $z=2^{-2J}$. Its posterior covariance $E$ has determinant $\alpha z$ and $E_{12}=rz$ since its precision adds only diagonal entries to the prior precision. Thus
$$
d\ge E_{11}+c^2E_{22}-2crz
\ge 2c(\sqrt{\alpha z+r^2z^2}-rz).
$$
Squaring after rearrangement and using $R_1+R_2\ge J$ yields the fixed-$d$ half-space
$$
R_1+R_2\ge \tfrac12\log_2\frac{4(c^2\alpha-crd)}{d^2} \tag{1}
$$
when the numerator is positive. It survives the required convex hull and closure.

**Claim 1 and lower bound in Claim 2.** Krithivasan–Pradhan Theorem 3.1 achieves $x+y\le d/V$. In Claim 1, $D_0=1/120$, $a^2 V=s-D_0=1/600$, so $d=V/10$, $c=1$, $r=89/101$, $V=24/101$. Here $x+y=3/32<1/10$, whereas the argument of the logarithm in (1) exceeds $512=2^{2(R_1+R_2)}$.

More generally take $x=y=d/(2V)$. By (1) a common increment must be at least $\tfrac14\log_2((c^2\alpha-crd)/V^2)$ for small $d$. First let $d\downarrow0$. For negative $\rho$ take $u=v=1$ and $s\downarrow0$, giving $c=1$, $r\to t$. For positive $\rho$ take $u=1$, $v>1/t^2$, then $s\downarrow0$ and finally $v\to\infty$, giving $r,c\to t$. The limits of $c\sqrt\alpha/V$ are precisely the respective second arguments of the maxima defining $L$. All limits are of admissible instances, so a positive limiting bound gives finite strict examples.

**Claim 2, outer inequalities.** Every operational pair satisfies
$$
d\ge x[\alpha+(r-c)^2 y],\qquad
d\ge y[c^2\alpha+(1-rc)^2 x],\qquad
d\ge c\sqrt{\alpha xy}/L. \tag{2}
$$
Indeed with messages $M_i$, the conditional entropy power of $B^n$ given $M_2$ is at least $y$ by the rate constraint. Apply conditional EPI to $T=(r-c)B+(A-rB)$, whose residual is independent of $(B,M_2)$, then use that $M_1$ reduces conditional entropy by at most $nR_1$ bits. MSE bounds final entropy power from above. Interchanging roles gives the second inequality. Conditional EPI here follows by averaging the ordinary EPI in logarithmic form and applying Jensen, with zero coefficients handled directly.

For negative $\rho$ in this case $r\le t$. Reveal a common standard Gaussian factor to the decoder in the representation $A=\sqrt r F+\sqrt{1-r}N_1$, $B=\sqrt r F+\sqrt{1-r}N_2$ with independent standard normals. Conditional independence and the individual Gaussian bounds give $d\ge(1-r)(x+c^2y)\ge2c(1-r)\sqrt{xy}$, sufficient for (2).

For positive $\rho$ use the degraded-observation argument of Wagner. Giving $B^n$ to the decoder gives $H(M_1|B^n)\ge(n/2)\log_2(\alpha/d)$ by conditional Gaussian rate-distortion. As observations of $A$, $T$ and $B$ leave conditional variances $c^2\alpha/V$ and $\alpha$. The less informative Gaussian channel can be simulated from the more informative one by scaling and adding independent Gaussian noise, preserving each marginal with $(A^n,M_1)$. Hence
$$
I(M_1;T^n)-I(M_1;B^n)\le(n/2)\log_2^+(V/c^2)
$$
by data processing (in the stronger-$T$ ordering bound the conditional information by that for $A^n$). Now $n(R_1+R_2)\ge I(T^n;M_1,M_2)+H(M_1|T^n)$, with the first term at least $(n/2)\log_2(V/d)$. Combining gives $d^2\ge\alpha xy\min(V,c^2)$. Finally
$$
\frac{c^2}{V}=\frac{(k-u)^2(s+v)}{H\Delta}
$$
is nonincreasing in $s$ since $uv-k^2-vH=-(v-k)^2$. At $s=0$, $r=t$ and $c=(t\sqrt{v/u}-1)/(\sqrt{v/u}-t)\le t$, so $V\ge1-t^2$. This proves (2), also in the operational closure.

**Claim 2, fitting the rate split.** Set $p=x/(2L)$, $q=y/(2L)$. Seek Gaussian tests at rates $-\tfrac12\log_2 p,-\tfrac12\log_2 q$ using equality in the sum constraint. Then $z=pq$. Start with the successive corner describing $B$ first at its full rate, then $A$ conditionally. With $h=\alpha+r^2q$, sequential Gaussian conditioning gives
$$
E_{11}=ph,\qquad E_{22}=q(\alpha+r^2pq)/h,\qquad
d_{\rm test}=p[\alpha+(r-c)^2 q]+(1-p)c^2\alpha q/h .
$$
If $E_{11}\ge c^2 E_{22}$, then $ph^2\ge c^2 q\alpha$, so the last term is at most $c\sqrt{\alpha pq}$. The first term is at most $d/(2L)$ by (2), the last at most $d/2$. The opposite corner works analogously if there $E_{11}\le c^2 E_{22}$, by exchanging sensors and scaling the target by $-1/c$.

Otherwise interpolate continuously between these corners at fixed determinant until $E_{11}=c^2 E_{22}$. Explicitly, for added test precisions $b_i$, $(1/\alpha+b_1)(1/\alpha+b_2)=1/(\alpha pq)+r^2/\alpha^2$. Vary $b_1$ between its endpoint values and solve for $b_2$, monotone in the opposite direction. Both unconditional informations $\tfrac12\log_2(1+b_i)$ stay at least their assigned rates since they do at both endpoints. With sum equality these are exactly the needed individual constraints. At balance the distortion is $2c(\sqrt{\alpha pq+r^2p^2q^2}-rpq)\le2c\sqrt{\alpha pq}\le d$. This proves the upper bound without time sharing.

## Verification

First attempt. The problem was open with `lean_status: pending`, so no frozen Lean statement exists. I checked against the written fixed-distortion hull, rederived the corner diagonals using the determinant and cross term, and checked the floor, silence, zero rates, sign changes and order of limits. All computations are algebraic. No independent review or formal verification.

## Dead ends

The independent-noise CEO coupling for a positive sum fails for a difference. If a scalar Gaussian latent variable induces conditional independence, the product of its two observation covariances equals $r$ times its variance. For regression $A-cB$ this would force residual variance $(1-rc)(r-c)/r-V=-c\alpha/r<0$. The separate bounds in (2) leave slack when both sensors matter. Exact optimality at $\rho=1/2$ for standard deviation ratios above two and the general difference region remain unresolved here.

## References

- No prior filenames in this directory. Checked `problems/gaussian-ceo-correlated-noise.md` and `attempts/vector-gaussian-multiterminal-source-coding/2026-12-12-codex-new-r1-a.md` (separate marginal reconstructions, also points to Sun et al.).
- Wagner, Tavildar and Viswanath, [published 2008 paper](https://pramodv.ece.illinois.edu/pubs/WTV08.pdf), Lemma 3 and Appendix C, Lemma 8. Krithivasan and Pradhan, [author version](https://web.eecs.umich.edu/~pradhanv/paper/ittrans07_2.pdf), Theorems 3.1–3.2, Lemma 3.1 and Section 5. The lattice advantage for differences is known.
- Yang and Xiong, [ISIT 2011](https://yang-yang.wdfiles.com/local--files/publications/C_11_Aug_ISIT.pdf), introduction and Section II, including their account of Wagner's 2011 degradedness and genie bounds. Also checked their [improved lattice scheme abstract](https://research.monash.edu/en/publications/an-improved-lattice-based-scheme-for-lossy-distributed-compressio/). The comparison here is a coordinatewise Gaussian rate increment uniform over variances at fixed noise correlation, extending the sum-rate comparison to arbitrary splits.
- Web searches included “correlated observation noises CEO”, “Gaussian μ-difference”, “distributed compression of linear functions” and 2025–2026 Gaussian coding updates. Checked Sun et al., [2026 abstract](https://eurekamag.com/research/109/627/109627824.php) ($\mu$-sum assumption), and Chen, Sun and Xu, [2026 abstract](https://arxiv.org/abs/2612.09050) (finite alphabets). I did not locate the stated two-sided fixed-correlation bound in these checks. No priority claim.
