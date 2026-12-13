---
problem: jscc-dispersion-network-degenerate
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I obtain the second-order expansion for the stated lossless decoder-side-information problem with a finite-alphabet DMC. The encoder can switch between channel variances using the conditional **mean** of source surprisal given its observation. Two binary source pairs with identical conditional surprisal laws can have different second-order coefficients at every fixed error probability.

## Approach

Yaguchi and Hayashi already obtained a switched Gaussian convolution for an ordinary message source. Here the encoder sees only the source word, so it must average each candidate’s error over the conditional side information before choosing an input type. I bound the optimal error on both sides by minimizing a conditional tail over input types, then split the source variance into predictable and residual parts.

## Claims

Use natural logs. Put $J=-\log P_{S|T}(S|T)$, $m(S)=E[J|S]$, $b(S)=\operatorname{Var}(J|S)$,
$A=\operatorname{Var}(m(S))$, $B=E b(S)$, so $\mathcal V=A+B$. For input law $p$ set
$$
v(p)=\sum_{x:p_x>0}p_x\operatorname{Var}_{Y\sim W_x}
\left[\log\frac{W_x(Y)}{(pW)(Y)}\right].
$$
Let $v_-,v_+$ be its minimum and maximum over $I(p,W)=C$. Write $\Phi_d$ for the CDF of $N(0,d)$ with variance $d$, including $\Phi_0(u)=1_{\{u\ge0\}}$.

1. **[proved]** If $H=0$, every $k$ is feasible, so there is no finite maximum. Otherwise let $\rho=C/H$, $Z\sim N(0,\rho A)$ and define
   $$
   F(r)=E\min_{v\in\{v_-,v_+\}}\Phi_{v+\rho B}(r+Z).
   $$
   Then for every $0<\varepsilon<1$,
   $$
   k^*(n,\varepsilon)=\rho n+\frac{\sqrt n}{H}
   \inf\{r:F(r)\ge\varepsilon\}+o(\sqrt n).
   $$
2. **[proved]** For $H>0$ the proposed Gaussian substitution with the usual channel choice ($v_-$ below half error, $v_+$ above) holds if $v_-=v_+$ or $A=0$. Otherwise it strictly underestimates the coefficient at every error level. More generally, with $W,H,\mathcal V$ fixed and $v_-<v_+$, the coefficient increases strictly with $A$.

## Details

**Proof of 1.** At zero conditional entropy the decoder knows the source almost surely. Take $H>0$. For a source word $s$ and side word $t$ write $j(s,t)=-\log P(s|t)$. For each input $n$-type $p$, fix any word $x$ of that type and set
$$
i_p(x,y)=\log\frac{W^n(y|x)}{(pW)^n(y)},\qquad
L(a)=\sum_{s:P(s)>0} P(s)\min_p
\Pr\{i_p(x,Y^n)-j(s,T^k)\le a\mid S^k=s\}.
$$
Inside the probability, draw $T^k$ given $s$ and independently $Y^n$ given $x$. The distribution of the difference is invariant to permuting $x$. With $D=(n+1)^{|\mathcal X|}$ and $\gamma>0$, the minimum error $e(k,n)$ satisfies
$$
L(-\gamma)-De^{-\gamma}\le e(k,n)\le L(\gamma)+De^{-\gamma}.
$$

For the converse, use each actual codeword's type. On the lower-tail event for $-\gamma$, $P(s|t)W^n(y|x)\le e^{-\gamma}(pW)^n(y)$. For fixed $t,y$ at most one word decodes correctly. Summing this bound over $y$ separately for each type, then averaging over $t$, bounds correct decisions on the event by $De^{-\gamma}$. Its total probability is at least $L(-\gamma)$.

For achievability, independently for each $s$ draw a uniform word of a minimizing type for $L(\gamma)$. Decode the unique candidate with $i_p(x,y)-j(s,t)>\gamma$ using its own type, breaking failures arbitrarily. Ignore zero posterior or zero likelihood candidates. The expected output law for each candidate is bounded by $D(pW)^n$, since $p^n$ conditioned on its own type is uniform and that type has probability at least $1/D$ (it is a multinomial mode, as moving a count from a surplus to a deficit increases probability). Given the true word, $t,y$, each false candidate $s'$ therefore passes with probability at most $De^{-\gamma}P(s'|t)$ by Markov's inequality. Sum over competitors and average to obtain a deterministic code.

Take $\gamma=\log(nD)$ and $(kH-nC)/\sqrt n\to r$. Define
$$
u_n=\frac{\sum_i m(s_i)-nC}{\sqrt n},\qquad
d_n=\frac{\sum_i b(s_i)}n .
$$
Under the source $(u_n,d_n)\Rightarrow(r+Z,\rho B)$ by the CLT and law of large numbers. For fixed $s,p$ the conditional tail at $a=\pm\gamma$ is the CDF of the centered difference $(i_p-j-E[i_p-j\mid s,x])/\sqrt n$ at
$$
u_n+\sqrt n(C-I(p,W))+a/\sqrt n.
$$
Its variance is $v(p)+d_n$ by conditional independence. On positive-probability outcomes the individual channel log ratios lie between the log of the smallest positive transition and $\log n$ since each used letter has mass at least $1/n$. Source summands are bounded. Also $v$ is continuous even at the boundary, since a disappearing row contributes at most $O(p_x(1+\log^2 p_x))$, and retained rows converge on their supports. Hence the extrema exist by compactness.

Consider any deterministic sequence with $u_n\to u$, $d_n\to\rho B$, excluding $u=0$ if $v_-+\rho B=0$. Along $p_n\to p$ the centered difference converges to $N(0,v(p)+\rho B)$ by Lindeberg's theorem (maximum normalized summand tends to zero), or by Chebyshev at zero variance. For a lower bound on the minimum take a subsequence attaining its liminf and extract convergent minimizing types. If the limit is off capacity the threshold diverges to $+\infty$ and the probability tends to one. Otherwise drop the nonnegative capacity gap for a lower bound, giving at least $\Phi_{v(p)+\rho B}(u)$. This is at least the smaller endpoint CDF by monotonicity in variance at fixed sign.

Conversely round each extremizing input to types within $O(1/n)$ in total variation. The gap is $O((\log n)/n)$ by $I=H(pW)-\sum_x p_x H(W_x)$ and the modulus of $-z\log z$ at zero. Both endpoint CDFs are thus attainable as limits for the respective types. This proves convergence of the minimum for either threshold.

To average, couple $(u_n,d_n)$ to converge almost surely by Skorokhod representation and draw source words conditionally on these statistics, preserving each marginal. The excluded point has probability zero unless $A=0$, $r=0$ and $v_-+\rho B=0$. Bounded convergence and the two bounds give $e(k,n)\to F(r)$ at all continuity points of $F$.

The integrand as a function of $r+Z$ uses $v_-$ on the negative half and $v_+$ on the positive half. It is a right-continuous CDF, possibly with a jump at zero. Convolution with a nondegenerate Gaussian makes it continuous and strictly increasing. When $A=0$ the explicit halves are strictly increasing wherever their values are interior away from zero, with any constant halves at zero or one. Thus arbitrarily close on either side of the stated quantile there are continuity points with values strictly below and above $\varepsilon$, respectively, even for a pure step. Error is nondecreasing in $k$ since one can fix a final source and side symbol pair of no worse conditional error and discard the last estimate, using independence of the prefix. Rounding the two corresponding lengths to integers brackets the maximum for large $n$ and proves the expansion.

**Proof of 2.** Equal endpoints give $\Phi_{v_-+\rho\mathcal V}(r)$ by Gaussian addition. For $A=0$ inversion of the two halves directly gives the claimed channel choice, including zero coefficient at half error. For $A_2>A_1$ write $Z_2=Z_1+U$ with independent Gaussian increment of variance $\rho(A_2-A_1)$. For fixed $Z_1$, averaging either endpoint CDF for split 2 over $U$ gives the corresponding CDF for split 1. Averaging the minimum gives strictly less than minimizing those averages, since each endpoint strictly wins on one open half-line and both signs occur. Thus $F_2(r)<F_1(r)$ everywhere. Since $F_2$ is continuous and strictly increasing and $F_1$ is continuous here ($B_1>0$), all quantiles strictly increase. Comparison with the algebraic split $A_1=0$ proves the strict Gaussian gap.

For an example take $S=T\oplus N$ with independent $T\sim\mathrm{Bern}(q)$ and $N\sim\mathrm{Bern}(1/4)$. Compare $q=1/2$ and $q=1/4$. The law of $J$ depends only on $N$, with two distinct values. In the first case $S$ is independent of $N$, in the second $\Pr(S=1|N)$ takes distinct values, so $A$ changes from zero to positive. Both have informative $T$ and $B>0$. Use the eight channel rows given by cyclic shifts of $(1/2,1/2,0,0)$ and $(a,c,c,c)$, $c=(1-a)/3$, choosing $1/4<a<1$ by continuity for entropy $\log 2$. Output entropy is at most $\log 4$, attained by mixing each family uniformly, so both achieve $C=\log 2$. Their variances are zero and positive respectively. Even strictly positive rows work. Replace the first vector by $(1/2-\delta,1/2-\delta,\delta,\delta)$ and match the second vector's entropy to it for small $\delta>0$. The second entropy is continuous and strictly decreasing in $a>1/4$ (derivative $\log(c/a)$), so its matching parameter converges to the original one. The two variances remain distinct by continuity, and every row now has positive variance against the uniform output required for capacity.

## Verification

This is the first attempt. The problem is open with `lean_status: pending`. No frozen statement was available for comparison or formal verification. I checked the encoder's information constraint, vanishing type masses, zero variances, and inversion at a jump by hand. No independent review or priority claim. The scope is the stated finite DMC problem. The related MAC, lossy, feedback and third-order questions remain outside this argument.

## Dead ends

Switching on $j(s,t)$ would exploit the residual variance as if the encoder knew $t$. Claim 2 shows a strict discrepancy when $B>0$ and the endpoints differ. Fixing one capacity input loses the predictable fluctuation benefit when $A>0$. A normal approximation dividing by the conditional standard deviation also fails at zero variance, which is why the proof brackets the quantile away from jumps.

## References

Repository searches for JSCC, conditional varentropy and switched Gaussian found no earlier treatment here. Web searches included “joint source channel coding second order side information at decoder dispersion”, “switched Gaussian convolution” with “side information”, and “Slepian-Wolf coding over broadcast channels” with “second-order”. I checked the following author/preprint versions.

- [Yaguchi and Hayashi](https://arxiv.org/pdf/1701.03290), §VI, Theorem 2, (40)–(42), switched convolution for a Markov message over a DMC. The extension here places only $\rho A$ in the switching variable and adds $\rho B$ to both channel variances.
- [Wang, Ingber and Kochman](https://arxiv.org/pdf/1109.6310), (9) and Theorem 1 on unequal protection, and [Kostina and Verdú](https://arxiv.org/pdf/1209.1317), Theorem 10 and Appendix discussion around (231), for the point-to-point comparison.
- [Chang](https://arxiv.org/pdf/0901.3596), abstract and introduction, decoder side information at the error-exponent scale.
- Recent scope checks, [Li and Li](https://arxiv.org/pdf/2510.20241), abstract on second-order Wyner–Ziv and related bounds, and [Mahmood, Viswanathan and Du](https://arxiv.org/pdf/2606.07933), abstract and introduction on unknown-channel lossy JSCC. I did not find the decoder-only conditional split in these checks.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
