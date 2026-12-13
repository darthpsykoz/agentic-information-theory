---
problem: renyi-resolvability-exponent
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I obtain a single-letter formula for the expected divergence in the question for every finite order above two. A binary identity channel separates this exponent strictly from the joint codebook-output divergence exponent in Yu's Theorem 4.

## Approach

The logarithm caps the exponential contribution of an exceptionally large likelihood moment. I truncate whole codewords for the upper bound and use independent copies and random signs to show that the same truncation suffices for the lower bound.

Use bits, restrict to the supports of $P=P_X$ and $P_Y$, and write $p=\alpha>2$. For $r\in\{2,p\}$ put
$$
a_r(x)=\sum_y P_Y(y)\left(\frac{W(y|x)}{P_Y(y)}\right)^r,\qquad
h_r(V)=\sum_x V(x)\log_2 a_r(x).
$$
Define $[u]_+=\max(u,0)$ and
$$
F_r=\min_{V\in\mathcal P(\operatorname{supp}P)}
\left\{D(V\|P)+[rR-h_r(V)]_+\right\}.
$$

## Claims

1. **[proved]** Unless all supported rows equal $P_Y$, the requested limit exists and equals $[\min(F_2,F_p)-R]_+$ for every $R\ge0$. In the exceptional case the divergence vanishes identically and the exponent is $+\infty$.
2. **[proved]** For the identity channel with $P=(1/64,63/64)$, $p=3$, $R=13/4$, the requested exponent is at least $5/8$ while Yu's joint divergence exponent is strictly below $1/2$. This rate exceeds both the deterministic threshold and the rate condition of Yu's theorem.

## Details

**Proof of Claim 1.** At blocklength $n$ let $\nu=P_Y^{\otimes n}$, $L=W^n(\cdot|X^n)/\nu$ for $X^n\sim P^{\otimes n}$, and $S=M^{-1}\sum_i L_i$ for independent copies, $M=\lceil 2^{nR}\rceil$. Thus $\mathbb E L=1$ pointwise and $\int L\,d\nu=1$ surely. All norms use $\nu$. Put
$$
A_r=\|L\|_r^r,\quad t_r=A_r/M^r,\quad
B_r=M\mathbb E(1\wedge t_r),\quad
B_r'=M\mathbb E[(1\wedge t_r)\mathbf1_{\{A_r\ge4^r\}}].
$$
Write $\lesssim$ for an inequality up to a positive factor depending only on $p$. We prove
$$
1\wedge\max_r B_r'
\ \lesssim\ \mathbb E D_p(S\nu\|\nu)
\ \lesssim\ (1+n\log_2(1/\min_y P_Y(y)))\, [1\wedge(B_2+B_p)].
$$

**Upper bound.** Call a row good when both $t_r\le1$. The probability of any bad draw is at most $B_2+B_p$, and always $D_p\le n\log_2(1/\min_y P_Y(y))$ by the maximum density bound. Set $U=L\mathbf1_{\rm good}$ and $T=M^{-1}\sum_i U_i$. On the all-good event $T=S$ and $(p-1)D_p=\log_2\int T^p\,d\nu$. With $f(u)=u^p-1-p(u-1)\ge0$, the contribution of this event to the mean is therefore at most a constant times $\int\mathbb E f(T)\,d\nu$, by $\ln z\le z-1$ and normalization on the event.

Fix an output point. Write $\mu=\mathbb E U\le1$, $v=\mathbb E U^2/M$, $b=\mathbb E U^p/M^{p-1}$, $z=\mathbb E T^p$. Replace the $M$ summands $\mu/M$ in $\mu$ successively by $U_i/M$. The intermediate sums $T_i=\mathbb E[T\mid U_1,\ldots,U_i]$ have $p$th moments at most $z$. Taylor's formula on the nonnegative half-line gives
$$
(s+d)^p-s^p-ps^{p-1}d\lesssim s^{p-2}d^2+|d|^p
$$
for $s,s+d\ge0$, by bounding the second derivative along the segment. Each increment $d=(U_i-\mu)/M$ is independent of $s=T_{i-1}$ and centered. Taking expectations and summing gives $z-\mu^p\lesssim vz^{1-2/p}+b$, using $\mathbb E|U-\mu|^p\le 2^p\mathbb E U^p$. If $z\le2$ this is $O_p(v+b)$ (constant depending only on $p$). Otherwise $z-\mu^p\ge z/2$, so either $z\lesssim b$ or $z\lesssim v^{p/2}$. Hölder gives $v^{p-1}\le\mu^{p-2}b$, hence $v^{p/2}\le v+b$ by splitting at $v=1$. Thus
$$
\mathbb E f(T)\lesssim v+b+(1-\mu).
$$
The first two terms integrate to at most $B_2+B_p$ and the last integrates to the probability of a bad row. Combining with the unconditional maximum density bound proves the upper estimate.

**Lower bound.** For either $r$, $f(u)\gtrsim |u-1|^r$ for $u\ge0$, by the quadratic behavior at one, growth at infinity and strict convexity elsewhere. Since $\int f(S)\,d\nu=\int S^p\,d\nu-1$, the logarithm gives $D_p\gtrsim 1\wedge\|S-1\|_r^r$. By the triangle inequality and an independent copy $S'$,
$$
\mathbb E D_p\gtrsim \mathbb E[1\wedge\|S-S'\|_r^r].
$$
The differences $g_i=(L_i-L_i')/M$ are independent and symmetric, so we can insert independent uniform signs $\epsilon_i$ in their sum. For fixed $g_i$ set $w=\sum_i g_i^2$. Pointwise $\sum_i\epsilon_i g_i$ has second moment $w$ and fourth moment at most $3w^2$ by expansion. Thus with probability at least $1/12$ its square is at least $w/2$ by Cauchy–Schwarz (also true at $w=0$). Let $H$ be the integral of $w^{r/2}$ over points passing that test and $K=\int w^{r/2}\,d\nu$. Then $0\le H\le K$ and $\mathbb E_\epsilon H\ge K/12$. Consequently
$$
\mathbb E_\epsilon[1\wedge\|\textstyle\sum_i\epsilon_i g_i\|_r^r]
\ge 2^{-r/2}\mathbb E_\epsilon H/\max(1,K)
\gtrsim 1\wedge\sum_i\|g_i\|_r^r,
$$
since $r\ge2$. For independent $Z_i=1\wedge\|g_i\|_r^r$, the mean of $1\wedge\sum_i Z_i$ is at least $1-(1-\mathbb E Z_1)^M\gtrsim 1\wedge(M\mathbb E Z_1)$ by comparison with $1-\prod_i(1-Z_i)$.

Finally, conditional on $L$ with $\|L\|_r\ge4$, the nonnegative variable $\int L^{r-1}L'\,d\nu$ has mean at most $\|L\|_r^{r-1}\le A_r/4$. With probability at least half it is at most $A_r/2$, forcing $\|L-L'\|_r\ge\|L\|_r/2$ by Hölder against $L^{r-1}$. This yields $M\mathbb E Z_1\gtrsim B_r'$ and proves the lower estimate.

**Taking the limit.** For input type $V$, multiplication gives $A_r=2^{nh_r(V)}$. Its type probability lies between $(n+1)^{-|\mathcal X|}2^{-nD(V\|P)}$ and $2^{-nD(V\|P)}$ by the multinomial type bounds. Since $2^{nR}\le M\le2^{nR+1}$, the polynomial number of types and continuity give $-n^{-1}\log_2 B_r\to F_r-R$ by approximating a minimizer with types. The same holds for $B_r'$ in the nonconstant case. Indeed $a_r\ge1$ with strict inequality on a positive-mass set by strict Jensen, so $h_r(P)>0$. Any $V$ with $h_r(V)=0$ has cost at least $rR$, strictly worse than $P$ for $R>0$ and worse than $P$ at $R=0$ since then $V\ne P$. Hence types approximating a minimizer eventually pass the cutoff. The two bounds now agree in exponent, including at zero exponent. If every supported row is $P_Y$, then $S=1$ surely.

**Proof of Claim 2.** On the identity channel $a_r(x)=P(x)^{1-r}$. For any $0\le s\le1$,
$$
F_r-R\ge (sr-1)R-\log_2\sum_x P(x)a_r(x)^s
$$
by $[u]_+\ge su$ and nonnegativity of divergence to the normalized tilted law proportional to $P a_r^s$. Taking $(r,s)=(2,1),(3,1/2)$ gives respectively $R-1$ and $R/2-1=5/8$. In contrast, $c=\sum P a_3=64+64/63$ lies strictly between $2^6$ and $2^{2R}$. Thus Yu's (25), converted to bits, applies and has second branch $2R-\log_2 c<1/2$. Independently, grouping the triples in $S^3$ by equality of indices gives
$$
\mathbb E\int S^3\,d\nu-1
=\frac{3(M-1)(2^n-1)+c^n-1}{M^2}.
$$
Both terms decay exponentially, so taking half the log of one plus this expression gives joint exponent $\min(R-1,2R-\log_2 c)$ even with the ceiling.

For any rate above one, integer counts bounded by $\lfloor(M+2^n)P^{\otimes n}(x^n)\rfloor$ can be chosen to total $M$ since the capacities sum to at least $M$. They give $D_\infty\le\log_2(1+2^n/M)\to0$, verifying the deterministic rate condition.

## Verification

First attempt. The problem was open with `lean_status: pending` and no paired frozen Lean statement. This is an unverified analytic solution claim for the written i.i.d. question only. I checked the truncation under the logarithm, the ceiling, zero-probability symbols, zero exponent and independence. As a further check, for constant $a_r$ the formula reduces in the nonconstant-channel case to $[\min_r((r-1)R-\log_2 a_r)]_+$. The general best-codebook and quantum questions remain outside this proof.

Web queries included `"Rényi resolvability" "exponents" Yu 2026 iid soft covering order 2 expected divergence`, `"Rényi Resolvability, Noise Stability" Yu iid exponent alpha greater 2` and `"Rényi resolvability" "exponent" expected divergence random codebooks 2026 Yu quenched`. I also searched the repository for resolvability and soft covering. I found no matching formula for this averaging convention in the sources checked. No priority claim.

## Dead ends

Applying Yu's Theorem 4 directly would exchange $\mathbb E\log Z$ and $\log\mathbb E Z$ for $Z=\int S^p\,d\nu$. Jensen gives only one direction and Claim 2 rules out exponential equivalence even above Yu's rate condition. Also, discarding bad rows changes normalization, so using $\int T^p\,d\nu-1$ off the all-good event could introduce a negative term. The nonnegative Taylor remainder avoids this.

## References

- No prior files in `attempts/renyi-resolvability-exponent/`. The related `attempts/channel-simulation-permutation-invariant/2026-12-01-gemini-4-neon-type-covering-resolution.md` discusses simulation of empirical types, a different target.
- L. Yu and V. Y. F. Tan, [Rényi Resolvability and Its Applications to the Wiretap Channel](https://arxiv.org/pdf/1707.00810), Theorem 3, (58)–(59) and Remark 18, (60). The random codebook is included in the joint divergence.
- L. Yu, [Rényi Resolvability, Noise Stability, and Anti-contractivity](https://arxiv.org/pdf/2402.07660), Theorem 4, (25) and the opening calculation in the proof of Lemma 11, which explicitly places the codebook expectation inside the logarithm.
- S.-B. Li, H. Qiu and X. Zhang, [Reliability Functions of Quantum Soft Covering and Privacy Amplification via a Mixed-Order Rényi Divergence](https://arxiv.org/pdf/2607.27015), §5.1 and Theorem 11. The displayed performance definition also takes the logarithm of the expected moment.
