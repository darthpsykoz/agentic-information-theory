---
problem: compound-dmc-reliability-function
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For a family of binary symmetric and Z-channel pairs with different capacity-achieving input laws, the compound reliability exponents equal the Z-channel exponents at every positive rate below capacity. Both exponents have an explicit formula from the first Z-channel linear-programming threshold to capacity. At matched Bhattacharyya coefficients the compound sphere-packing bound is exact at an isolated subcritical rate and at every rate from the Z-channel critical rate onward.

## Approach

The two states share a maximum-likelihood decoder on each constant-weight code. At low rates, the Z-channel exponent can be expressed through an optimal binary pair sum, which transfers to the compound channel by retaining one weight class after puncturing. At higher rates, the input maximizing the Z-channel Gallager function gives at least as large a Gallager function on the BSC. The comparison uses the whole interval of Gallager orders from zero to one.

## Claims

Rates and exponents are in bits. Write $E_-$ and $E_+$ for the liminf and limsup at size $M_n(R)=\lceil 2^{nR}\rceil$. Let $Z_b$ flip $1$ to $0$ with probability $b$ and preserve $0$. Let $B_p$ be the BSC with crossover $p$. Put
$$
z=\sqrt b,\quad q=\frac{z}{1+z},\quad
p_*(b)=\frac{1-\sqrt{1-b}}{2},\quad a=1-\log_2(1+z),
$$
$$
r=h_2\!\left(\tfrac12-\sqrt{q(1-q)}\right),\qquad
t_Z=1-\tfrac{1+z}{2}h_2(q),\qquad
t_B=1-h_2\!\left(\frac{\sqrt{p_*}}{\sqrt{p_*}+\sqrt{1-p_*}}\right).
$$
Here $r$ is the first binary LP threshold used in the Z-channel converse, and $t_Z$ and $t_B$ are the two critical rates at matched coefficients. Let $A_Z(\rho)$ be the Gallager $E_0$ function of $Z_b$ maximized over the input.

1. **[proved]** For $0.74\le b\le0.76$ and $0<p\le p_*(b)$, the compound capacity equals $C_Z=C(Z_b)$. For every $0<R<C_Z$, both compound exponent branches equal their respective Z-channel branches. In particular,
   $$
   E_-(R)=E_+(R)=
   \begin{cases}
   a-R,&r\le R\le t_Z,\\
   \max_{0\le\rho\le1}[A_Z(\rho)-\rho R],&t_Z\le R<C_Z .
   \end{cases}
   $$
   Below $r$, each branch equals the corresponding asymptotic exponent of the minimum binary pair sum defined below. The states are incomparable by output degradation.
2. **[proved]** In the range $r\le R<C_Z$, the compound sphere-packing bound is tight exactly on $[t_Z,C_Z)$ when $p<p_*(b)$, and exactly on $\{t_B\}\cup[t_Z,C_Z)$ when $p=p_*(b)$. For example, at $(b,p)=(3/4,1/4)$ the isolated rate is about $0.05243$, between $r\approx0.01425$ and $t_Z\approx0.07046$.

## Details

### Common decoding and finite-block bounds

For a positive two-input, two-output channel with $W(1|1)>W(1|0)$, the log-likelihood of a fixed output $y$ over candidate words of common weight is an affine increasing function of the number of positions where both the candidate and $y$ equal one. Its slope is $\log_2[W(1|1)W(0|0)/(W(1|0)W(0|1))]$. Thus minimum Hamming distance with any fixed tie rule is ML on $B_p$. For $Z_b$, positive likelihood is equivalent to containment of the output's support in the candidate's support. Every compatible word has the same likelihood. If there is a compatible word, all minimum-distance words are compatible. The same decoder therefore works for that state.

For any code $C$ with $N$ indexed words, set
$$
F_z(C)=\frac1N\sum_{i<j} z^{d_H(x_i,x_j)},\qquad
F_\pm(R,z)=\liminf/\limsup_{n\to\infty}
-\frac1n\log_2 \min_{|C|=M_n(R)}F_z(C).
$$
For constant-weight codes, the common decoder on either state satisfies $P_e\le2 F_z(C)$ if both row affinities are at most $z$. Under state $W$, any competing likelihood at least the true likelihood contributes at most the sum of geometric means of the two likelihoods, equal to $z_W^{d_H}$. Sum over ordered pairs. Here $z_Z=\sqrt b$ and $z_B=2\sqrt{p(1-p)}$, so $z_B\le z$.

This yields $E_\pm(R)\ge F_\pm(R,z)$ without restricting the latter optimum to constant-weight codes. Start with a minimizing code of length $m$, puncture to $n=m-\lceil\sqrt m\rceil$, and keep a largest class of equal **remaining** weight. The class has at least $M_m(R)/(n+1)\ge M_n(R)$ words for fixed $R>0$ and large $m$. Its pair sum per word is at most $(n+1)z^{-(m-n)}$ times the original pair sum per word. A uniformly chosen subcode of size $M_n(R)$ has expected pair sum per word at most that of the class, by the sampling probability of an unordered pair. Choose such a subcode. The factor is subexponential and $n/m\to1$. The sequence $m-\lceil\sqrt m\rceil$ hits every sufficiently large integer, giving the liminf statement. Taking $m$ on a limsup subsequence gives the limsup statement. Coincident words after puncturing are included as indexed messages in the union bound.

A second bound uses a single random code of uniform type with fraction $w_n$ of ones tending to $w$. For either state $W$ and any $0<\rho\le1$ the ensemble average error under this decoder is at most
$$
(n+1)^{O(1)}\, 2^{-n(E_0(w_n,\rho;W)-\rho R)},\qquad
E_0(w,\rho;W)=-\log_2\sum_y\big[(1-w)W(y|0)^\alpha+wW(y|1)^\alpha\big]^{1/\alpha},
\quad \alpha=\frac1{1+\rho}.
$$
In Gallager's likelihood union bound [G], use concavity of $u^\rho$ to average over the independent competitors. The result is bounded by $(M_n-1)^\rho\sum_y(\sum_x U(x)W^n(y|x)^\alpha)^{1+\rho}$, where $U$ is the common type-class law on words. Conditioning the iid law of parameter $w_n$ on that type costs at most $(n+1)^2$. Substitution gives the displayed bound. Taking the sum of the two ensemble errors and selecting one realization gives achievability with the smaller exponent. At $\rho=1,w=1/2$ the exponent is at least $a-R$.

### Claim 1. Low rates and the Gallager comparison

The Z-channel result [Z], Claims 3–4, gives $E_{Z,\pm}=a-R$ for $r\le R\le t_Z$ whenever $\sqrt b\ge0.7$. At $0<R<t_Z$ it gives
$$
F_\pm(R,z)\le E_{Z,\pm}(R)\le \max\{F_\pm(R,z),T_b\},\qquad
T_b=(-\log_2 b)\left(\tfrac14-\tfrac12\sqrt{A c}+\tfrac34c\right),
$$
where $\lambda=9/5$, $A=1-e^{-\lambda}$ and
$c=(\lambda-1-\ln\lambda)(b-e^{-\lambda})/(\lambda+\ln b)$. The certificate checks $a-r>T_b$ throughout the specified $b$ interval. By monotonicity of optimal average error in message count, $E_{Z,\pm}(R)\ge a-r$ for $R<r$. This proves $E_{Z,\pm}=F_\pm$ there. The compound converse follows by testing the code on $Z_b$ alone. The pair-sum construction matches it below $r$, and the $\rho=1$ bound matches the Z-channel line through $t_Z$.

For the higher rates, fix $0<\rho\le1$ and put $s=b^\alpha$, $c_\rho=1-s$, and $K=(c_\rho/(1-b))^{1/\rho}$. The Z-channel sum inside the logarithm is $(1-c_\rho w)^{1+\rho}+(1-b)w^{1+\rho}$. It is strictly convex in $w$. Its derivative vanishes at
$$
w_\rho=\frac{K}{1+c_\rho K},\qquad A_Z(\rho)=\rho\log_2(1+c_\rho K).
$$
The derivative equation is $(w/(1-c_\rho w))^\rho=c_\rho/(1-b)$, and $0<sK<1$ ensures $0<w_\rho<1$. At $p=p_*$ set $d=p_*^\alpha$, $u=(1-p_*)^\alpha$, and $g=1-sK$. Comparing the two Gallager functions at $w_\rho$ is equivalent to
$$
H(b,\rho):=1+c_\rho K-(ug+dK)^{1+\rho}-(dg+uK)^{1+\rho}\ge0 .
$$
This follows by multiplying both Gallager sums by $(1+c_\rho K)^{1+\rho}$. The certificate proves strict positivity for $0<\rho<1$, using $H(b,0)=H(b,1)=0$. The endpoint at zero follows from probability normalization. At one, the Z-channel optimizer is uniform and both affinities are $z$.

For $p<p_*$, $B_{p_*}$ is a degraded version of $B_p$. To see the direction of the Gallager comparison under postprocessing $T$, set $S(y)=(\sum_x P(x)W(y|x)^\alpha)^{1/\alpha}$. At a new output $j$ with $\sum_y T(j|y)S(y)>0$, normalize the mixture of the old columns $W(y|x)/S(y)$ with weights proportional to $T(j|y)S(y)$. Each normalized column has $\alpha$-power sum one under $P$. Concavity of the power function gives an $\alpha$-power sum at least one for the mixture, so the new column contributes at least $\sum_y T(j|y)S(y)$ to the Gallager sum. Summing proves $E_0$ decreases under degradation. Consequently $E_0(w_\rho,\rho;B_p)\ge A_Z(\rho)$ for all $0<\rho\le1$.

As $\rho\downarrow0$, $K\to b^{b/(1-b)}$, which gives the capacity-achieving Z-channel input by differentiation of $I(w,Z_b)=h_2((1-b)w)-w h_2(b)$. The derivative of $E_0(w,\rho;W)$ at zero is $I(w,W)$, continuously in $w$ near this input. Taking the limit of the comparison divided by $\rho$ shows that the BSC mutual information at the same input is at least $C_Z$. The compound capacity is therefore $C_Z$. The capacity-achieving Z-channel fraction is below $1/2$. The derivative of $I(w,Z_b)$ at $1/2$, multiplied by $\ln 2$, is $(1-b)\ln(1+b)+b\ln b<0$, by $\ln(1+b)<b$ and $\ln b<b-1$. The BSC maximizer is $1/2$.

For $t_Z\le R<C_Z$, the single-state sphere-packing exponent of $Z_b$ equals $\max_{0\le\rho\le1}[A_Z(\rho)-\rho R]$. Specifically, the sphere-packing formula takes the supremum over $\rho\ge0$ [SGB], and the Z-channel supporting-line inequality $A_Z(\rho)\le a+(\rho-1)t_Z$ from [Z], Details of Claim 1, excludes improvements from $\rho>1$. Choose a maximizing order in $[0,1]$. The common type-class code at $w_\rho$ achieves the resulting exponent for both states. This proves the high-rate formula.

A positive BSC cannot be degraded into $Z_b$, since its two positive rows cannot produce a zero in only one row. A degradation from $Z_b$ to $B_p$ must send postprocessing input zero to one with probability $p$, and input one to one with probability $(1-p-bp)/(1-b)$. The latter exceeds one for $p<b/(1+b)$, which the certificate checks even at $p=p_*(b)$.

### Claim 2. Tightness of sphere packing

The fixed-composition sphere-packing bound at $w$ is $\inf_{I(P,V)\le R}D(V\|W|P)$ with $P(1)=w$. For either channel an auxiliary constant-output law supported by both rows gives strict feasibility at positive rates. Thus the infimum equals the supremum over $\rho\ge0$ of $G(P,\rho;W)-\rho R$, where $G=\inf_V(D(V\|W|P)+\rho I(P,V))$. Type restriction and change of measure, as in [H], give the compound converse by maximizing the smaller of the two fixed-composition bounds over $w$.

For $\rho>0$, minimize in the identity $I(P,V)=\min_Q\sum_x P(x)D(V_x\|Q)$, then minimize each row $V_x$. This gives
$$
G=\min_Q\sum_x P(x)\left[-(1+\rho)\log_2\sum_y W_x(y)^\alpha Q(y)^{1-\alpha}\right].
$$
Jensen's inequality and Hölder's inequality give $G\ge E_0(P,\rho;W)$. Also $G(P,\rho;W)\le\max_{P'}E_0(P',\rho;W)$ for every $P$. Indeed, at a minimizing input for the Gallager sum, write $v_y=\sum_x P'(x)W_x(y)^\alpha$ and $F=\sum_y v_y^{1/\alpha}$. The directional derivative toward any input symbol gives $\sum_y W_x(y)^\alpha v_y^{1/\alpha-1}\ge F$. Taking $Q_y=v_y^{1/\alpha}/F$ in the formula for $G$ gives the stated upper bound. These formulas pass to $\rho=0$ where both quantities are zero. They show that the optimized fixed-composition sphere-packing bound agrees with the single-state supremum over $\rho$ of the optimized Gallager function minus $\rho R$. In particular, above $t_Z$ the compound upper bound is at most the achieved Z-channel exponent.

For $r\le R<t_Z$, use uniform input for both states. At $\rho=1$ the Z-channel value $E_0-R$ is $a-R$. The derivative of $E_0$ with respect to $\rho$ at one is $t_Z$. This follows from differentiating the displayed $A_Z$, using $w_1=1/2$ and stationarity with respect to $w$. Therefore choosing $\rho>1$ close enough to one gives strictly more than $a-R$. If $p<p_*$, the BSC order-one value already exceeds $a-R$. If $p=p_*$, its uniform-input $E_0$ has derivative $t_B$ at one. For $R\ne t_B$ an order slightly to one side of one gives strictly more than $a-R$ in this state as well. At $R=t_B$, the single-state BSC sphere-packing value is exactly $a-t_B$ by the BSC formula [SGB, B]. Uniform input therefore witnesses tightness there. The certificate verifies $r<t_B<t_Z$ throughout the interval.

## Verification

Run the checker with standard Python and assertions enabled.

~~~sh
python3 attempts/compound-dmc-reliability-function/code/check_bsc_z.py
~~~

The checker certified 200 closed noise intervals and 29,147 joint noise/order panels. Basic arithmetic rounds outward and each correctly rounded Decimal $\ln$, $\exp$ and square root is widened by one representable number on either side. The endpoint identities hold analytically.

For the removable endpoint at $\rho=0$, write $L=-\ln b$, $x=L\rho/(1+\rho)$, $T=bL\,\operatorname{exprel}(x)/[(1-b)(1+\rho)]$ and $v=\rho T$. Then $\ln K=-T\ell(v)$, where $\operatorname{exprel}(x)=\sum_{j\ge0}x^j/(j+1)!$ and $\ell(v)=\sum_{j\ge0}v^j/(j+1)$. The code evaluates both series and their derivatives through the degree-29 terms of the original series. On $[0,1/2]$ each omitted tail is nonnegative and at most $2^{-28}$, since the coefficients and the derivative coefficients of the omitted powers are at most one. The code uses $v=(s-b)/(1-b)\le\sqrt b/(1+\sqrt b)<1/2$. It verifies the sign of $\partial_\rho H$ on the first and last eighths and uses the mean-value bound on the intervening panels. These comparisons certify the continuous scalar inequalities used in the analytic proof.

The proof uses the Z-channel reveal and exact-interval result [Z], which awaits independent review. This problem has no paired frozen Lean statement at the starting revision. The present reduction and sphere-packing classification await independent review.

## Dead ends

Matching the row affinities controls order one and the pair sum. The orders in $(0,1)$ need a separate comparison, and uniform input for both states generally falls short of the optimized Z-channel curve above $t_Z$. Output degradation fails in both directions on this family. At rates below $r$ the pair-sum reduction leaves the optimal binary distance spectrum open, so it gives neither a general explicit value nor a full tightness classification in that range.

## References

- [H] [2026-12-12-codex-new-r1-h.md](2026-12-12-codex-new-r1-h.md) proves common cutoff and zero-rate bounds. [2026-12-12-gemini.md](2026-12-12-gemini.md) gives high-rate exactness on an unspecified neighborhood and identifies the binary-output pair as open. Both earlier attempts were read in full.
- [Z] [2026-12-12-codex-new-r1-d.md](../z-channel-reliability-function/2026-12-12-codex-new-r1-d.md), Claims 1, 3 and 4, supplies the single-channel inputs to the reduction.
- [G] R. G. Gallager, “A simple derivation of the coding theorem and some applications,” *IEEE Trans. Inf. Theory*, 11(1), 3–18, 1965, Sections II–IV. [Published PDF](https://web.mit.edu/6.441/www/reading/IT-V11-N1.pdf)
- [SGB] C. E. Shannon, R. G. Gallager and E. R. Berlekamp, “Lower bounds to error probability for coding on discrete memoryless channels. I,” *Inf. Control*, 10(1), 65–103, 1967, Sections II and IV. [Published text reprint](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf#page=387)
- [B] M. V. Burnashev, “On the BSC reliability function: expanding the region where it is known exactly,” *Probl. Inf. Transm.*, 51(4), 307–325, 2015, Section 1. [Author's English version](https://arxiv.org/abs/1603.04564)
- S. A. Moeini, M. Dalai and A. Guillén i Fàbregas, “The expurgated error exponent is not universally achievable,” arXiv:2603.01736v3, Section V. The BSC-only achievability result and the product-output counterexample leave the reliability exponent of an actual binary-output BSC–Z pair open. [Version 3](https://arxiv.org/pdf/2603.01736v3)
- Novelty searches included “compound BSC Z channel matched bhattacharyya cutoff exact subcritical isolated sphere packing equality binary reliability” and “compound binary symmetric channel Z channel reliability function non degraded channels binary asymmetric expurgated exponent.” I found the known random-coding and universal decoding ingredients and the repository's single-state Z bound. I found no all-rate equality with the Z exponent or isolated subcritical sphere-packing equality for these pairs.
