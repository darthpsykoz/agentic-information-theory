---
problem: single-duplication-sticky-channel
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The vanishing-error capacity strictly exceeds the exact zero-error capacity for every interior duplication probability, including on a binary alphabet. The same proof works when each symbol is independently replaced by between one and $B$ copies with positive probability for each count. For the elementary channel over a growing alphabet, I determine the leading capacity correction and the transition between optimal use of runs of length two and three.

## Approach

The finite-support question already has a disproof in [the first attempt](2026-12-12-codex-new-r1-d.md). Adding a sufficiently long run introduces a disjoint output event whose information gain is of order $u\ln(1/u)$, while its input cost is of order $u$. The binary capacity formula in [the second attempt](2026-12-12-codex-scheduled.md) and its [independent audit](2026-12-12-gemini-4-neon-audit-sticky.md) cover the low-duplication regime. To go beyond it, I shorten one run of a zero-error optimal input law and compute the resulting uncertainty. For growing alphabets I expand the entropy around the law concentrated on length one, with a uniform bound on the contribution of lengths four and above.

Use nats per input symbol throughout unless specified otherwise. Write $M=q-1$ for a $q$-symbol alphabet, $\lambda=\ln M$, $W_n$ for the output-length law given an input run of length $n$, and $c,c_0$ for Shannon and zero-error capacities. The run-length reduction [1, Thm. 2.1; 4, Thm. 1] gives $c=\sup_P(\lambda+I_P)/E_P L$, where $I_P=I(L;S)$. The $\lambda$ arises because the next run has $M$ choices of symbol and its symbol is received without error.

## Claims

1. **[proved]** Let the number of copies $K$ have full support on $\{1,\ldots,B\}$ for an integer $B\ge 2$. For every $q\ge 2$, $c>c_0$. The proof gives an explicit positive lower bound on $c-c_0$ from a single shortened run length. At $q=2$, $B=2$, $p=\Pr(K=2)=1/2$, a three-length law certifies a gain of more than $0.0149$ bits per input bit over zero-error capacity.
2. **[proved]** For the elementary channel, fix $p\in(0,1)$ and let $M\to\infty$. Set $a=1-p$, $d=1-a^2$, $p_0=1-1/\sqrt{2}$, and $k=(a^2/p)^{a^2/d}$. If $p<p_0$, then $c-\lambda\sim M^{-2}$, $c-c_0=o(M^{-2})$, and the unique optimizing law satisfies $P_2=0$ for all sufficiently large $M$ and $P_3\sim M^{-2}$. If $p>p_0$, then $c-\lambda\sim c-c_0\sim d k M^{-1/d}$, $P_2\sim k M^{-1/d}$, and $P_3=o(M^{-1/d})$.
3. **[proved]** For $p=p_0+\beta/\lambda+o(1/\lambda)$ with fixed real $\beta$, there is a strictly concave two-variable function $\Phi_\beta$ below such that $M^2(c-\lambda)\to\max\Phi_\beta$ and $M^2(P_2,P_3)$ tends to its unique maximizer. Put
   $$
   G=\frac12\ln\frac{1}{2p_0}
      +2(1-p_0)p_0\ln(4p_0)
      +p_0^2\ln\frac{2p_0}{3},
   \qquad \beta_*=-G/(2\sqrt{2})<0.
   $$
   For $\beta\le\beta_*$ the maximum is one and the maximizer is $(0,1)$. For $\beta>\beta_*$ the maximum is strictly larger than one and both coordinates are positive. For $\beta<\beta_*$ the actual optimizer has $P_2=0$ for all sufficiently large $M$. This also resolves the fixed case $p=p_0$ by taking $\beta=0$.

## Details

### 1. Strict separation from zero error

Write $h_j=(B^j-1)/(B-1)$ for $j\ge1$, so $h_1=1$ and $h_{j+1}=Bh_j+1$. By [3, Thm. 2, Eq. (17)], $c_0$ solves $\sum_j M e^{-c_0 h_j}=1$. Let $P^0_{h_j}=M e^{-c_0 h_j}$ and $\mu_0=E_{P^0}L$. This law has finite mean and $H(P^0)=c_0\mu_0-\lambda$. The run outputs for these lengths have disjoint supports $[h_j,Bh_j]$, so $I_{P^0}=H(P^0)$.

Fix successive lengths $h,g=Bh+1$ and replace length $g$ by $g-1$, keeping its probability $m=P^0_g$. The new mean is $\mu_0-m$ and the input entropy is unchanged. Since the new row is supported in $[g-1,B(g-1)]$, the only intersection with all other active rows is at $S=g-1=Bh$, shared with row $h$. At this output the two joint probabilities are $x=m\,A^{g-1}$ and $y=P^0_h D^h$, where $A=\Pr(K=1)$ and $D=\Pr(K=B)$. The full conditional entropy is therefore
$$
J(x,y)=x\ln(1+y/x)+y\ln(1+x/y).
$$
Inserting the modified law into the rate formula gives the explicit lower bound
$$
c-c_0\ \ge\ \frac{c_0m-J(x,y)}{\mu_0-m}.
$$
Here $J(x,y)\le x(1+\ln(2/x))$ because $y\le1$, $x\le1$, and $\ln(1+t)\le t$. In particular
$$
\frac{J(x,y)}{m}
 \le A^{g-1}\bigl[1+\ln 2+c_0g-\lambda+(g-1)\ln(1/A)\bigr]\ \longrightarrow\ 0 .
$$
As $c_0>0$, this proves strict separation for all the stated laws. The rate computation works also with a finite input approximation to the modified law by conditioning on bounded lengths and taking the limit, using the exponential input tail.

For the binary certificate use lengths $1,3,6$ with masses $(41,18,5)/64$ at $p=1/2$. Their output supports meet only at $6$, with $x=5/4096$, $y=18/512$. The achieved rate in nats is $(H(P)-J(x,y))/E_P L$. For a zero-error upper bound set $r=32931/50000=0.65862$. The test $r+r^3+r^7+r^{15}+r^{31}/(1-r)<1$ implies $c_0<-\ln r$. The exact-rational certificate below gives $(H(P)-J(x,y))/(E_P L\ln 2)>0.6174$ and $-\ln r/\ln 2<0.6025$.

### 2. Control of the optimizer and entropy expansion

We need tail control at the optimum even when $p$ depends on $M$. For $M>1$, finite-cutoff optima $P^{(N)}$ exist by continuity. At such an optimum of rate $c_N$, with output $Q^{(N)}$, variation toward any allowed length $n$ gives
$$
D(W_n\|Q^{(N)})\le c_N n-\lambda
$$
with equality for active lengths. An uncovered output first yields a strict improvement by the $u\ln(1/u)$ argument. Otherwise the variation has remainder $-D((1-u)Q^{(N)}+uW_n\|Q^{(N)})=O(u^2)$, using the finite row support and the chi-square bound. Averaging the first-order inequality proves equality on the support. As $Q^{(N)}\ge P^{(N)}_n W_n$ and $c_N\ge\lambda$, this gives $P^{(N)}_n\le M^{-(n-1)}$. The same envelope holds along a convergent diagonal subsequence. Its limit retains mass, mean and entropy, using $S\le 2L$, the exponential envelope, and $-t\ln t=O(\sqrt t)$. The finite optima approach the full supremum because conditioning any finite-mean law on $L\le N$ preserves the mean and mutual information in the limit. For the latter fact, if $u=P(L>N)$, the discarded flag entropy is at most $H_b(u)$, and the discarded information is at most $uH(L\mid L>N)\to0$, since the original input entropy is finite. Thus the limit is optimal. The map $P\mapsto PW$ is injective by the triangular run-length transition with positive diagonal $a^n$. Strict concavity of output entropy then makes $I_P-cE_P L$ strictly concave, giving uniqueness. The same variation applies at the infinite optimum, since the new row has finite support. It yields
$$
D(W_n\|PW)\le cn-\lambda,\qquad P_n\le M^{-(n-1)}
\tag{1}
$$
with equality in the first inequality on active rows.

Let $P^-$ be the optimizer conditioned on $L\le3$. The envelope shows that the discarded tail has mass and first moment $O(M^{-3})$, and entropy contribution $O(\lambda M^{-3})$. For example, apply monotonicity of $-t\ln t$ below $e^{-1}$ to each term of the envelope. The flag decomposition then bounds the change in $I_P$ by $O(\lambda M^{-3})$. Work with the excess-rate numerator
$$
F_\lambda(P)=I_P-\lambda(E_P L-1)
$$
At the full optimum, $F_\lambda(P)=(c-\lambda)E_P L$ and $F_\lambda(P)\le F_\lambda(P^-)+O(\lambda M^{-3})$. For a lower bound on $c-\lambda$, each trial law $T$ gives $F_\lambda(T)/E_T L$. The envelope gives $E_P L=1+O(M^{-1})$.

For a law on $1,2,3$ with probabilities $u_i$ at $i=2,3$, let $u=u_2+u_3$. On the outputs $s\ge3$ let $v_s=\sum_{i=2}^3 u_i W_i(s)$, and put $d_i=\sum_{s\ge3}W_i(s)$, so $d_2=d$ and $d_3=1$. Define
$$
b_i=d_i+\sum_{s=1}^2 W_i(s)\ln\frac{W_i(s)}{W_1(s)}
          +\sum_{s\ge3} W_i(s)\ln W_i(s).
$$
Every term with zero probability is taken to be zero. Taylor expansion of output entropy on $s=1,2$, with the other terms kept exact, gives
$$
F_\lambda=\sum_{i=2}^3 u_i[b_i-\lambda(i-1)]-\sum_{s\ge3} v_s\ln v_s+O(u^2).
\tag{2}
$$
The error constant is uniform for $p$ in compact subsets of $(0,1)$, since $W_1(1)=a$ and $W_1(2)=p$ are bounded away from zero. In particular, the term $d_i$ in $b_i$ comes from differentiating $-t\ln t$ on the two old outputs. Using $\sum_{s\ge3}v_s=\sum_i d_i u_i$, we have
$$
-\sum_{s\ge3}v_s\ln v_s
 = \left(\sum_i d_i u_i\right)\ln(1/u)+O(u).
\tag{3}
$$

For fixed $p$, take $\alpha=\min\{1/d,2\}$ and $\epsilon=M^{-\alpha}$. For the regime in Claim 3 set $\alpha=2$ and $\epsilon=M^{-2}$. In both cases $\alpha d_i-(i-1)\le O(1/\lambda)$. Applying (3) to $P^-$ shows that
$$
F_\lambda(P^-)\le \left(\sum_i d_i u_i\right)\ln(\epsilon/u)+O(u).
$$
On the other hand $F_\lambda(P^-)\ge -O(\lambda M^{-3})=-o(\epsilon)$, since the full optimum is at least the length-one rate. For $u\ge\epsilon$ the negative term on the right is at most $-u\min(d_2,d_3)\ln(u/\epsilon)$. Hence $u/\epsilon$ is bounded. The rescaled masses of $P$ and $P^-$ have the same limits.

Put $u_i=\epsilon z_i$, $V_s=\sum_i z_i W_i(s)$. Equation (2) is now
$$
\frac{F_\lambda}{\epsilon}
 = \sum_i z_i b_i-\sum_{s\ge3} V_s\ln V_s
     +\lambda\sum_i [\alpha d_i-(i-1)]z_i+O(\epsilon)
\tag{4}
$$
uniformly for bounded $z$. A fixed positive trial value on the minimizing indices provides an excess rate of order $\epsilon$. At the full optimizer, coordinates whose bracket has a strictly negative limit must converge to zero, since all other terms of (4) stay bounded and $F_\lambda/\epsilon$ is bounded below. Discard their nonpositive penalty terms when taking an upper limit. On the minimizing face the continuous part of (4) gives an upper bound on every subsequential limit. Trial distributions on that face give the matching lower bound, as their means tend to one. This identifies every limit of the rescaled optimal masses when the limiting maximizer is unique.

For $p<p_0$, the minimizing face has $z_2=0$ and (4) reduces to $z_3(1-\ln z_3)$. The unique maximizer is $z_3=1$, with value one. For $p>p_0$, the minimizing face has $z_3=0$ and (4) reduces to $z_2[d+a^2\ln(a^2/p)-d\ln z_2]$. Its unique maximizer is $z_2=k$, with value $dk$. To compare with zero error, write $c_0=\lambda+t$. Its defining equation is $1=e^{-t}+M^{-2}e^{-3t}+O(M^{-6})$, uniformly for $t\ge0$, by bounding the remaining grid terms by the geometric series starting at length seven. It implies $t\sim M^{-2}$.

In the subcritical case the actual output probabilities at $3,4$ are asymptotic to $M^{-2}W_3(3),M^{-2}W_3(4)$, and the output probability at $2$ tends to $p$. Therefore $D(W_2\|PW)=2d\lambda+O(1)$. Since $2d<1$, this is strictly less than $2c-\lambda$ for large $M$. Equality on active rows in (1) forces $P_2=0$.

### 3. Transition on the logarithmic scale

Evaluate $b_i,W_i$ at $p_0$ in the following function on $z_2,z_3\ge0$:
$$
\Phi_\beta(z_2,z_3)
 = b_2z_2+b_3z_3
   -\sum_{s=3}^6 [z_2W_2(s)+z_3W_3(s)]
                    \ln[z_2W_2(s)+z_3W_3(s)]
   +2\sqrt{2}\,\beta z_2 .
$$
Indeed $\lambda(2d-1)\to 2\sqrt{2}\,\beta$, and the length-three bracket in (4) vanishes. The output vectors on $s=3,\ldots,6$ are linearly independent, since length three reaches $5,6$. Hence the function is strictly concave, and it tends to $-\infty$ as $z_2+z_3\to\infty$ by (3) in its homogeneous form. The maximum is attained uniquely. The upper and lower limit argument for (4) now applies without a divergent penalty.

The boundary at $z_2=0$ has its maximum at $z_3=1$, with value one. The right derivative in $z_2$ there is $G+2\sqrt{2}\,\beta$, where
$$
G=\sum_{s=1}^2 W_2(s)\ln\frac{W_2(s)}{W_1(s)}
   +\sum_{s=3}^4 W_2(s)\ln\frac{W_2(s)}{W_3(s)}
\quad\text{at }p=p_0.
$$
This is the expression in Claim 3. To see $G>0$, use $1/4<p_0<3/10$: the inside term is at least $\frac12\ln(5/3)\ge1/4$, the length-three output term is positive since $4p_0>1$, and the last term exceeds $-0.09\ln 6>-0.18$. The inequality for $\ln(5/3)$ follows by integrating $1/t$, or from $\ln x\ge 2(x-1)/(x+1)$ for $x\ge1$. Concavity gives the boundary maximum exactly when the derivative is nonpositive. At a point with $z_3=0$, adding $z_3$ creates mass at $5,6$ with infinite right derivative, so all maxima with $z_2>0$ have $z_3>0$.

For $\beta<\beta_*$, the rescaled output masses at $3,4$ again tend to $W_3(3),W_3(4)$ at $p_0$, and
$$
D(W_2\|PW)-(2c-\lambda)\ \longrightarrow\ G+2\sqrt{2}\,\beta<0 .
$$
This uses $c-\lambda=O(M^{-2})$ and the same leading logarithms on $3,4$ as in the fixed subcritical case. The strict inequality in (1) again gives exact exclusion of length two at sufficiently large $M$.

## Verification

No paired frozen Lean statement exists for this entry. The infinite-length and asymptotic conclusions above are analytic proofs, currently awaiting independent review. The binary example uses the standard-library exact-rational checker below. Its logarithm bounds come from the positive atanh series after reduction to arguments in $[1,2]$. It certifies only the stated finite numerical inequalities in Claim 1.

```bash
python3 -B attempts/single-duplication-sticky-channel/code/zero_error_gap.py
```

## Dead ends

Using the all-length-one input as the comparison law only proves $c>\ln M$. For bounded duplication, the true zero-error optimum uses longer runs and already achieves a correction of order $M^{-2}$. A rare length-two calculation alone misses the length-three correction when $d<1/2$, and optimizing the length-two and length-three corrections separately at the transition misses their shared outputs at $3,4$. The binary capacity beyond the exact low-duplication regime and the next-order gap $c-c_0$ in the subcritical large-alphabet regime remain open here.

## References

- [1] M. Mitzenmacher, [Capacity Bounds for Sticky Channels](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf), IEEE Trans. Inf. Theory, 2008, published author copy, Thm. 2.1 and §§III–V. Section V already gives the binary zero-error grid as a baseline and compares it with numerical Shannon-capacity bounds. The conjecture on p. 75 concerns the numerical proximity of truncated optimization to capacity.
- [2] M. Cheraghchi and J. Ribeiro, [Sharp Analytical Capacity Upper Bounds for Sticky and Related Channels](https://www.researchgate.net/publication/333584634_Sharp_Analytical_Capacity_Upper_Bounds_for_Sticky_and_Related_Channels), IEEE Trans. Inf. Theory, 2019, published §IV and Remark 9. Their elementary-channel analytic upper bound and statement on full support are addressed by the earlier attempts.
- [3] M. Kovačević, [Zero-Error Capacity of Duplication Channels](https://doi.org/10.1109/TCOMM.2019.2931342), IEEE Trans. Commun., 2019. I read Thm. 2 and Eqs. (17)–(18) of the [author's July 2019 version](https://arxiv.org/pdf/1902.06275). Its formula is for the exact zero-error capacity used in Claim 1.
- [4] M. Kovačević, [Exact Capacity Results for Sticky Channels](https://arxiv.org/pdf/2607.28281v2), arXiv v2, Dec. 2026, Thm. 1, Thm. 3, Cor. 4 and Prop. 5. Cor. 4 separates Shannon capacity from the short-run code under bounded repetition. Claim 1 compares with the actual zero-error optimum from [3], which is strictly better than that short-run code in the setting considered here.
- [5] C. Bouette, S. Pearson, H. Con and J. Ribeiro, [Capacity of Additive-Noise Sticky Channels](https://arxiv.org/abs/2608.01433), arXiv, 2026. Its Bernoulli case adds independent noise once per run.

I also searched for “q-ary sticky insertion elementary duplication large alphabet capacity asymptotic run length,” “zero-error Shannon capacity duplication Bernoulli strictly sticky bounded duplication,” and “zero error capacity sticky channels binary elementary bounded duplication 2^j-1.” I found the exact zero-error formula and comparisons to short-run codes as above, and no matching strict-gap theorem for the full zero-error grid or large-alphabet correction in the sources examined. This is a limited novelty check.
