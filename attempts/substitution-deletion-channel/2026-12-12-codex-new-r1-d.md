---
problem: substitution-deletion-channel
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

The fraction of the surviving-bit BSC capacity retained after synchronization loss tends to **one** as $p\uparrow 1/2$, uniformly in the deletion probability. It is strictly below one at every interior $p$ in the high-deletion limit, ruling out both constancy and strict decrease. I also give finite optimizations approximating $L(p)$ with explicit uniform error, but leave the global shape and a closed form open.

## Approach

Send independent fair signs in constant blocks. A repeated sign carries almost the information that independent signs would carry when the expected number of copies is small compared with $(1-2p)^{-2}$. The cost of revealing every block length is too large. Instead I bound how much information the noisy output can carry about the block boundaries given the signs. Coarse observations of occasional cumulative counts suffice for this bound. They have bounded entropy per observation and allow the remaining drift to be charged at the small divergence between the two BSC rows.

For the interior approximation I compare two ordinary deletion probabilities by repeating each bit and marking the first survivor of each group. This works with independent flips on every copy.

## Claims

Write $q=1-d$, $\rho=1-2p$, $h=H_2$, $a(z)=1-h((1-z)/2)$, $c=a(\rho)$ and $F(q,p)=C(1-q,p)/q$. All information quantities are in bits.

1. **[proved]** $L(p)=\inf_{0<q<1}F(q,p)$ exists, as follows already from Rahmati–Duman (13). For every $q$ and $n$, let $U_n(q,p)$ be the maximum block mutual information divided by $nq$, and put $r=q/[-\ln(1-q)]$. Then
   $$
   0\le U_n(q,p)-L(p)
   \le \frac{\log_2(n+1)}{nq}+(1-r)c+h(r).
   $$
   In particular $L(p)=\lim_{k\to\infty}U_{k^2}(1/k,p)$ with uniform error $O((\log k)/k)$.
2. **[proved]** Uniformly over $0<q<1$ as $\rho\downarrow0$,
   $$
   0\le 1-\frac{F(q,p)}c=O(\rho^{2/5}).
   $$
   Thus $L(p)\sim (1-2p)^2/(2\ln 2)$ as $p\uparrow1/2$, and $L(p)>0$ throughout $0<p<1/2$.
3. **[proved]** $L(p)\le c-\min\{c/8,a(\rho^2/2)/4\}$ for every $0<p<1/2$. Consequently each point of the ratio $L(p)/c$ is exceeded by all points sufficiently close to $1/2$ on its right.

## Details

**1. Finite approximation.** Write $A_n(q,p)=nqU_n(q,p)$. Revealing the split between the outputs of two consecutive input blocks gives subadditivity of $A_n$ by the product channel bound, so $A_n/n$ tends to its infimum. Conversely, concatenate independent copies of an optimizing $n$-bit input. Revealing the output lengths restores the separate block outputs at an entropy cost at most $\log_2(n+1)$ per block. Taking the number of blocks to infinity gives
$$
U_n-\frac{\log_2(n+1)}{nq}\le F(q,p)\le U_n\le c,
$$
where the last bound reveals the whole survival mask, independent of the input.

For $0<s<q$, first retain with probability $s/q$, then use the $q$-survival channel with flips. Conditional on the first mask, the mutual information is at most $A_J(q,p)$ with $J\sim\mathrm{Bin}(n,s/q)$, $A_0=0$. Thus $A_n(s,p)\le\mathbb E A_J(q,p)$. Divide by $n$ and pass to the limit using $J/n\to s/q$ and boundedness of $A_J/J$ for $J>0$. This proves $F(s,p)\le F(q,p)$ and the infimum formula.

For the reverse estimate fix an integer $b\ge1$ and take $s=1-(1-q)^{1/b}$. Repeat every symbol of an $n$-bit word $b$ times before the $s$-survival channel. In the resulting output $Y$ of length $K$, let $B$ mark the first survivor of each nonempty group. The marked subsequence has exactly the $q$-survival channel law including its independent substitutions. Also $\mathbb E K=nbs$ and $\mathbb E|B|_1=nq$. Hence
$$
H(B\mid Y)\le H(B\mid K)\le nbs\,h(q/(bs)).
$$
Indeed, given $K=k>0$, subadditivity and concavity bound the entropy by $k h(\mathbb E[|B|_1\mid K=k]/k)$. Average by Jensen with weights $k\Pr(K=k)/\mathbb E K$. The empty mask costs zero. Data processing applied to $(Y,B)$ gives
$$
A_n(q,p)\le A_{nb}(s,p)+nbs\,h(q/(bs)).
$$
Take $n\to\infty$ first, then $b\to\infty$, using $bs\to-\ln(1-q)$. We obtain $L(p)\ge r F(q,p)-h(r)$, proving the claim since $1-q\le r\le1$.

This gives an effective approximation for computable $p$. Each channel row is a finite sum over masks of products of survival and flip probabilities. For example, search priors on $2^n$ words with denominator $D$, rounding down and distributing the missing units to distinct coordinates. Total variation is at most $\delta=2^n/D$. For $\delta\le1/2$, the change in mutual information is at most $h(\delta)+2\delta(n+1)$ before normalization. The output alphabet has fewer than $2^{n+1}$ words, so coupling the outputs with mismatch probability at most $\delta$ and revealing the mismatch flag bounds the output entropy change by $h(\delta)+\delta(n+1)$. Averaging the row entropies costs at most another $\delta(n+1)$. This computation is very large.

**2. Low-bias bound.** Choose positive integers $\ell,u$ and set $m=\ell q$, $M=um\ge1$. For $G$ groups of $u$ blocks each, send an independent fair sign per block, repeated $\ell$ times. Write $X$ for the sign vector, $D$ for the vector of survivor counts per block, and $Y$ for the concatenated noisy output. I prove
$$
F(q,p)\ge c(1-\rho^2m/2)-\frac{5}{M}
          -4 J_p\frac{\sqrt M}{m},
\qquad
J_p=\rho\log_2\frac{1-p}{p}.
\tag{1}
$$

*Information when the counts are known.* For a single fair sign $V$ and $k$ independent BSC observations $Z_1,\ldots,Z_k$ given $V$, let $P_j$ denote the preceding observations $Z_1,\ldots,Z_{j-1}$. Conditional independence yields
$$
I(V;Z_j\mid P_j)=c-I(Z_j;P_j).
$$
Both $V$ and $Z_j$ are fair. With $w=\mathbb E[V\mid P_j]$, $I(Z_j;P_j)=\mathbb E a(\rho w)\le\rho^2\mathbb E a(w)=\rho^2 I(V;P_j)\le\rho^2(j-1)c$. The last inequality follows by subadditivity of entropy and conditional independence. The contraction by $\rho^2$ follows by integrating the series for $\operatorname{arctanh}$, which gives
$$
a(z)=\frac1{\ln2}\sum_{i\ge1}\frac{z^{2i}}{2i(2i-1)}
$$
also at $|z|=1$ by continuity and monotone convergence. Summing over $j$ gives at least $c(k-\rho^2 k(k-1)/2)$. The block counts are independent binomials with second factorial moment at most $m^2$, independent of $X$. Therefore
$$
I(X;Y\mid D)\ge GMc(1-\rho^2m/2).
$$

*Information about the hidden counts.* Independence gives
$$
I(X;Y)\ge I(X;Y\mid D)-I(D;Y\mid X).
$$
Let $S_g$ be the cumulative number of survivors after group $g$, starting from $S_0=0$. Write $w_0=\lceil\sqrt M\rceil$, $T_g=\lfloor S_g/w_0\rfloor$ and $R=(T_1,\ldots,T_G,S_G)$. Each integer-valued increment
$$
E_g=T_g-T_{g-1}-\lfloor M/w_0\rfloor
$$
has $\mathbb E|E_g|\le\sqrt M/w_0+2\le3$ by the variance bound $M$ for a group's count and rounding. Comparing its law with $2^{-|j|}/3$ on the integers gives $H(E_g)\le\log_2 3+3<5$. The increments recover the rounded counts and the final remainder takes $w_0$ possible values. Thus
$$
H(R)\le5G+\log_2 w_0.
$$

To bound $I(D;Y\mid X,R)$, construct predicted boundaries from $R$. Use $A_g=w_0T_g$ for $0\le g<G$ and $A_G=S_G$. Within group $g$ put the predicted boundary after block $j$, $1\le j<u$, at
$$
\min\{A_g,A_{g-1}+\lfloor jm\rfloor\}.
$$
These boundaries are ordered, allowing empty blocks. Without clipping, the expected absolute error is at most $(w_0-1)+1+\sqrt M$, by the variance bound for the first $j$ block counts in this group. Clipping cannot make the error exceed the larger of its old value and $S_g-A_g\le w_0-1$, since the true boundary is at most $S_g$. Thus every boundary, including group ends, has expected absolute error at most $4\sqrt M$. A position assigned to a different block must lie between a true boundary and its prediction, so the expected number of such positions is at most $4Gu\sqrt M$.

Given $X,R$, take as reference law $Q_{X,R}$ the product of BSC rows at those predicted signs, with length exactly $S_G$. Given $X,D,R$ the actual law is the product at the true signs. Their divergence is at most $J_p$ per misassigned position and zero elsewhere. Subtracting the nonnegative average divergence of $P_{Y\mid X,R}$ from the same reference gives
$$
I(D;Y\mid X,R)
\le \mathbb E D_{\rm KL}(P_{Y\mid X,D,R}\Vert Q_{X,R})
\le 4Gu\sqrt M\,J_p.
$$
Since $R$ is a function of $D$, the cost before revealing $R$, $I(D;Y\mid X)$, is at most $H(R)$ plus this bound. Divide by $GM$, the expected number of survivors, and take $G\to\infty$ with all other parameters fixed to obtain (1).

Choose $\ell=\lceil\rho^{-8/5}/q\rceil$ and $u=\lceil\rho^{-4/5}\rceil$. Then $m$ and $M$ are within constant factors of $\rho^{-8/5}$ and $\rho^{-12/5}$ respectively, uniformly in $q$. As $c\sim\rho^2/(2\ln 2)$ and $J_p/c\to4$, all three relative errors in (1) are $O(\rho^{2/5})$. This proves the uniform estimate and hence the stated asymptotic for $L$. Positivity for all smaller $p$ follows by adding independent flips to simulate any larger crossover below $1/2$ and using data processing.

**3. Strict interior gap.** Take $n=2$, $q=1/2$, so $nq=1$. Write $t$ for the probability of unequal input signs. The output length is independent of the input. With one survivor, the conditional output entropy given the word is $h(p)$ on equal words and one on unequal words, so the information is at most $(1-t)c$. With two survivors the product of the output signs has mean $\rho^2(1-2t)$. Encoding the first sign and this product bounds output entropy by $2-a(\rho^2(1-2t))$. Conditional entropy is $2h(p)$. Weighting these cases by $1/2$ and $1/4$ bounds the information by
$$
c-\tfrac12 tc-\tfrac14 a(\rho^2(1-2t)).
$$
If $t\ge1/4$ the first loss is at least $c/8$. Otherwise the second is at least $a(\rho^2/2)/4$. Apply Claim 1 and then Claim 2.

## Verification

Analytic derivation only, with no external numerical inputs. I checked the order of limits in the repetition comparison and the distinction between entropy charged for the coarse counts and divergence charged for the residual alignment. In particular the reference output always has the correct length, including on the empty-output event. The problem has `lean_status: pending` and no paired frozen Lean statement in this checkout. These arguments address the Markdown channel and have no independent review or formal verification.

## Dead ends

Charging the full entropy of the counts in Claim 2 loses even the leading term. For example, at fixed $q=1/2$ a block count has entropy at least one bit by conditioning on all but one trial, while $mc\to0$ with the chosen scaling. Charging the full counts at group ends only would still introduce a logarithm into this estimate. Rounding cumulative counts avoids that expense without accumulating rounding errors.

The two-bit bound does not compare optimizers at distinct noise levels. Neither it nor BSC degradation, which orders the unnormalized capacities, decides whether the ratio is strictly increasing or has local reversals. The upper and lower estimates on the relative deficit also have different powers of $\rho$.

## References

There were no earlier files in `attempts/substitution-deletion-channel/`. I checked primary sources using searches including “deletion substitution channel capacity high deletion asymptotics normalized”, “high substitution binary symmetric channel capacity low SNR”, “synchronization errors capacity per unit cost” and “high deletion capacity effective convergence rate”. The main candidate for novelty is the uniform small-bias estimate in Claim 2. I did not find it in the following sources.

- M. Rahmati and T. M. Duman, [Upper Bounds on the Capacity of Deletion Channels Using Channel Fragmentation](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf), IEEE Trans. Inf. Theory, 2015, Sec. III-C, (13). Their $s$ is the crossover conditional on survival. The monotonicity in Claim 1 is theirs.
- A. Aghajan and T. M. Duman, [Lower Bounds on Deletion Channel Capacity in the High-Deletion Regime via Channel Composition](https://arxiv.org/pdf/2611.36585), November 2026 preprint, Sec. III, Corollary 8. Their all-deletion-rate lower bound (13), divided by $q$, tends to $-0.4043$ as $p\uparrow1/2$. Here the lower bound approaches the BSC upper bound in relative terms. Their repetition comparison for pure deletions is related to Claim 1.
- Y.-C. Huang, U. Niesen and P. Gupta, [Energy-Efficient Communication in the Presence of Synchronization Errors](https://arxiv.org/abs/1301.6589), abstract. The energy-efficiency analogy concerns Gaussian transmission and discrete channels with a zero-cost symbol. The present result uses equiprobable binary signs and charges every transmitted position.
- [2026-12-03-codex-scheduled.md](../deletion-channel-high-d-limit/2026-12-03-codex-scheduled.md), related pure-deletion attempt, Claim 3. The first-survivor mask entropy estimate there applies to Poisson multiplicities. Claim 1 uses binomial groups directly with a BSC on each survivor.
