---
problem: covert-broadcast-channel-capacity
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

A receiver-specific converse limits how much the other message can help hide transmission. It gives an exact keyless region for a class including erasure degradations, with a binary example where the weak receiver needs the strong user's message to achieve positive throughput under deterministic encoding. A second example contradicts sufficiency in Tan–Lee's **arXiv v3** key-rate formula.

## Approach

Condition on the weak message and telescope output divergences against silence, changing one coordinate at a time. Compare the weak output separately with the warden and with the strong output. The two comparisons generally generate different input mixtures, but proportional divergences remove this mismatch.

## Claims

Use nats, label silence by $0$, and assume additionally that $Q_0$ is outside the convex hull of active warden rows and that both users' rows are dominated by their respective innocent rows. Write $W_Z=Q$ and
$$
D_j(p)=D(pW_j\|W_j(\cdot|0)),\qquad d_j(x)=D_j(\delta_x),\qquad j=1,2,Z.
$$
A profile is a finite nonnegative weighted list $(w,t,r)$ with $0\le t\le1$, $r$ a law on active symbols, $p=(1-t)\delta_0+tr$. Define
$$
 b=\sum w r,\quad A=d_1\cdot b,\quad E=d_Z\cdot b,\quad
 B_j=\sum w D_j(p)/t,\quad B=B_2,\quad C=B_Z.
$$
At $t=0$ the quotient is zero by Taylor expansion. Require
$$
 G(b)=\sum_{z:Q_0(z)>0}\frac{(\sum_{x\ne0}b_x(Q_x(z)-Q_0(z)))^2}{Q_0(z)}\le2.
$$
At most $|\mathcal X|+2$ entries suffice by conic Carathéodory applied to $(b,B_1,B,C)$.

1. **[proved]** Every achievable pair admits a profile with $L_2\le B$ and $B\ge C$. This holds even with private encoder randomness. With shared key entropy at most $(k+o(1))\sqrt{n\delta}$ replace the latter condition by $B+k\ge C$.
2. **[proved]** Suppose $D_1(p)=cD_2(p)$ for all $p$, $c\ge1$, and some profile has $B>C$ and $A-(c-1)B>E$. For deterministic encoding the exact keyless region is the union over profiles satisfying
   $$
   B\ge C,\quad L_2\le B,\quad L_1+cL_2\le A,\quad A-(c-1)L_2\ge E.
   $$
   If $I_p(X;Y_1)\ge I_p(X;Z)$ for every $p$, the last constraint is redundant, the witness need only have $B>C$, and the result also holds with private randomness.
3. **[proved]** Another exact case, for either encoder convention, is $D_1(p)\ge D_2(p)\ge D_Z(p)$ for all $p$, with strict second inequality somewhere and $d_1(x)>d_Z(x)$ for some active $x$. The region is the union of $L_1\le A-B_1$, $L_2\le B$ over profiles.
4. **[proved]** In the binary examples below, the first channel has a positive weak-user ceiling strictly below its unrestricted-key intercept. In the second example the weak user needs strictly positive normalized key even at a boundary point satisfying (29)–(30) of Tan–Lee v3 with zero key rate.

## Details

**1. Converse.** Write $s=\sqrt{n\delta}$, $b_{n,x}=s^{-1}\sum_i\Pr(X_i=x)$ for active $x$. By the chain rule and convexity,
$$
 nD(Q_0+(s/n)\textstyle\sum_x b_{n,x}(Q_x-Q_0)\|Q_0)\le\delta.
$$
Pinsker and positive distance from the active hull bound $\|b_n\|_1$. Taylor expansion gives $G(b_n)\le2+o(1)$. Fano remainders are $o(s)$ since each message log size $m_j$ satisfies $(1-P_e)m_j\le1+s d_j\cdot b_n$ by conditioning on the key and bounding mutual information by expected codeword divergence against silence.

Let $T=(M_2,S)$ with constant $S$ in the keyless case. Put $F_j=\mathbb E_T D(P_{Y_j^n|T}\|W_j(\cdot|0)^{\otimes n})$, using $Y_Z=Z$. Then
$$
 F_2\ge m_2-o(s),\quad F_Z\le m_2+H(S)+\delta,\quad
 m_1\le s d_1\cdot b_n-F_1+o(s).
$$
Indeed $F_j$ is mutual information with $T$ plus unconditional divergence. The last bound follows by giving $T$ to user 1 and expanding $I(X^n;Y_1^n|T)$.

For $j=Z$ or $1$, take $p_i=P_{X_i|T,Y_2^{i-1},Y_{j,i+1}^n}$. Then
$$
 F_2-F_j=\sum_i\mathbb E[D_2(p_i)-D_j(p_i)],\qquad
 F_2\le\sum_i\mathbb E D_2(p_i).
$$
For the identity telescope the conditional divergences of $(Y_2^i,Y_{j,i+1}^n)$ against corresponding innocent products. In each difference the common coordinates cancel by the chain rule, and memorylessness without feedback gives the two mixture rows. The inequality adds future conditioning in the forward chain rule by convexity. Each realized mixture contributes weight $t\Pr(p_i=p)/s$, $t=1-p(0)$, skipping $t=0$. This reproduces $b_n$. Taking $j=Z$ proves Claim 1 after passing to limits. Indeed the list mass equals $\|b_n\|_1$, so the cardinality bound and continuity give compactness, also for taking the closure.

**2. Matching the bounds.** Taking $j=1$ gives $F_1\ge c F_2$ since $c\ge1$. Thus $m_1+c m_2\le s d_1\cdot b_n+o(s)$. For a deterministic keyless code,
$$
 s d_Z\cdot b_n=I(M_1,M_2;Z^n)+D(P_{Z^n}\|Q_0^{\otimes n})\le m_1+m_2+\delta.
$$
Combining gives the last constraint with the stated direction. Under the mutual information order, $A-B_1\ge E-C$ by summing $I_p(X;Y_j)=p\cdot d_j-D_j(p)$ divided by $t$ (including its limit). This proves redundancy and the witness assertion.

Here is the coding argument for any profile with $B_1\ge B>C$, $A-B_1+B>E$, $G(b)<2$. It achieves the corner $(A-B_1,B)$ in closure. Approximate zero $t$ by small positive values, retaining strict margins when $D_1\ge D_2$ as in both applications. Use a cloud letter $U$ with one distinct value per entry of probability $(s/n)w/t$, conditional input law $p$, and remaining probability assigned to a default letter sending $0$. Generate independent product clouds indexed by $M_2$ and independent conditional product satellites per cloud indexed by $M_1$. Fix the resulting codebook publicly after selection.

For $j=1,2,Z$, $n I(U;Y_j)=s B_j+O(1)$ by subtracting the output divergence from silence, while $n I(X;Y_1|U)=s(A-B_1)$ and $nI(X;Z)=sE+O(1)$. Choose normalized log sizes $a,b'$ just below $A-B_1,B$ with $b'>C$, $a+b'>E$. If $A=B_1$ take one satellite and omit its decoding test. Both users decode the cloud, then user 1 decodes the satellite given the true cloud in the error analysis. For each test use the corresponding information density threshold equal to log code size plus $\epsilon s$, with $\epsilon>0$ smaller than all rate gaps. Wrong candidates contribute at most $e^{-\epsilon s}$ per test by independence (conditional for satellites) and the likelihood ratio identity. True densities concentrate exponentially in $s$ at any fixed positive multiple of $s$ from their means by Bernstein. Indeed on the sampled support the increments are uniformly bounded for a fixed finite profile, and are $O(s/n)$ on the default letter, giving total variance $O(s)$. This also applies to the two warden densities below.

For the induced warden law $R$ and ensemble mean $P_Z^n$, Jensen gives
$$
 \mathbb E D(R\|P_Z^n)\le
 \mathbb E\log(1+e^{\imath(U^n;Z^n)-m_2}
                 +e^{\imath(X^n;Z^n)-m_1-m_2})=o(1).
$$
Condition on the transmitted cloud, satellite and output. Other clouds average to the product law, siblings to the conditional output given the cloud, and the transmitted term stays fixed. Both exponents are negative by order $s$ except with exponentially small probability, where the log is at most $O(n)$. Hence expected divergence against silence is $o(1)+nD(P_Z\|Q_0)=\delta G(b)/2+o(1)$. Markov leaves a positive fraction of covert books, and expected joint error vanishes. This selects deterministic codes.

To reach any listed pair, replace a common fraction of the profile by its $t=0$ copies so that $B=L_2$ (leave $B=0$ alone). This preserves $b$, scales $C$ proportionally and gives corner $(A-cL_2,L_2)$. Mix in a vanishing fraction of the strict witness and shrink weights slightly to ensure strict budget. The coding argument and downward closure under the problem's liminf convention finish the proof.

**3. Ordered case.** The $j=1$ profile gives $L_2\le B$, $L_1+L_2\le A-B_1+B$. Scaling the cloud contribution down to $B=L_2$ as above loses at most the removed $B_1$ in weak rate since $B_1\ge B$, proving the rectangular outer bound.

For coding $B\ge C$ automatically. If $A-B_1+B<E$, put $H=d_2\cdot b$, so $B\le H$ by convexity and $A\ge H\ge E>0$. Use weights $b_x$ on pure active letters, with fraction $q=B/H$ at $t=1$ and the rest at $t=0$. This preserves $b,B$ and raises the strong corner to $(1-q)A\ge H-B>A-B_1$. The new total is at least $E$. A strict witness exists by adding a little of a mixture with $D_2>D_Z$ to a $t=0$ entry with $d_1(x)>d_Z(x)$ and scaling to budget. Perturb toward it as in Claim 2.

**4. Examples.** Let $X$ be binary, $Y_1$ Bernoulli with parameters $1/8,1$ at $0,1$, and $Y_2$ independently retain $Y_1$ with probability $1/4$, otherwise reporting an erasure. Thus $c=4$.

- First let $Z$ be Bernoulli with parameters $1/2,1$. This is a degradation of $Y_1$ by flipping zeros to ones with probability $3/7$. For $p=\mathrm{Bern}(t)$, $D_2(p)-D_Z(p)=(7/4-1)t^2/2+O(t^3)$ by the chi-square expansion, whereas $d_2(1)=\tfrac34\log 2<d_Z(1)=\log 2$. Hence Claim 2 applies. Here $b\le\sqrt2$. Let $h$ maximize $B$ subject to $B\ge C$ at $b=\sqrt2$. Homogeneity and scaling to zero cloud contribution give exactly $L_2\le h$, $L_1+4L_2\le\sqrt2\log 8$. We have $0<h<\sqrt2 d_2(1)$ since strict convexity forces every positive weight to have $t=1$ for equality, violating $B\ge C$, and the maximum exists. The upper endpoint $\sqrt2 d_2(1)$ is the unrestricted-key intercept by Steinberg–Wigger (17) or Tan–Lee Theorem 2. With only a deterministic weak message ($m_1=0$), $sE\le m_2+\delta$ and $m_2\le s d_2(1)b_n+o(s)$, where $E$ here uses $b_n$. Thus even $m_1=o(s)$ forces $m_2=o(s)$.
- Instead let $Z$ retain $Y_1$ with probability $1/2$ and otherwise report an erasure. Now $C=2B$, so Claim 1 gives $k\ge L_2$. Tan–Lee Condition 1 holds since the mutual information ratio is four for every nondegenerate input. Their binary constants satisfy $(L_1^*,L_2^*,L_Z^*)=(1,1/4,1/2)T_0$, with $T_0=\sqrt{2/\chi^2(Q_1\|Q_0)}\log 8$. At $(L_1,L_2)=(T_0/2,T_0/8)$, (29) is tight and (30) has right side $-T_0/8$. Thus even a sub-square-root key, allowed at zero key rate, cannot achieve this predicted point. Section VI's time-division argument counts a negative key cost for user 1. This example leaves their unrestricted-key triangle intact.

## Verification

First attempt. The directory was absent and the problem was open with `lean_status: pending`. No frozen Lean statement exists. I checked the written KL, joint average error and liminf requirements only. I rechecked the sign of the hybrid identity, zero cloud and satellite rates, and why requesting $L_1=0$ still permits a large strong message. The examples use exact algebra. No independent verification or priority claim.

## Dead ends

A total entropy lower bound alone misses the weak-message constraint, as the second example shows. In general the $Z$ comparison conditions on future warden outputs while the user comparison conditions on future strong outputs. Substituting one posterior for the other is unjustified. I have no matching general region, including for arbitrary degraded users, equality without a strict witness, redundant silence or singular user rows.

## References

No earlier filenames for this problem. Related repository checks included `lean/InfoTheory/Bridge/BroadcastCoding.lean` (ordinary degraded converse) and `attempts/covert-communication-second-order/2026-12-03-codex-scheduled.md` and `2026-12-03-codex-attack-covert.md` (single-user strict advantage and critical key size).

I searched for “covert broadcast channel keyless capacity region 2026”, “covert capacity-key tradeoff”, “keyless covert prefixing stochastic encoder” and Tan–Lee key-length corrections. I checked these primary texts.

- [Tan and Lee, arXiv:1710.09754v3](https://arxiv.org/pdf/1710.09754v3), Condition 1, Theorems 2–3, (28)–(31), Section VI and Appendix A. The [IEEE page](https://ieeexplore.ieee.org/document/8513890) did not expose the journal text. The counterexample concerns only the checked version.
- [Steinberg and Wigger, Covert Capacity of Degraded Broadcast Channels](https://arxiv.org/pdf/2605.09353), Definition 1, Conditions 1 and Theorems 1–2, and [Marton's Inner Bound for Covert Communications](https://arxiv.org/pdf/2612.09981), system model and Definition 1. Both allow ample shared randomness.
- [Bounhar, Sarkiss and Wigger, Covert Capacity-Key Tradeoff over Discrete Memoryless Networks](https://michelewigger.github.io/CovertTradeoff.pdf), author copy, DMC encoder (1), Definition 1 and Theorem 1. Its deterministic point-to-point encoder lacks a second independent message.
