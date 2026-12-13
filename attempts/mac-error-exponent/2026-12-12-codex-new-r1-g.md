---
problem: mac-error-exponent
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain matching quadratic order for the binary adder average-error exponent near the sum-rate face, uniformly in the split. The converse also works for shrinking gaps $\delta$ with $n\delta^2\to\infty$. The constants differ, so the exact exponent remains open.

## Approach

Tilt the message law toward pairs with many disagreements, then mark a random subset of disagreements to recover the conditional independence in Zhang's and Yu's zero-error projections. To prevent rare decoding errors from dominating the tilt, I bound the distance shift under **any** change of law by sampling conditionally independent copies of one sender and using the entropy cost of biasing the other sender.

## Claims

Write $L=\ln 2$, $A=2/L-1$, $K_0=4/(2-L)$ and $k_0=4(A+1)/((A-1)L)$. Let $C_*$ be the unique positive root in $x$ of
$$
x=k_0\left(A^{-1}+K_0/2+\sqrt{K_0 x}/2\right).
$$
All information quantities and unmarked logs use bits.

1. **[proved]** For any sequence of interior rates with $\delta=3/2-R_1-R_2\to0$ and $n\delta^2\to\infty$, put $F_n=-\log P_{e,\min}/(n\delta^2)$ with $-\log 0=\infty$. Then
   $$
   2/L\le\liminf F_n\le\limsup F_n\le C_* .
   $$
2. **[proved]** Uniformly over interior splits as $\delta\downarrow0$, the fixed-rate lower and upper reliability functions satisfy
   $$
   (2/L-o(1))\delta^2\le E_{\rm inf}\le E_{\rm sup}\le(C_*+o(1))\delta^2 .
   $$

## Details

**Claim 1, achievability.** Sample each codebook independently without replacement from the cube. Only a competitor differing in both messages can collide. Given transmitted words at distance $W$, there are $2^W-1$ other decompositions, each included with probability $(M_1-1)(M_2-1)/(2^n-1)^2$. Here $W$ is binomial $(n,1/2)$. Split at $W/n=1/2+\delta-b\delta^2$ for fixed $b>2/L$. Below this threshold the union bound gives at most $4\cdot2^{-nb\delta^2}$, and at or above it the binomial Chernoff bound gives $2^{-n(1-h(1/2+\delta-b\delta^2))}$, with $h$ binary entropy. Taylor expansion proves the lower bound, even approaching a corner since $M_i\le2^n$.

**Converse setup.** Suppose along a subsequence error is at most $2^{-Cn\delta^2}$ for a fixed $C>C_*$. Delete rows and columns whose original conditional error exceeds $2^{-Cn\delta^2/2}$. Each deleted fraction is at most that threshold. Under the remaining uniform product $P=P_1P_2$ on messages $M=(M^{(1)},M^{(2)})$, every row and column has error at most $\eta=2\cdot2^{-Cn\delta^2/2}=o(1)$ eventually and $R=H_P(M)/n\ge3/2-\delta-O(1/n)$. Keep the original decoder. Denote success and failure by $G,B$, using these as subscripts for conditioning. The output $Z$ determines $M$ on $G$.

Use sign words $X,Y$ (bit $b$ becomes $2b-1$), $W=d_H(X,Y)$, and for any message law $Q$ write
$$
d_Q=D(Q\|P)/n,\quad u_Q=E_Q W/n-1/2,\quad
a_Q=E_Q X,\quad b_Q=E_Q Y.
$$
Use normalized squared norm $\|v\|^2=\sum_i v_i^2/n$ with corresponding inner product. Then
$$
H_Q(Z)/n\le 3/2-u_Q-\|a_Q+b_Q\|^2/(4L). \tag{1}
$$
Indeed the cross entropy against independent $(1/4,1/2,1/4)$ outputs is $n(3/2-u_Q)$. In one coordinate the reference moment generating function of $X_i+Y_i=2Z_i-2$ is $\cosh^2 t\le e^{t^2}$. Nonnegativity of divergence to the exponential tilt gives divergence at least $\sup_t(tm-t^2)/L=m^2/(4L)$ for mean $m$. Sum using subadditivity. For product $Q$, $u_Q=-\langle a_Q,b_Q\rangle/2$, so the deficit in (1) satisfies
$$
J_Q=u_Q+\|a_Q+b_Q\|^2/(4L)
\ge\max\{\|a_Q\|^2/K_0,\ \|b_Q\|^2/K_0,\ -A u_Q\}. \tag{2}
$$
Complete the square for the first two bounds and use $\|a+b\|^2\ge4\langle a,b\rangle$ for the last.

**Controlling changes of law.** Let $K\ge K_0$ be the least constant such that for every first-message law $S$,
$$
\|E_S X\|^2\le K(\delta+D(S\|P_1)/n),
$$
and likewise for the second sender. It is finite since $\delta>0$. For arbitrary joint $Q$, $d=d_Q$, I first show
$$
2|u_Q|\le K\delta+\sqrt{Kd}+Kd. \tag{3}
$$
Given the first message draw $m$ independent second messages from the conditional law under $Q$, collectively $T$, with mean sign word $\bar Y$. The expected normalized divergence of the first-message posterior given $T$ from $P_1$ is at most $md$, since $I(M^{(1)};T)\le m I_Q(M^{(1)};M^{(2)})$ by conditional independence and subadditivity. Hence $E\|E[X\mid T]\|^2\le K(\delta+md)$. Also $E\|\bar Y\|^2\le1/m+K(\delta+d)$ by conditioning on the first message and using the divergence chain rule. Apply Cauchy–Schwarz to $E\langle E[X\mid T],\bar Y\rangle=-2u_Q$ with $m=\lceil1/\sqrt{Kd}\rceil$ (take $m\to\infty$ for $d=0$). Both factors before taking square roots are bounded by the right side of (3).

In fact $K=K_0+o(1)$. Take $Q=S P_2$ or $P_1 S$, $e=Q(B)\le\eta$. Splitting entropy according to success gives
$$
(1-e)H_{Q_G}(Z)/n\ge(1-e)R-d-1/n
$$
since $H_{Q_B}(M)\le nR$. Apply (1) to $Q_G$. By convexity of squared norm, replacing the weighted good squared mean by the full squared mean loses at most $e\|a_{Q_B}+b_{Q_B}\|^2$. Thus
$$
J_Q\le\delta+d+O(1/n)+e\left(|u_{Q_B}|+\|a_{Q_B}+b_{Q_B}\|^2/(4L)\right). \tag{4}
$$
Terms weighted by zero are omitted throughout. With $d_B=d_{Q_B}$,
$$
e d_B\le \eta(d+O(1/n))+e\log(1/e)/n .
$$
Indeed the log likelihood under $Q$ depends on the reweighted sender alone, so its positive part on errors integrates to at most $\eta$ times its full positive-part integral, at most $nd+O(1)$ before multiplication by $\eta$ since $x\log x$ is bounded below. Consequently $ed_B=o(\delta+d)$.

For the distance term one must keep the two divergence costs separate. Suppose the reweighted sender is first. Under $Q_B$ let $g$ be the mean normalized divergence of the second message given the first from $P_2$. Then $g\le D(Q_B\|Q)/n=\log(1/e)/n$. In the copies argument the first posterior costs at most $d_B+mg$ (the mutual information per copy divided by $n$ is at most $g$), and the second conditional law costs $g$. Hence with $m=\lceil1/\delta\rceil$,
$$
2|u_{Q_B}|\le\sqrt{K(\delta+d_B+mg)(1/m+K(\delta+g))}
=O(K)(\delta+d_B+mg).
$$
Now $emg=O(1/(n\delta))=o(\delta)$. The reversed order works for the other sender. The squared means in (4) are $O(K)(\delta+d_B)$ by marginalization. Thus the correction in (4) is $o(1)K(\delta+d)$ uniformly in $S$. Taking the supremum in (2),(4) gives $K\le K_0+o(1)K$ as asserted. For $Q=P$ this also gives $u_P\ge-\delta/A-o(\delta)$.

**Tilting without losing success.** Choose $k>k_0$ sufficiently close that the positive root defining $C_*$ with $k$ substituted for $k_0$ is still below $C$. Set $t=k\delta$ and $Q(M)\propto P(M)2^{tW}$. For $D$ equal to the whole space or either event $G,B$ of positive $Q$-mass, Jensen's inequality gives
$$
d_{Q_D}\le t(u_{Q_D}-u_P)+\log(1/Q(D))/n . \tag{5}
$$
Whenever $Q(D)$ stays bounded below, (3),(5) give $d_{Q_D}=O(\delta^2)$ by absorbing $O(\delta)d_{Q_D}$ and solving the quadratic in $\sqrt{d_{Q_D}}$. Every limit point $x$ of $d_{Q_D}/\delta^2$ satisfies
$$
x\le k(A^{-1}+K_0/2+\sqrt{K_0x}/2).
$$
But $d_{Q_B}\ge-\log P(B)/n\ge C\delta^2-O(1/n)$ by the retained fractions. Thus $e=Q(B)=o(1)$. We have $d_Q,d_{Q_G}=O(\delta^2)$ and $u_Q,u_{Q_G}=O(\delta)$. Also $ed_{Q_B}\le d_Q+h(e)/n=O(\delta^2)$ by the chain rule, so $e|u_{Q_B}|=o(\delta)$ by (3) since $e\sqrt{d_{Q_B}}=O(\sqrt e\,\delta)$. Applying (1) on success gives
$$
R-d_{Q_G}=H_{Q_G}(Z)/n\le3/2-u_{Q_G},\qquad u_{Q_G}\le\delta+o(\delta). \tag{6}
$$

**Random projection.** Under $Q$, mark each disagreement independently with probability $r=1-2^{-t}$, recording the marked set $I$ and first signs there as $V=(I,X_I)$. Conditional on $V$ the messages are independent, since $2^{tW}r^{|I|}(1-r)^{W-|I|}$ is constant on the rectangle fixing both sign patterns there. For a law $S$ using this marking rule let $q_S=1/2+u_S$, $s_S=rq_S$. Then
$$
I_S(M;V)/n\le h(s_S)-q_S h(r)+s_S
$$
by subadditivity and the conditional entropy of the marks. This upper bound is $O(\delta)$ uniformly for $0\le q_S\le1$ by expansion as $s_S\log(1/q_S)+s_S+O(r^2)$, with the continuous endpoint convention. For $S=Q_G$ the bound is $2s_S+O(\delta^2)$, with $s_S=kL\delta/2+O(\delta^2)$.

Write $s=s_{Q_G}$ and $u=u_{Q_G}$. I claim
$$
H_{Q_G}(Z\mid V)/n\le 3(1-s)/2 + A(u-s/2)+o(\delta). \tag{7}
$$
To check the effect of conditioning on success, put $J'_S=E_S\|E_S[X+Y\mid V]\|^2/(4L)$. Marked entries of the sum of signs vanish. Applying (1) on the remaining coordinates conditionally gives the upper bound $3(1-s)/2-(u-s/2)-J'_{Q_G}$, since each mark removes $1/2$ from the centered disagreement count. Under $Q$, conditional independence and (2) on the remaining coordinates give $J'_Q\ge-(A+1)(u_Q-s_Q/2)$. Convexity gives
$$
(1-e)J'_{Q_G}\ge J'_Q-eJ'_{Q_B}.
$$
The definition of $K$ applied to both posteriors bounds $J'_{Q_B}$ by $O(\delta+d_{Q_B}+I_{Q_B}(M;V)/n)$ via the chain rule. Thus $eJ'_{Q_B}=o(\delta)$, and $e|u_{Q_B}-s_{Q_B}/2|=o(\delta)$. Substitution proves (7) without assuming independence after conditioning on success.

Finally $H_{Q_G}(Z\mid V)/n=R-d_{Q_G}-I_{Q_G}(M;V)/n\ge3/2-\delta-2s-o(\delta)$. Combining with (6),(7) gives $(A-1)s/2\le(A+1)\delta+o(\delta)$, contradicting $k>k_0$.

**Claim 2.** A violation along rates with $\delta_j\to0$ would permit choosing arbitrarily large blocklengths at each such rate with $n_j\delta_j^2\ge j$ retaining a fixed strict violation in the normalized exponent, contradicting Claim 1.

## Verification

Self-check only. I checked the two uses of conditional independence, the $1/2$ per marked coordinate in (7), and zero errors. The proof works on messages even with repeated codewords. The problem has `lean_status: pending` and no frozen Lean statement. I used the written average-error question with its ceilings and made no formal verification.

## Dead ends

Counting high-distance outputs gives a distance constraint but does not force enough mass there. Comparing tilted and original errors via the maximum likelihood ratio costs order $\delta$ in the exponent. A Fano loss of $O(e)$ need not be $o(\delta)$ when $n\delta^2$ grows slowly. Even (3) alone in (4) can leave a term of order $\eta\sqrt d$, too large at $d=\delta$. Separating the two costs fixes this. Neither (3) nor the projection estimate gives a sharp distance law. I cannot match constants, identify an exact open set at the face, or prove fixed-rate limit existence.

## References

- No earlier `attempts/mac-error-exponent/` files existed. Related local work checked includes `problems/zero-error-mac-adder.md` and Claim 7 of `attempts/network-coding-zero-error-vs-vanishing-error/2026-12-12-claude-opus-5-5-adder-relativization-barrier.md`, which uses random restriction for a corner exponent ceiling that stays positive at the corner.
- R. Zhang, [Improved Upper Bound for Lindström's Unique-Sum Problem](https://arxiv.org/pdf/2608.05762), introduction and projection argument around Lemma 3.3 and (61). L. Yu, [A Continuous Projection Converse and a Weighted Construction for Uniquely Decodable Code Pairs](https://arxiv.org/pdf/2609.33625), Lemmas 3.1–4.2 and Theorems 5.1–6.1. Both preprints address injectivity. Random marking and control of discarded errors above extend the section idea to average error.
- A. Nazari, S. S. Pradhan and A. Anastasopoulos, [A New Upper Bound on the Average Error Exponent for Multiple-Access Channels](https://arxiv.org/pdf/1010.1322), preprint Theorem 2, (20)–(24). Its expression is infinite here since fair independent inputs are admissible and finite divergence forces the unchanged deterministic channel, violating all three auxiliary rate tests. O. Kosut, [A Second-Order Converse Bound for the Multiple-Access Channel via Wringing Dependence](https://arxiv.org/pdf/2007.15664), abstract and introduction on fixed-error scaling.
- Web searches on 2026-12-12 included “binary adder error exponent 2026 reliability function MAC Yu Zhang”, “unique-sum binary adder channel upper bound Yu November reliability”, and “MAC moderate deviations converse multiple access channel wringing dependence Kosut”. I found no quadratic BAC converse in the sources checked. No priority claim.
