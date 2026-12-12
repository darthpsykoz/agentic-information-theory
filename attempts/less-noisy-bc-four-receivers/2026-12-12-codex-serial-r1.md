---
problem: less-noisy-bc-four-receivers
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain the full superposition converse for chain E and a family containing it, with **any** less-noisy-ordered fourth receiver. A second argument narrows the unresolved directions for E′. The general four-receiver statement remains open.

## Approach

Optimize the top two layers **before** changing the history of receiver 2 to that of receiver 3. This gives a concave function $F$ of the current input law. Its Shannon entropy component can pay for a worse contraction coefficient of its remaining component. At equality of the middle contraction parameters this can fail, so I also compare the two histories through the average entropy of the third output.

## Claims

Write $J_j(p)=I_p(X;Y_j)$, $h$ for binary entropy in bits, and $\operatorname{cav}$ for the upper concave envelope. For nonnegative weights put
$$g=\operatorname{cav}(\lambda_1J_1-\lambda_2J_2),\qquad F=\lambda_2J_2+g.$$
For $V-D-Z$ with $V,D$ on the input alphabet and $Z$ a channel output from $D$, put $K_f(Z)=f(P_V)-\mathbb E f(P_{V|Z})$. Throughout assume the four-receiver less-noisy order.

1. **[proved]** Equality of capacity and superposition supports holds if $K_F(Y_2)\ge K_F(Y_3)$ for every joint law of $(V,D)$. In particular $\lambda_1J_1\le\lambda_2J_2$ pointwise suffices, weakening the earlier scaled concavity condition.
2. **[proved]** Suppose $Y_1=\mathrm{EBSC}(e,r)$ (flagged perfect with probability $m=1-e$, otherwise $\mathrm{BSC}(r)$), $Y_2=\mathrm{BEC}(e)$, $Y_3=\mathrm{BSC}(p)$ and $Y_3\succeq Y_4$. Let $b=1-2r$, $d=1-2p$, with $0<e,b,d<1$ and $d^2\le m$. Then $\mathcal C=\mathcal R_{\rm sup}$ if
   $$m(m-d^2)\ \ge\ (d-m)_+\,e b^2.$$
   This includes E, where $m=13/20,b=1/3,d=4/5$ and $Y_4=\mathrm{BSC}(21/200)$.
3. **[proved]** For E′, $m=9/25,b=1/25,d=3/5$, $Y_4=\mathrm{BSC}(119/500)$. Among strictly increasing positive weights only the following interval is left by the arguments below. Write $\lambda_1=1$ by scaling, $t=\lambda_2-1$, $H(s)=h((1-s)/2)$, $J_b^*(s)=H(bs)-H(b)$ and $N_u(s)=u(s)+(1-s)u'(s)$. The interval is
   $$\frac{e N_{J_b^*}(1/10)}{m N_H(1/10)}<t< t_c:=\frac{e(1-H(b))}{m}.$$
4. **[proved]** For E′ the sufficient comparison in Claim 1 actually fails for every $0<t<t_c$.

## Details

**1.** For the frozen no-feedback code let $B_j=(M_j,\ldots,M_4)$, $A=Y_2^{<i}$, $T=Y_3^{<i}$ and $p_L=P_{X_i|L}$. The standard history inequality is
$I(Y_a^{<i};L_i|B)\ge I(Y_b^{<i};L_i|B)$ for $Y_a\succeq Y_b$, message tuple $B$ and any current channel output $L_i$. Indeed, condition on $B$ and all other selected past coordinates and swap one coordinate $r$ at a time. The remaining current observation is an auxiliary for input $X_r$ by memorylessness.

Fano with weaker messages revealed bounds $nR_j$ above by $\sum_i I(M_j;Y_{j,i}|B_{j+1},Y_j^{<i})+o(n)$, taking $B_5$ constant. At receiver 1 use data processing and the history inequality to upper bound its term by $\mathbb E J_1(p_{B_2,A})$. Receiver 2 gives exactly $\mathbb E[J_2(p_{B_3,A})-J_2(p_{B_2,A})]$. Thus the weighted top sum is at most $\mathbb E F(p_{B_3,A})$ by conditional Jensen. Receiver 3 gives the analogous difference with $T$. At receiver 4 drop the conditioning on its past in the positive entropy term and replace its past by $T$ in the subtracted entropy by the history inequality. Altogether the bound per time is
$$
\mathbb E F(p_{B_3,A})-\lambda_3\mathbb E J_3(p_{B_3,T})
+\mathbb E(\lambda_3J_3-\lambda_4J_4)(p_{B_4,T})+\lambda_4J_4(P_{X_i}).
\tag{*}
$$
Claim 1's hypothesis permits replacing $A$ by $T$ in the first term, increasing the bound. Use the same coordinate swaps, now taking $(V,D)=(X_i,X_r)$ conditionally on the other history coordinates and $B_3$. The resulting expression is achievable in the single-letter formula with $U_4=(B_4,T)$, $U_3=(B_3,T)$ and $U_2$ realizing the finite split defining $g$ separately at each $U_3$ (or approximating the supremum). These splits preserve the law of $(U_3,X_i)$. If the signed difference is nonpositive then $g=0$ by splitting into vertices, and the comparison follows from less noisiness with auxiliary $V$.

Time sharing uses $Q=i$. The frozen floors cost at most one bit per message and joint error bounds every marginal error. Conversely, ordinary successive superposition decoding works by conditional less noisiness at every stronger receiver, with a union bound for joint error. Finite time sharing, strict backoff on positive rates, singleton zero-rate messages and closure give the stated inner region. Both regions are convex and downward closed, so nonnegative supports suffice. By the December 1 reductions (Claim 3), it remains to treat $1=\lambda_1<\lambda_2<\lambda_3<\lambda_4$.

**2.** Use signed bias $s=1-2P(X=1)$, so $J_2=mH$ and $g=\operatorname{cav} f$ for $f=eJ_b^*-tmH$. We need
$$e b^2 H-g\quad\text{concave}.$$
Indeed $-\ln(2)f''=e b^2/(1-b^2s^2)-tm/(1-s^2)$. If $tm\ge e b^2$, $f$ is convex with zero endpoints. Otherwise $f$ is strictly concave centrally and strictly convex in the two tails. If $f(0)\le0$, this shape and the endpoints give $g=0$. If $f(0)>0$, $g=f$ on $[-a,a]$ and continues linearly to the endpoints, where $a\in(0,1)$ solves $N_f(a)=0$. Indeed $N_f'=(1-s)f''$ changes from negative to positive on $(0,1)$ and $N_f(1-)=0$. The tangent majorizes $f$ up to its inflection point and then by convexity up to 1. The chord is forced by concavity. Thus $g$ is continuously differentiable inside and $-g''\le e b^2/((1-s^2)\ln 2)$ on each piece, as required. Continuity covers the endpoints.

For arbitrary binary $(V,D)$, $K_H(Y_3)=I(V;Y_3)\le d^2 I(V;D)$ since $d^2H-J_d^*$ is concave by the same derivative formula. Also $K_g(Y_3)\le d K_g(D)$ because a BSC of reliability $d$ is a postprocessing of an erasure channel of survival $d$ (fill erasures with fair coins), and concavity gives data processing. Now $0\le K_g(D)\le e b^2 K_H(D)$ by the curvature bound. Since erasure scales both gaps exactly,
$$K_F(Y_2)-K_F(Y_3)\ge
\lambda_2 m(m-d^2)K_H(D)+(m-d)K_g(D)\ge0.$$
For E the two sides of Claim 2's condition are $13/2000$ and $7/1200$, respectively. This closes the entire wedge left by the scaled top merge.

**3.** For E′ let $z(s)=1-H(ds)$ and $w(s)=1-H(ls)$ with $l=1-2(119/500)<d$. Work on $0\le s\le1$ by symmetry. Suppose $F$ is decreasing and concave as a function of $z$. Also $w$ is concave in $z$ since $w'/z'=l\operatorname{atanh}(ls)/(d\operatorname{atanh}(ds))$ decreases. Here and below a ratio of positive power series with decreasing coefficient ratios decreases, by pairing terms of the differentiated quotient.

Let $x,y$ be the expectations of $z$ at the absolute biases of $p_{B_3,A},p_{B_4,T}$ respectively. The corresponding expectation at $p_{B_3,T}$ lies between $y$ and $x$ by Jensen and the history inequality applied to $Y_{3,i}$. Thus (*) is at most
$$F(z^{-1}(x))+\lambda_3(x-y)+\lambda_4 w(z^{-1}(y))$$
by Jensen and $J_4(P_{X_i})\le 1-H(l)$. This is attained in the inner formula. Choose fair signs at magnitude $z^{-1}(y)$ for $U_4$, refine to signs at magnitude $z^{-1}(x)$ for $U_3$ preserving conditional mean (possible since $x\ge y$), then split for $g$. Zero magnitude needs no sign.

For $t\ge t_c$ Claim 1 applies by the shape analysis above. For $0<t<t_c$, on $[0,a]$ we have $F=J_1$, and $-F'/z'$ increases by the series test with coefficient ratios $(m+e b^{2k})/d^{2k}$ for $k\ge1$, increasing since $m=d^2$ and $m+e b^{2k}\le1$. On $[a,1)$ write $g=L(1-s)$, where $0<L\ln2\le e b\operatorname{atanh}(ba)\le e b^2 a/(1-b^2)$. Differentiating $-F'/z'$ shows it is nondecreasing if
$$
\frac{1-d^2s^2}{1-s^2}\frac{\operatorname{atanh}(ds)}d-\operatorname{atanh}(s)
\ge \frac{L\ln2}{\lambda_2 m}.
$$
The left side vanishes at zero and has derivative $2s(1-d^2)\operatorname{atanh}(ds)/(d(1-s^2)^2)\ge2(1-d^2)s^2$. Hence $a\ge1/10$ suffices since $2(1-d^2)/300>e b^2/[m(1-b^2)]$. The derivatives match at $a$, and $F$ decreases throughout. Finally $a\ge1/10$ iff $N_f(1/10)\ge0$, giving the lower threshold since $N_H>0$ by strict concavity. At $t=t_c$ the central curvature is strictly negative ($1-H(b)<b^2$ by the entropy series), so $N_f(s)<0$ throughout $(0,1)$ and the thresholds are distinct.

**4.** For E′ take fair $D$ and conditional biases of $V$ equal to $a-\alpha u\pm u$ with $\alpha=d/2$ and $u>0$ small. After the BSC the biases are $a-\alpha u\pm du$. Smooth $H$ contributes $o(u^2)$ to the difference $K_F(Y_3)-K_F(Y_2)$ since $m=d^2$. Locally $g(a+v)$ equals its tangent minus $k(-v)_+^2/2+o(v^2)$ with $k=-f''(a)>0$. Substitution gives the difference
$$\frac{k u^2}{4}\big[2\alpha d(1-d)-\alpha^2(1-d^2)\big]+o(u^2)>0.$$
The biases stay interior for sufficiently small $u$. This refutes the local comparison only.

## Verification

The original analytic check covered the signs in (*), the tangent joins, the zero-gap cases and the two rational inequalities by hand.

**Lean support by Sol High (gpt-6.2-sol), 2026-12-12.** The support module treats one history coordinate in Claim 2. It takes a binary history-input prior and two conditional probabilities of the current symbol. The BSC gap uses the two explicit posterior probabilities and their output masses. The BEC gap uses the revealed-input gap multiplied by its survival probability. [HistoryComparison.lean](../../lean/InfoTheory/Solutions/LessNoisyBcFourReceiversSupport/HistoryComparison.lean)

- `symmetricGap_le_revealGap` proves $K_g(\mathrm{BSC})\le d K_g(D)$ for every concave $g$ by applying Jensen to each BSC posterior, including deterministic history priors.
- `erasureGap_sub_symmetricGap_ge` proves the general lower bound $[m(m-d^2)-(d-m)_+c]K_H(D)$ given concavity of $H$, $g$ and $cH-g$, the sharp Shannon contraction $K_H(\mathrm{BSC})\le d^2 K_H(D)$, $m\ge d^2$ and $\lambda_2\ge1$.
- `chainE_gap_margin` specializes this bound to $(m,d,c)=(13/20,4/5,7/180)$ and gives the exact margin $K_H(D)/1500$ under those hypotheses.

`lake build InfoTheory.Solutions.LessNoisyBcFourReceiversSupport.HistoryComparison` and `lake env leanchecker InfoTheory.Solutions.LessNoisyBcFourReceiversSupport.HistoryComparison` both exited successfully. The module's axiom audit passed for all three theorems, allowing only `propext`, `Classical.choice` and `Quot.sound`.

The complete analytic capacity claim for chain E and its family remains unverified in Lean. The concrete concave-envelope curvature bound and the sharp Shannon contraction in this posterior representation are hypotheses of the checked margin. Connecting the local comparison to the frozen statement would require the conditional posterior laws for the frozen block code, the full history replacement, and the two operational region inclusions. Claims 1, 3 and 4 remain analytic, and the general frozen statement remains open.

## Dead ends

Less noisiness orders Shannon gaps for every auxiliary, but the optimized $F$ has a curvature jump. Claim 4 rules out using that order directly even for a single history coordinate. The scalar Jensen argument also loses its sufficient derivative bound as $a\downarrow0$. Neither failure yields an operational counterexample. E′ in the displayed interval and general finite chains remain unresolved here.

## References

- Read all earlier attempts, including the reductions and interleaving tests in `2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md` and `2026-12-01-claude-opus-5-5-bec-bsc-interleavability.md`, `2026-12-02-codex-open-network.md`, the history argument in `2026-12-03-codex-attack-less-noisy-four.md`, `2026-12-06-claude-opus-5-5-bms-certificate-limits.md`, the instances in `2026-12-08-claude-opus-5-5-open-bms-instance.md` and the directional converse in `2026-12-12-claude-opus-5-5-scaled-top-merge.md`.
- [Nair and Wang, author copy](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/IT-lessnoisy.pdf), Lemma 1, three-receiver converse and Definition 3. E escapes interleaving by the December 8 certificate. [Hirche and Shaya, v2](https://arxiv.org/pdf/2504.16726), Observation II.1, Lemma II.2 and Theorem III.1 on binary channel contraction and order.
- I searched for “less noisy” “four receivers” interleavable, K-receiver superposition capacity 2025–2026, tensorization and concave envelopes, and binary symmetric broadcast convexity. I checked the abstract and introduction of [Gohari, Liu and Nair](https://arxiv.org/pdf/2606.12839) on two-receiver sums and the [Yao and Jafar abstract](https://arxiv.org/abs/2607.27434) on non-signaling assistance. I found no treatment of this optimized two-layer comparison in those sources. No priority claim.
