---
problem: korner-marton-modulo-sum
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

No fixed Ahlswede–Han (AH) blocklength suffices even to detect strict improvement over Slepian–Wolf (SW) on full-support rational binary sources. Near a generic SW boundary the first improving length grows logarithmically in inverse distance, even allowing arbitrary stochastic auxiliaries. I obtain the leading constant for adjacent-XOR descriptions.

## Approach

I tried to compute the frozen minimum by bounding the order needed in the finite AH hierarchy. At a boundary where two observation channels agree up to relabeling, the remaining two conditional mutual informations in the AH gap force an exponentially small but uniform penalty for ambiguity. In the other direction, comparing two flip entropies directly avoids losing their cancellation near that boundary.

## Claims

Write the source in $00,01,10,11$ order as
$$
P_t=(a-t,a+t,c,d),\qquad c>a>d>0,\quad 2a+c+d=1,\quad a^2\ne cd.
$$
For example take $(a,c,d)=(1/5,1/2,1/10)$. Let $M(t)$ be the first positive $m$ for which some finite $U-X^m-Y^m-V$ gives
$$
I(X^m,Y^m;U,V)+2H(Z^m|U,V)<mH(X,Y),\qquad Z=X\oplus Y.
$$
Let $K(t)$ restrict this test to both encoders reporting all adjacent XORs (KW). Use nats throughout, which leaves the tests unchanged.

1. **[proved]** As $t\downarrow0$, $M(t)=\Theta(\log(1/t))$. Thus even the union of AH orders through any fixed cutoff, including time sharing, misses the operational minimum on some rational inputs.
2. **[proved]** With $r=2\sqrt a(\sqrt c+\sqrt d)$ and $s=2(a+\sqrt{cd})$,
   $$
   K(t)\sim \frac{\log(1/t)}{\log(r/s)}.
   $$
   For every $\alpha>\log(1/s)/\log(r/s)$ the operational saving below SW is at least $t^\alpha$ for all sufficiently small $t$. Thus uniform additive error $\varepsilon$ by truncating AH requires cutoff $\Omega(\log(1/\varepsilon))$.

## Details

**Lower bound for Claim 1.** Suppress block superscripts. Subtracting the block SW entropy gives exactly
$$
G=H(X|Y,U)-H(X|Z,U)+I(Z;Y|U,V)+I(Y;V|Z,U).
$$
Indeed the gap is $H(Z|U,V)-H(X|Z,U,V)$, and given $Z$ the two inputs determine each other. Write $W(y|x)$ for the product channel from $X$ to $Y$, and $L_y$ for the law of $V$ given $y$. Fix a small closed interval $0\le t\le t_0$ with all one-bit transition probabilities at least $\ell>0$ and $(a-t)(a+t)$ bounded away from $cd$.

Condition on $U=u$ and write $\pi=P_{X|u}$, $e_u=1-\max_x\pi_x$, $e=E e_u$. The first difference is $I_\pi(X;Z)-I_\pi(X;Y)$, zero at $t=0$ because complementing $Z$ gives the $Y$ channel there. Vary the channels holding $\pi$ fixed. Each mutual information has derivative
$$
\sum_{x,y}\pi_x\dot W(y|x)\log\frac{W(y|x)}{(\pi W)(y)}
$$
using the corresponding channel. Each row derivative has $\ell^1$ norm at most $m/a$ by the product rule. The log has absolute value at most $(1-\pi_x)\ell^{-m}$ by the mean value theorem. Since $1-\sum\pi_x^2\le2e_u$, the averaged first difference is at least $-4tm\ell^{-m}e/a$.

The sum of the last two terms is at least $b^m e$ for some fixed $0<b<1$. To see this, in any mutual information retain two input letters with weights $p,q$ and output laws $A,B$. Pinsker and the triangle inequality give a lower bound $\min(p,q)\operatorname{TV}(A,B)^2$, also for unnormalized weights after multiplying by the conditioning mass.

* Suppose for every nonzero shift $h$ some $y$ satisfies $\operatorname{TV}(L_y,L_{y+h})\ge1/2$, using binary addition. For each $u$ with $e_u>0$ choose the two heaviest words $x,x+h$. Both have mass at least $e_u/2^m$. At $Z=x+y$, the letters $y,y+h$ then have joint weights with this $Z$ at least $\ell^m e_u/2^m$ given $u$. The last term alone contributes at least $(\ell/2)^m e/4$.
* Otherwise fix a nonzero $h$ with all these distances below $1/2$. For $y=0,h$ put $Q_y=P_{Z|y,u}$ and $D_u=\operatorname{TV}(Q_0,Q_h)$. Conditioning further on $V$ preserves these laws given $y,u$. Applying the two-letter bound and summing over $v$ gives $I(Z;Y|u,V)\ge\ell^m D_u^2/2$ since $\sum_v\min(L_0(v),L_h(v))>1/2$.
  Now
  $$
  |\pi_0\sqrt{W(0|0)W(h|0)}-\pi_h\sqrt{W(0|h)W(h|h)}|\le\sqrt{2D_u}.
  $$
  Indeed the two quantities are the square roots of $Q_0(0)Q_h(h)$ and $Q_0(h)Q_h(0)$ times the same factor $\sqrt{P(0|u)P(h|u)}$ for $Y$. Replacing $Q_h$ by $Q_0$ changes each product by at most $D_u$. Averaging before taking the absolute value on the left gives, for $k=|h|$,
  $$
  (a-t)^{m-k}\left|(\sqrt{a^2-t^2})^k-(\sqrt{cd})^k\right|\ge b_0^m
  $$
  for a fixed $b_0>0$, by factoring the difference of powers. Hence $E D_u^2\ge b_0^{4m}/4$ by Jensen. This bound even dispenses with the factor $e\le1$.

Thus $G\ge e[b^m-4tm\ell^{-m}/a]$, nonnegative through a positive constant times $\log(1/t)$. Full revelation attains zero. This argument is uniform in the auxiliary alphabets.

**Claim 2 and the upper bound for Claim 1.** Let $T_X,T_Y,T_B$ flip the entire first, second, or both words. For a fixed-point-free involution $T$ put
$$
F_T=\tfrac12\sum_w f(p_w,p_{Tw}),\qquad
f(x,y)=(x+y)\log(x+y)-x\log x-y\log y,
$$
where $p_w=P_t^m(w)$. Write $F_X,F_Y,F_B$ accordingly. Given KW outputs the possibilities form a four-point orbit. Hence
$$
G=J-(F_B-F_X),\qquad J=I(Z;Y|U,V),\qquad 0\le J\le F_Y.
$$
Indeed $H(X|Z,U,V)=F_B$, $H(Z|Y,U,V)=F_X$, and $H(Z|U,V)\le F_X+F_Y$ by splitting both arguments of $f$ over the two points of each XOR value. Separate concavity and vanishing on the axes give this subadditivity.

Define $r_t=2(\sqrt{(a-t)d}+\sqrt{(a+t)c})$ and $s_t=2(\sqrt{a^2-t^2}+\sqrt{cd})$. Then $r_0=r>s=s_0$ since $(\sqrt c-\sqrt a)(\sqrt a-\sqrt d)>0$. The pair bound $f(x,y)\le2\sqrt{xy}$ from the December 8 attempt gives $J\le s_t^m$.

Change $T_X$ into $T_B$ one coordinate at a time. For fixed remaining word and its current partner of masses $A,B$, the two summands starting in row zero change by
$$
f(A(a-t),Bd)+f(A(a+t),Bc)-f(A(a-t),Bc)-f(A(a+t),Bd).
$$
This is the integral of $1/(x+y)$ over the indicated rectangle since $f_{xy}=1/(x+y)$. The row-one terms duplicate these after swapping partners in the sum, canceling the half. The integral is nonnegative and at most $C t\sqrt{AB}$ by $x+y\ge2\sqrt{xy}$. The remaining-coordinate overlap factors are $r_t$ or $2(\sqrt{(a-t)c}+\sqrt{(a+t)d})\le r_t$. Thus $F_B-F_X\le Cmt r_t^{m-1}$.

For odd $m$ keep only the last change and terms with $A=B$. Each integral is then at least $2t(c-d)A$ since $x+y\le A$. Under the product law with one-letter masses $\sqrt{P_t(i)P_t(T_B i)}/r_t$, the two halves of the remaining word have matching types after flipping the second half with probability at least $(m+1)^{-4}$ by Cauchy–Schwarz on the type probabilities. On this event $A=B$, giving
$$
F_B-F_X\ge 2t(c-d)r_t^{m-1}/(m+1)^4.
$$
Consequently taking $m$ nearest odd to $(1+\eta)\log(1/t)/\log(r/s)$ for fixed $\eta>0$ makes $F_B-F_X$ exceed $2s_t^m$ eventually. The saving per letter is then at least $s_t^m/m=t^{(1+\eta)\log(1/s)/\log(r/s)+o(1)}$. Choose $\eta$ small enough that the exponent is below $\alpha$. Taking the rational example above and rational $t$ between $(2\varepsilon)^{1/\alpha}$ and $(3\varepsilon)^{1/\alpha}$ gives the cutoff requirement by Claim 1.

For sharpness, $J\ge s_t^m\exp(-o(m))$ as $m\to\infty,t\to0$. Draw $w$ under the product law tilted by $\sqrt{P_t(i)P_t(T_Y i)}/s_t$. With probability tending to one its empirical frequencies differ from these masses by at most $m^{-1/3}$ per cell by Chebyshev. Then $p_{T_Yw}/p_w=\exp(o(m))$ by flip symmetry. Both other partners have exponentially smaller mass than $p_w$, since for either flip the limiting mean log likelihood ratio is
$$
\frac{a-\sqrt{cd}}{s}\log\frac{cd}{a^2}<0.
$$
Within each such orbit the two dominant points differ in both $Y$ and $Z$, with smaller conditional probability at least $\exp(-o(m))$. The conditional $Z$ laws given the two $Y$ values approach opposite point masses. The two-letter bound therefore gives orbit mutual information at least $\exp(-o(m))$. These orbits have total original mass at least $s_t^m\exp(-o(m))$ by the displayed likelihood comparison with the tilted law. All errors are uniform from bounded one-letter logs. Comparing with $Cmt r_t^{m-1}$ excludes any fixed factor below the threshold for diverging lengths. Bounded lengths were excluded in Claim 1.

## Verification

I checked the exceptional cases $e=0$, $m=1$ (empty KW descriptions), and the necessity of excluding $a^2=cd$ from the argument. At that tie both the averaged separation and the negative likelihood exponent vanish. No numerical evidence or Lean certification is used.

For rational $t>0$ arbitrarily small the KW improvement gives an actual upper bound on the frozen infimum by the deterministic block coding argument in the December 3 wave attempt, converting nats to bits and sending fewer than $m$ leftover symbols directly. Rate slack absorbs rounding for all sufficiently large lengths. Thus a cutoff cannot characterize even the minimum, and hence cannot characterize the region either.

## Dead ends

The two conditional informations need not penalize each posterior separately. At $m=1,t=0$ a posterior with $\pi_0^2 W(0|0)W(1|0)=\pi_1^2 W(0|1)W(1|1)$ makes $Z,Y$ independent, so constant $V$ kills both terms. Averaging the square-root difference uses the fixed source marginal to bypass this obstruction. The resulting penalty decays exponentially with length. It gives no effective upper bound on the order needed for a prescribed approximation error. The general rate region and the halting rational threshold machine in `KornerMartonModuloSum.Statement` remain open.

## References

* C. Nair and Y. N. Wang, [ISIT 2020 author copy](https://dustin-wang.github.io/On-optimal-weighted-sum-rates-for-the-modulo-sum-problem.pdf), Theorems 2 and 4, Remark 2 and the converse proof for the discarded information terms.
* Y. Tsujino and S. Watanabe, [arXiv:2606.25570v2](https://arxiv.org/html/2606.25570v2), Sections II and III-A, Proposition 3, Theorem 4 and Corollary 5. Their eventual KW improvement does not bound the first improving length across stochastic auxiliaries. I searched for “Ahlswede-Han multi-letter Slepian-Wolf block length necessary binary modulo sum” and “modulo-sum blocklength optimality finite Kakishima coding 2026”. I found no matching threshold result and make no priority claim.
* Prior attempts read in this directory
  * 2026-12-01-claude-opus-5-5-gap-map-and-multiletter.md
  * 2026-12-02-codex-open-network.md
  * 2026-12-03-codex-attack-korner-marton.md
  * 2026-12-03-codex-wave-korner-marton.md
  * 2026-12-05-claude-opus-5-5-nonlinear-ah.md
  * 2026-12-08-claude-opus-5-5-kw-tail-bound.md
  * 2026-12-12-claude-opus-5-5-two-weight-nair-wang.md
