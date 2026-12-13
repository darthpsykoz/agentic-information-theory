---
problem: dp-adaptive-composition-odometer
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Under the stated simultaneous privacy-loss guarantee there is no pointwise smallest odometer, even up to *any* finite factor. Every valid rule must report infinity on some schedules with both per-round parameters tending to zero and fixed-schedule OPT tending to one, where a single competing valid rule stays finite at each schedule. I give a criterion for where finite reports are possible and sharp additive bounds under a fixed cap.

## Approach

Fix $0<g=\delta_g<1$ and an ordered neighboring pair with transcript laws $P,Q$. Use the problem's one-sided loss $L=\log(dP/dQ)$ under $P$, including $+\infty$ on singular outcomes. I also treat $|L|$ as in Rogers et al., Definition 3.2. Parameters are predictable from the transcript, with public analyst coins included if needed. A report $+\infty$ imposes no constraint. Write
$$
E(s)=\sum_{i\in s}\varepsilon_i,\qquad D(s)=1-\prod_{i\in s}(1-\delta_i)
$$
for a finite schedule, with $0\le\delta_i\le1$. A finite report can fail with probability strictly above $D$ because ordinary approximate DP allows large *finite* losses. An analyst can choose which schedule to finish after seeing such a loss.

## Claims

1. **[proved]** For $0<B<g$, report $E+A(B)$ whenever $D\le B$ and infinity otherwise. The smallest valid constant slack is $A(B)=\log(g/(g-B))$ one-sided, or $A(B)=\log((g+B)/(g-B))$ for absolute loss.
2. **[proved]** Let $r$ end at the first positive $\delta$, of size $d$. Across **all** extensions of $r$ (including itself) where a valid rule is finite, the supremum of $D$ must be strictly below $g$. This condition for every $r$ suffices for a prescribed set of finite reports when the suprema are measurable functions of $r$, in particular for countable sets. For a fixed finite-report extension the necessary growth as this supremum approaches $g$ matches Claim 1 to leading order.
3. **[proved]** For every valid $U$ there exist a valid $W$ and schedules $s_n$ with $\max_i\{\varepsilon_i,\delta_i\}\to0$, $1\le\mathrm{OPT}_g(s_n)\to1$, and $W(s_n)<\infty=U(s_n)$ for every $n$. This holds for either loss convention.
4. **[proved]** The ordinary-DP substitution conjectured to fail by Whitehouse et al. before Definition 6 already fails for their Theorem 3 mixture formula in one informative round.

## Details

**Claim 1.** Stop before exceeding the cap, at the first crossing of the proposed boundary, or at a deterministic horizon, whichever comes first. Pad with null releases. For an event $F$ on the stopped transcript, at a history $h$ write $P_h,Q_h$ for the laws of the remaining outputs and $E_{\rm rem}$ for the remaining cost. Backward induction gives
$$
P_h(F^c)+\int_F e^{E_{\rm rem}}dQ_h\ \ge\ \frac{1-B}{1-D(h)}.
$$
Here events are sectioned at $h$. At termination the left side is one. For the next pair of output laws $p,q$, lower bound both $p$ and $e^{\varepsilon}q$ by their common part (minimum of densities relative to $p+q$), of mass at least $1-\delta$ by DP. Integrating the child bound against this measure cancels the extra factor $1-\delta$ in the child denominator. This uses the common part only at a fixed history. At the root rearrange, take the supremum over $F$, and swap the laws to obtain
$$
\int(dP-e^E dQ)_+\le B,\qquad \int(dQ-e^E dP)_+\le B.
$$
At a positive crossing of $E+a$ the first integrand is at least $(1-e^{-a})dP$. At $L<-E-a$ the second is at least $(e^a-1)dP$ since $E\ge0$. Hence the crossing probability is at most $B/(1-e^{-a})$ one-sided, or $B(1+e^{-a})/(1-e^{-a})$ two-sided. Substitute $a=A(B)$ and increase the horizon to infinity.

For sharpness take one $(0,B)$ round. For $b$ just below $A(B)$ put $z=e^{-b}$ and $p=B/(1-z)$. One-sided, take
$$
P=(p,1-p,0),\qquad Q=(zp,1-p,B).
$$
For absolute loss take $P=(p,zp,1-p-zp)$ and swap the first two coordinates for $Q$. Total variation is $B$ in both cases. The mass at loss magnitude $b$ in the latter case is $p(1+z)$, and the positive atom in the former has mass $p$. The respective masses approach $g<1$ from above, so all entries are feasible and any smaller slack fails. At $B=0$ pure composition needs zero slack.

**Claim 2.** A schedule with $D>g$ cannot have a finite report. Independently reveal the dataset bit with probability $\delta_i$ each round, otherwise output a common symbol. A reveal gives infinite loss. Thus suppose $0<d\le g$ and fix any finite-report extension $t$ of $r$. Use null outputs before the last round of $r$, then the one-sided three-symbol experiment above with $B=d$ and any sufficiently large finite $b>U(t)$ so $d<p<1$. On the first symbol finish $t$ with null outputs. On the common symbol finish **any** finite-report extension $s$ (possibly $t$ itself) by independent reveals as above, with conditional reveal probability $(D(s)-d)/(1-d)$. The third symbol is $P$-null. All mechanisms meet their declared bounds, and the branch choice is public. Validity implies
$$
p+(1-p)\frac{D(s)-d}{1-d}\le g,
\qquad D(s)\le g-\frac{(1-g)(p-d)}{1-p}<g.
$$
The bound is uniform in $s$, even when $U(r)=\infty$. In particular $d=g$ is impossible. Writing $B_r$ for the supremum, substitution of $p$ gives
$$
U(t)\ge \log\frac{g-B_r+(1-g)d}{(g-B_r)(1-d)}.
$$
Indeed the same lower bound holds for every $b>\max\{U(t),-\log(1-d)\}$ and exceeds $-\log(1-d)$. For fixed $t$ and $d>0$, this and $E(t)+A(B_r)$ both equal $\log(1/(g-B_r))+O(1)$ as $B_r\uparrow g$.

Conversely use $E$ through the pure prefix. Just before the first positive-$\delta$ output, $r$ is known. Apply Claim 1 conditionally from this round onward with cap $B_r$, adding the pure prefix cost. For an empty set of requested extensions use infinity thereafter. The past loss is bounded absolutely by the pure cost, so conditioning and averaging gives overall failure at most $g$. Reports outside the requested set can be raised to infinity (for a measurable set). This also shows that an individual schedule admits a finite report exactly when $D<g$.

**Claim 3.** Take distinct $h_n\downarrow0$ below $\min(g,1)$, and start with $r_n=((h_n,h_n))$. Use Claim 2 for $U$, taking the empty supremum as zero. Choose $B_n$ strictly between $\max(h_n,B_{r_n},g-1/n)$ and $g$. Append $(0,\delta)$ rounds to reach $D=B_n$ exactly, for example $m$ identical rounds with
$\delta=1-((1-B_n)/(1-h_n))^{1/m}\le h_n$ for large enough $m$. Every further pure extension has infinite report under $U$.

At this stage $\mathrm{OPT}_g\le h_n$ by the stopped inequality in Claim 1 with deterministic $E,D$. Append $(h_n,0)$ rounds until OPT first reaches one. OPT is nondecreasing by projection and increases by at most $h_n$ per step because a submeasure of mass $1-g$ dominated by $P$ and $e^{\mathrm{OPT}_g}Q$ extends by the pure $P$ kernel with the extra factor $e^{h_n}$ (or pass to the infimum). The threshold is reached since repeated independent binary randomized responses with success probabilities $e^{h_n}/(1+e^{h_n})$ and $1/(1+e^{h_n})$ under the two laws separate by majority vote. The event probabilities tend to one and zero respectively, violating $(1,g)$-DP eventually. Thus $1\le\mathrm{OPT}_g(s_n)\le1+h_n$. Claim 2 supplies a single $W$ finite on this countable family because the first parameters distinguish the branches. This rules out even asymptotic pointwise comparison against every fixed competitor and any finite worst-case ratio to positive finite OPT.

**Claim 4.** Set $\delta'=\delta''=g/2$, take one $(0,g/2)$ round followed by null rounds, and use the one-sided experiment with $p=(1+g)/2$, $b=-\log(1-g/(2p))$. The cumulative $\delta$ never exceeds $\delta''$ and $V=0$. The mixture formula gives $\sqrt{2\gamma\log(2/g)}<b$ for sufficiently small positive $\gamma$, yet the positive atom has probability $p>g$. The published theorem assumes conditional probabilistic DP and is unaffected.

## Verification

First attempt. The problem was open and the attempt directory absent. The repository search for privacy odometers and fully adaptive privacy composition found no related mathematical attempt. The file has `lean_status: pending` and no paired frozen statement was found. I checked the written pairwise guarantee only, with no Lean verification or independent review. The lower bounds use a two-dataset domain, permit loose declared parameters, and include singular outcomes. The strict gap in Claim 2 excludes $D=g$ even though fixed-schedule DP can still have finite OPT there. For $g\ge1$ the probability requirement is vacuous.

## Dead ends

Taking the pointwise infimum of valid rules fails because different finite reports can require incompatible continuations. Even bounding the exact fixed-schedule hockey-stick divergence by $g$ does not bound the mass above its threshold by $g$. Claim 3 uses $D$ approaching $g$ and allows infinite reports, as in the cited odometers. It leaves open optimal finite tradeoffs on a common restricted domain with a specified objective, such as minimizing worst-case excess over OPT for $D\le B<g$. No general Pareto frontier or formal resolution is claimed.

## References

- No prior attempt filenames. Web searches included “privacy odometers optimal adaptive composition 2026 lower bounds”, “privacy odometers impossibility approximate DP”, and “probabilistic differential privacy odometer conjecture Whitehouse”. I did not find the branching criterion in the sources checked. No priority claim.
- Rogers, Roth, Ullman and Vadhan, [Privacy Odometers and Filters](https://arxiv.org/pdf/1605.08294), Definition 3.2, Lemma 3.3 and §6. I use the loss definition directly, without a simulation transfer of loss tails.
- Murtagh and Vadhan, [The Complexity of Computing the Optimal Composition of Differential Privacy](https://arxiv.org/pdf/1507.03113), Theorem 1.5, equation (1), for the fixed-schedule comparator and product of survival probabilities.
- Whitehouse, Ramdas, Rogers and Wu, [Fully-Adaptive Composition in Differential Privacy](https://proceedings.mlr.press/v202/whitehouse23a/whitehouse23a.pdf), ICML 2023, Definitions 5–6, Theorem 3 and discussion of Fig. 3. They already discuss the lack of a uniformly tight martingale boundary. Claim 2 forces a strict gap even for the domain of finite reports under ordinary approximate DP.
- Taylor, Vippathalla and Coon, [An Information Hierarchy of Privacy Filters and Odometers](https://arxiv.org/pdf/2611.03130), abstract and Definitions 2.5–2.8. Their information classes and expected excess criterion differ from pointwise comparison here.
