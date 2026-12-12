---
problem: locally-correctable-codes-constant-rate
date: 2026-12-12
attempter: codex-parallel-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

A biased random sum of generator columns improves the unconditional logarithmic query lower bound. Separately, a trellis flow proves the bounded-pathwidth packing conjecture from the December 6 attempt, giving an $\Omega(\log n\log\log n)$ bound for those views. Neither excludes arbitrary polylogarithmic queries.

## Approach

I tried to force full message entropy by making a single random sum nearly invariant under translation by each information column. Disjoint noisy views give independent chances to hide such a translation. Unlike sampling an entire recovery, a biased sum only needs roughly half the recovery selected to allow a flip at comparable probability.

Use natural logs, binary entropy $h$ in bits, Bernoulli divergence $D$ in nats, and
$\Gamma(p)=-\ln(2\sqrt{p(1-p)})$. Write $g_j$ for the binary generator columns. A recovery of $e$ is a subset summing to $e$. The frozen predicate uses a uniform finite seed and nonadaptive queries. We identify repeated positions and allow arbitrary evaluation functions.

## Claims

1. **[proved]** For fixed $k/n\ge R>0$, $\varepsilon>0$, $0<\delta<1/2$, set $\theta=(1-2\delta)^2$. Along any unbounded family as in the frozen predicate,
   $$
   \liminf\frac q{\ln n}\ \ge\
   \sup_{\substack{0<t<1,\ 0<p\le1/2\\t h(p)<R}}
   \frac1{D(\theta\Vert t)+(\theta/2)\Gamma(p)}.
   $$
   A zero denominator means infinity. In particular, for $R<\theta$, taking $t=\theta$ and $p\uparrow h^{-1}(R/\theta)$ on the lower branch gives
   $$
   \frac{2}{\theta\Gamma(h^{-1}(R/\theta))}
   >\frac{2}{\theta\ln(\theta/R)}
   >\frac{2}{(1-\delta)\ln(1/R)}.
   $$
   This improves Claim 5 of the December 8 attempt. For adaptive correction the supremum bound holds with $\theta=(1-2\delta)/(1-\delta)$.

2. **[proved]** In a binary view spanning $e\ne0$, order the columns including a separate mark $e$ so every prefix and complementary suffix have spans intersecting in dimension at most $w$. With arbitrary nonnegative coordinate capacities, fractional blocker packing has value at least $2^{-w}$ times the minimum recovery cost. Consequently even adaptive binary linear LCCs at fixed positive rate, radius and advantage whose marked views all have fixed bounded pathwidth require $q=\Omega(\ln n\ln\ln n)$.

## Details

**1. Extracting disjoint views.** Fix $0<\alpha<\delta$, let $s$ be the value of $\theta$ with $\alpha$ replacing $\delta$, and fix a target $e$ from an information basis. For any forbidden set $H$ of size at most $(\delta-\alpha)n/2$, replace its bits by independent fair coins and flip all other bits independently with probability $\alpha$. Under a uniform message the invalid-input probability is exponentially small by Hoeffding, so some seed has success at least $1/2+\varepsilon/2$. Its distinct queries outside $H$ form a view with spanning probability at least $c=1-h(1/2+\varepsilon/2)>0$ under independent retention $s$. Indeed the target is fair, hence the observations contain at least $c$ bits by binary Fano. Polyanskiy–Wu (16), Propositions 15–16 bound this information above by that of the product erasure channel with retention $(1-2\alpha)^2$. Given the retained positions the target is either determined or independent by linearity.

Adaptively, take a seed and feasible transcript of absolute posterior bias at least $\varepsilon$. Its event fixes exactly the bits read, and the fair positions give no information. Claim 1 of the December 6 FK attempt bounds this bias by the same spanning probability with retention $1-\alpha/(1-\alpha)$, so use $c=\varepsilon$ here. Iterating with $H$ the union already chosen yields at least $\lfloor(\delta-\alpha)n/(2q)\rfloor+1$ disjoint nonempty views per target. Zero queries cannot predict a fair target.

**A finite replacement for the pivotal differential inequality.** In a view of size $m\le q$, let $S$ retain at rate $s$, $A$ denote spanning, $P=\Pr(A)$, and $F$ count retained positions whose removal destroys success, set to zero on failure. Then
$$
(1-s)\mathbb E F=\mathbb E[(|S|-sm)1_A].
$$
Conditioning on all positions except $j$, the contribution on each side is $s(1-s)$ if toggling $j$ changes success and zero otherwise. On success the shortest recovery length $d(S)$ satisfies $2d(S)\le |S|+F$ by averaging the affine recovery coset as in December 8. Thus
$$
2\mathbb E[d(S)1_A]\le smP+
\frac{2-s}{1-s}\sqrt{ms(1-s)P(1-P)}
$$
by Cauchy–Schwarz, defining $d=0$ on failure. This also gives the previous asymptotic survivor bound with finite sums alone.

More specifically, for $q\to\infty$, with probability at least $c/2$ we have success, $||S|-sm|\le q^{2/3}$ and $F\le q^{2/3}$, uniformly in the views by Chebyshev and Markov. Here $q\to\infty$ follows already by sampling each coordinate with probability $R/2$ (assuming $R\le1$). For bounded $q$ the sample contains a whole view for each basis target with probability tending to one by disjointness and a union bound, impossible since expected rank is at most $Rn/2$.

**Translating a low-entropy sum.** Draw one global mask $B$ retaining at rate $t$, and independent Bernoulli-$p$ bits $Z_j$. Let $Y=\sum_{j\in B}Z_jg_j$. In each view the preceding good event for $S=B\cap\text{view}$ has probability at least
$$
(c/2)\exp[-mD(s\Vert t)-O_{s,t}(q^{2/3})]
$$
by the product likelihood ratio on the indicated size window. On it choose a shortest recovery of length $\ell\le sm/2+q^{2/3}$. Conditional on the mask, the law of that view's sum and its translate by $e$ overlap in mass at least
$$
\binom{\ell}{\lfloor\ell/2\rfloor}
p^{\lceil\ell/2\rceil}(1-p)^{\lfloor\ell/2\rfloor}
\ \ge\ \frac{\sqrt{p/(1-p)}}{\ell+1}\exp[-\ell\Gamma(p)].
$$
Indeed complement the selected bits on the recovery and take the pointwise minimum of the original and transformed laws at the central layer. Mapping bits to the sum cannot decrease overlap.

For a law $\mu$ the common part $\min(\mu,\mu(\cdot+e))$ is invariant since $2e=0$. In a convolution of independent sums all mixture terms with even one such component are invariant. Thus conditional total variation from translation is at most the product of one minus each overlap, including any remaining independent coordinates as an unrestricted summand. Averaging over independent mask restrictions gives
$$
\mathbb E_B\,\mathrm{TV}(\mathcal L(Y\mid B),\mathcal L(Y+e\mid B))
\le \exp\left[-\frac{(\delta-\alpha)n}{2q}
  \exp\{-q[D(s\Vert t)+(s/2)\Gamma(p)]-o(q)\}\right].
$$
Different targets can use different view families for this same law.

In information-basis coordinates this expected variation is exactly the expected absolute bias of the corresponding bit given $B$ and the other bits (pair atoms differing in that bit). Its conditional entropy is at least one minus this variation by concavity. Summing these lower bounds gives a lower bound on $H(Y\mid B)$ by the chain rule. Yet $H(Y\mid B)\le nt h(p)<Rn$. Thus the variation bound cannot tend to zero, ruling out any subsequence bounded away below the claimed reciprocal at $s$. Let $\alpha\uparrow\delta$. For the strict comparison, $h(p)<2\sqrt{p(1-p)}$ inside $(0,1/2)$ since the difference $2\sqrt{p(1-p)}-h(p)$ vanishes at both ends, has derivative zero at $1/2$, and its second derivative changes sign once from negative to positive (at $\sqrt{p(1-p)}=\ln 2/2$).

**2. Trellis flow.** A blocker is a set whose deletion destroys spanning. A fractional packing assigns weights $x_J\ge0$ to blockers with $\sum_{J\ni j}x_J\le c_j$ at each unmarked position. Its value is $\sum_J x_J$. The supports on unmarked positions of linear functionals $f$ with $f(e)=1$ are blockers, and every blocker contains such a support by separation. A set hitting all these supports spans $e$, again by separation. Thus its minimum cost equals minimum recovery cost $d_c$.

At each cut use as states the functionals on the intersection of prefix and suffix spans. Across column $v$ with preceding span $U$ and following span $V$, use one arc for each functional on
$$
L=(U+\langle v\rangle)\cap(V+\langle v\rangle)
$$
from its restriction to $U\cap(V+\langle v\rangle)$ to its restriction to $(U+\langle v\rangle)\cap V$, labeled by its value on $v$. Keep only label one at the mark. Source and sink are unique. Paths give exactly the target-flipping evaluation strings. Indeed a functional already built on $U$ agrees with the arc on $U\cap L$ by the incoming state, so the two glue on $U+L=U+\langle v\rangle$. Conversely any global functional with the prescribed mark gives a path.

Since $\dim L\le w+1$ by adjoining one vector to $U$, at most $2^w$ arcs at an unmarked layer have label one (none for $v=0$). Give each such arc capacity $c_j$ and all other arcs capacity $1+2^w\sum_j c_j$. Cutting all unmarked one-arcs disconnects since $e$ is spanned, so a minimum cut uses only these arcs. Its layer indices hit all supports, hence its cost is at least $d_c$. Decompose a maximum flow into paths and divide weights by $2^w$. Each position then has load at most $c_j$, proving the packing assertion, including zero capacities.

For the LCC consequence fix $\alpha$ as above. Deleting forbidden positions preserves the width bound by restricting the order and shrinking both spans at each surviving cut. Fix $0<a<1/\ln(2/R)$. By the December 3 wave attempt, Claim 1, with sampling probability $R/2$, length $\lfloor a\ln n\rfloor$ and budget $\lfloor(\delta-\alpha)n/4\rfloor$, some basis target admits a forbidden set of that budget hitting all recoveries of at most that length. Indeed the lemma's success probability tends to one as $n(R/2)^{\lfloor a\ln n\rfloor}/\ln n\to\infty$. Extract a view with this set forbidden, so its minimum recovery size exceeds $a\ln n$.

Use unit capacities. For a fractional packing of weight $W\ge 2^{-w}a\ln n$, spanning requires retaining at least one position in each blocker. Applying Hölder one coordinate at a time to these event indicators raised to their packing weights, then Jensen using total weighted size at most $q$, gives
$$
c\le P\le\prod_J(1-(1-s)^{|J|})^{x_J}
\le \exp[-W(1-s)^{q/W}].
$$
Thus $q\ge W(\ln W-\ln\ln(1/c))/\ln(1/(1-s))$, as required.

## Verification

I checked the quantifiers against `LocallyCorrectableCodesConstantRate.lean` and `Core/Coding.lean`. Independence is needed within each target's disjoint family only. The mask is public in the entropy argument, and adaptive leaves are fixed before drawing it. The separation argument permits parallel columns, including a query at the target.

Sol High (`gpt-6.2-sol`, 2026-12-12) formalized the finite pivotal-survivor step of Claim 1 in [`PivotalSurvivors.lean`](../../lean/InfoTheory/Solutions/LocallyCorrectableCodesConstantRateSupport/PivotalSurvivors.lean). The theorem `retainExpectation_pivotal_survivors` proves the exact identity for any increasing event on the subsets of a finite view. The theorem `retainExpectation_recovery_length_le` proves the displayed Cauchy–Schwarz bound for $0\le s<1$, given the pointwise hypothesis $2d(S)\le |S|+F(S)$ on success. The module proves the survivor-count moments and the weighted Cauchy–Schwarz step. The binary application uses the coset-averaging argument in the December 8 attempt to supply the pointwise hypothesis, and that specialization is analytic here.

Both `lake build InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport.PivotalSurvivors` and `lake env leanchecker InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport.PivotalSurvivors` passed from `lean/`. The module's audit passed for every named definition and theorem with the standard axiom allowlist `propext`, `Classical.choice`, and `Quot.sound`. The noisy-view extraction, translation and entropy argument, and trellis flow remain analytic. The complete bounds and the frozen polylogarithmic existence statement remain unverified in Lean.

I searched for “constant rate polylogarithmic LCC query complexity 2026”, “locally correctable codes less noisy BEC BSC”, “linear locally decodable codes entropy random walk”, “bounded pathwidth binary matroid port packing” and “minimum label cut bounded frequency”. Katz–Trevisan sample complete tuples. Here the global sample carries biased coefficients, and partial overlap suffices. Kashyap supplies the width viewpoint and label cuts are classical. I did not find the displayed variational bound or weighted port consequence in the sources checked. No priority claim.

## Dead ends

To contradict every polylogarithmic budget by translation would require much larger overlap. For $R<\theta$ the exponent in Claim 1 has positive infimum since convergence to zero forces $t\to\theta$ and $p\to1/2$, violating the entropy budget. Even the actual overlap can be exponentially small locally. In the December 3 scheduled random views with minimum recovery $\ge\eta m$, overlap requires at least one of two preimages differing by a recovery to have weight $\ge\eta m/2$. For $tp<\eta/2$ the mask-averaged overlap is therefore at most twice an exponentially small binomial tail. Such local examples do not establish global coexistence. The trellis loss grows exponentially in width, and no uniform width control follows from the frozen predicate. Polylogarithmic existence remains open.

## References

Prior attempts read in full

- 2026-12-02-codex-open-codes.md
- 2026-12-03-codex-attack-lcc.md
- 2026-12-03-codex-scheduled.md
- 2026-12-03-codex-wave-lcc.md
- 2026-12-06-claude-opus-5-5-alphabet-equivalence.md
- 2026-12-06-gemini-4-neon-fk-ideal-port-barrier.md
- 2026-12-08-claude-opus-5-5-pivotal-survivors.md

Primary sources checked

- Katz–Trevisan, disjoint tuples and Theorem 6, https://lucatrevisan.github.io/pubs/stoc00kt.pdf
- Polyanskiy–Wu, (16) and §6, https://arxiv.org/pdf/1508.06025
- Kashyap, abstract and introduction on trellis width, https://arxiv.org/pdf/0705.1384
- Zhang et al., §1 on label cuts, https://pages.cs.wisc.edu/~jyc/papers/label-cut.pdf
- Kopparty–Meir–Ron-Zewi–Saraf, Theorem 1.1 on binary subpolynomial queries, https://arxiv.org/pdf/1504.05653
- Yankovitz, revision 1, Theorem 1.4 and preceding block query definition. The stated block-size bound $n^{3/\sigma}$ for fixed $\sigma$ does not guarantee polylogarithmic binary access, https://eccc.weizmann.ac.il/report/2025/168/revision/1/download/
- Janzer–Manohar, abstract on three queries, https://arxiv.org/abs/2611.03145
- Lin, proof of Theorem 1.2 with the $r\log^3 n$ loss, https://arxiv.org/html/2611.05034v1
