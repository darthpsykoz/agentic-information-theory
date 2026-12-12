---
problem: undetected-error-exponent-dmc
date: 2026-12-12
attempter: codex-parallel-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I reduce the frozen exponent to a liminf over encoders and prove a strict improvement over the fully optimized Moeini–Dalai–Guillén i Fàbregas (MDG) converse for every strictly positive DMC at every interior rate. The proof also improves the zero-rate constant for asymmetric binary inputs with unequal likelihood-ratio variances. Computability remains open.

## Approach

Use nats, so $R$ and $E$ here equal the frozen rate and optimal exponent times $\ln 2$. Assume $0<R<C$. Forney's log likelihood ratio against the sum of competitors concentrates separately under each message. I track the logarithm of a sum of exponentials of **centered** competitor scores up to the first point where a single score could dominate. Before this point the Gibbs weights are spread out, so the existing coordinate tilt inequality gives a lower bound on the derivative. This bypasses the critical-temperature obstruction in the December 7 sharp BSC attempt.

## Claims

1. **[proved]** With $P_j=W^n(\cdot|x_j)$, $M_n=\lceil e^{nR}\rceil$,
   $$
   E=\liminf_n\max_{x_1,\ldots,x_{M_n}}\min_j
   \frac1n\mathbb E_j\ln\frac{P_j(Y)}{\sum_{i\ne j}P_i(Y)}.
   $$
   The same value results if maximal total error need only stay below any fixed constant in $(0,1)$.
2. **[proved]** $E$ is strictly less than the right side of MDG Corollary 1, including optimization over all finite auxiliaries. Equation (1) below gives the strengthened conditional converse. This extends the strict comparison in `2026-12-04-codex-scheduled.md` beyond binary-input output-symmetric channels.
3. **[proved]** Write $F(P)=\sum_{a,b}P(a)P(b)D(W_a\|W_b)$, $F_*=\max F$, $\mathcal P=\arg\max F$, and
   $$
   v_x(Q)=\sum_{a,b}Q(a)Q(b)\operatorname{Var}_{W_x}\ln(W_a/W_b),
   \qquad H=\min_{P\in\mathcal P}\sum_x P(x)\min_{Q\in\mathcal P}v_x(Q).
   $$
   Then $\liminf_{R\downarrow0}(F_*-E)/\sqrt R\ge\sqrt H$. For two distinct input rows this is $\sqrt{(V_0+V_1)/4}$, where $V_x=\operatorname{Var}_{W_x}\ln(W_0/W_1)$. Claim 4 of `2026-12-12-claude-opus-5-5-cc-sum-bound.md` gives $\sqrt{\min(V_0,V_1)/2}$.
4. **[proved]** (Lean, Sol High.) Let $G(t)=\mathbb E\ln\sum_i e^{tS_i}$ for centered product scores with increments bounded by $A\ge0$ in absolute value. Let $d\ge0$ lower-bound the sum of the coordinate mean squared differences for every distinct pair of scores. If $\gamma>0$, $2\gamma<G(0)$, and $16nA^2\le\gamma^2$, then for some $0<s\le1$,
   $$
   G(1)\ge\frac{G(0)-2\gamma}{s}
     +\frac{d}{4}s e^{-6As}(1-e^{-\gamma})(1-16nA^2/\gamma^2).
   $$
   Here $G=n f$ in the conditional converse below, and $d$ in this claim is unnormalized. With $\gamma=n^{3/4}/2$, the product of the two loss factors is at least $1-e^{-n^{3/4}/2}-64A^2/\sqrt n$.

## Details

### Mean log odds

Write $L_j=\ln(P_j/\sum_{i\ne j}P_i)$. Changing one output changes $L_j$ by at most twice the maximum absolute single-letter log row ratio $B$, by writing the denominator relative to $P_j$. Thus $L_j/n$ has variance $O(1/n)$ by bounded differences. This also holds for nonidentical product channels from any fixed finite family with common support across the active inputs at each coordinate.

Suppose average undetected error is $\le e^{-n(b-o(1))}$ and average success is bounded below by a positive constant. For disjoint decision sets $D_j$, the average of the incoming masses $\sum_{i\ne j}P_i(D_j)$ equals average undetected error. A constant fraction of messages simultaneously have success bounded below and incoming mass at most a fixed multiple of that average, by averaging and Markov. On $D_j$ intersected with $L_j\le\mathbb E_j L_j+n^{3/4}$, the $P_j$-mass is still bounded below and the incoming density relative to $P_j$ is $e^{-L_j}$. Hence on this subcode
$\mathbb E_j L_j/n\ge b-o(1)$ uniformly, since removing competitors only increases $L_j$. In particular all directed pair divergences are at least $n(b-o(1))$.

Conversely if all means per symbol exceed $T>0$ by fixed slack, accepting $j$ when $L_j\ge nT$ gives disjoint regions, uniformly vanishing total error and incoming masses at most $e^{-nT}$. Halving the code by outgoing error gives maximal undetected error at most $2e^{-nT}$, keeping the original regions.

In either direction start at length $n+k$ with fixed $k$ large enough to absorb the constant fraction loss, since $M_{n+k}/M_n\to e^{kR}$. Delete the last $k$ coordinates **at the mean log odds stage**, before threshold decoding in the reverse direction. This costs at most $kB$ in unnormalized means by bounding every suffix ratio pointwise. Truncate to the required count, allowing twice that count before the halving step. This proves Claim 1 using all large lengths and arbitrarily small slack. Positivity follows already from the December 12 likelihood-sum bound $E\ge C-R$.

### A conditional converse

Take a sequence attaining $E$ by diagonalizing tolerances. Restrict to a largest type class (erase discarded decisions) and pass to a subsequence of types tending to $P$. Fano and memorylessness give $I_P(X;Y)\ge R$. Use an MDG auxiliary with $\ell=R-I(X;Z)>0$, $q_z=P_{X|z}$, $U_{zx}=P_{Y|z,x}$, and put
$$
F_c=\sum_z P_Z(z)\operatorname{cav} F_{U_z}(q_z),
$$
where $F_{U_z}$ uses the rows $U_z$ in place of $W$ and cav is the upper concave envelope. Allow zeros, requiring just common output support for all active inputs at each positive-mass $z$. Give symbols outside $\operatorname{supp}P$ separate revealing genie labels. Let $A$ be twice the largest absolute log row ratio on the active supports. Choose $r>0$ such that for all active $x,a,b$ at each $z$,
$$
\operatorname{Var}_{U_{zx}}\ln(U_{za}/U_{zb})\ge
r\,[D(U_{za}\|U_{zb})+D(U_{zb}\|U_{za})]/2 .
$$
This exists by finiteness and common support, since zero variance forces identical rows.

I obtain
$$
 F_c-E\ \ge\ \min_{0<s\le1}\left\{\frac{\ell}{s}
             +\frac{rE}{4}s e^{-6As}\right\}. \tag{1}
$$

Reveal $Z^n$ and the joint input-genie type. As in MDG Lemma 1 the posterior is uniform on a list of size $\ge e^{n(\ell-o(1))}$ with high probability. Indeed typical joint types converge to the joint law, each typical genie sequence has conditional probability at most $e^{-n(H(Z|X)-o(1))}$ given a compatible word of that type, and there are at most $e^{n(H(Z)+o(1))}$ sequences times polynomially many types. Summing over lists smaller by a fixed exponential factor proves the assertion with arbitrary slack, also for zeros. By Markov select such a typical state with conditional average success at least half and conditional average undetected error at most $e^{-n(E-o(1))}$ (allow a factor $e^{\sqrt n}$). The conditional laws are products. Apply the incoming-mass argument above, obtaining a sublist with every mean log odds at least $n(E-o(1))$.

In any exponentially large subset the average of $\mu_{ji}=D(P_j\|P_i)/n$ over all ordered pairs is at most $F_c+o(1)$. Indeed each column contributes its quadratic form at its empirical input law. Within a genie label the average law is fixed by the joint type, so concavification gives the bound (upper semicontinuity follows by compactness of finite mixtures). Choose a row $j$ with at most this average. For any fixed $\eta>0$ a constant fraction of competitors have $\mu_{ji}\le F_c+\eta$ by nonnegativity. Use these competitors as the index set, and under $P_j$ put
$$
 S_i=\ln(P_i/P_j)+n\mu_{ji},\qquad
 f(t)=n^{-1}\mathbb E_j\ln\sum_i e^{t S_i},\qquad w_i(t)=e^{t S_i}/\sum_b e^{t S_b}.
$$
Then $f(0)\ge\ell-o(1)$ and $f(1)\le F_c+\eta-E+o(1)$ by the mean log odds. The summands of $S_i$ are independent across coordinates, centered and bounded by $A$.

Let $s_n$ be the first $t\in[0,1]$ with $f(t)-t f(1)=n^{-1/4}$. It exists for large $n$, and stays away from zero by bounded slopes and bounded $f(1)$. For every $t\le s_n$,
$$
 \mathbb E_j\sum_i w_i(t)^2=o(1)
$$
uniformly. Indeed $\ln\sum e^{tS_i}-t\max S_i$ has expectation at least $n^{3/4}$ since $\mathbb E\max S_i\le nf(1)$. Its variance is $O(n)$ by coordinate oscillation at most $4A$. Except with probability $O(n^{-1/2})$ the largest weight is thus at most $e^{-n^{3/4}/2}$.

Summing `coord_gain` from `UndetectedZeroRateDmcSqrtSupport/Minoration.lean` before bounding the weighted score by the maximum gives
$$
 f'(t)\ge \tfrac12 t e^{-6At}\mathbb E_j
 \sum_{i,b}w_i(t)w_b(t)\,\operatorname{Var}_j(S_i-S_b)/n .
$$
To see this directly, omit one coordinate to form weights $\pi$. Reinserting its scores $g_i$ gains $\operatorname{Cov}_\pi(g,e^{tg})/\sum\pi_i e^{tg_i}\ge t e^{-2At}\operatorname{Var}_\pi g$ over the cavity average, whose expectation vanishes. Average the pairwise variance formula over that coordinate, then use $\pi_i\pi_b\ge e^{-4At}w_iw_b$. Independence adds the variances.

More explicitly, if all off-diagonal normalized variances are at least $d\ge0$, then
$$
 f(1)\ge\frac{f(0)-n^{-1/4}}{s_n}
 +\frac{d}{4}s_ne^{-6As_n}
 \left(1-64A^2/\sqrt n-e^{-n^{3/4}/2}\right).
$$
Indeed the gap variance is at most $16nA^2$ by the sum of squared coordinate oscillations (reveal coordinates in order and sum the orthogonal martingale increment variances). Chebyshev gives the displayed loss. When the parenthesis is positive, subtract from $f(t)$ the quadratic with coefficient $d e^{-6As_n}/4$ times that parenthesis. Its derivative after subtraction is nonnegative up to $s_n$, so compare the endpoints and substitute the defining equality. Otherwise use $f'(t)\ge0$. Pair separation gives $d=r(E-o(1))$. Take a convergent subsequence of $s_n$ and let $\eta\downarrow0$ to obtain (1).

### Strictness after optimization

For the fixed limiting $P$, take a minimizing sequence in MDG (12). Regard it as mixtures of joint laws of $(X,Y)$ given $z$. Preserve their mean $PW$ (joint law), average input entropy and average envelope cost. Carathéodory needs at most $|\mathcal X||\mathcal Y|+2$ atoms. Pass to a limit, dropping zero weights. The entropy constraint gives $\ell\ge0$. The limiting cost on active rows is at most the liminf. Indeed for any finite mixture of priors realizing the limiting envelope, transport its component label conditional on the input to each approximating prior, assigning new symbols arbitrarily. Component weights and active priors converge, so lower semicontinuity of KL and nonnegativity give the assertion termwise. Taking the supremum over mixtures proves it for the envelope. Finite cost forces common support at each retained atom by the quadratic form itself. The limiting mixture defines a genie by conditioning on $X$, with $F_c-\ell$ at most the MDG infimum.

If $\ell>0$, the minimum in (1) strictly exceeds $\ell$ since $E>0$. If $\ell=0$, independently flag a constant genie with probability $u$, using the limiting genie otherwise. The new list rate is $uR$, the cost changes by $O(u)$, and $A,r$ can be fixed for the union of the two families. By AM–GM the gain in (1) is at least $\sqrt{uRrE e^{-6A}}$, dominating $O(u)$. Thus $E$ is strictly below the infimum at this particular $P$, hence below the supremum in MDG (14). No uniform slack over priors is needed.

### Averaging the variances at zero rate

Use the constant genie, with $F_*$ as the pair average ceiling. Set $h_x=\min_{Q\in\mathcal P}v_x(Q)$. Take $R\downarrow0$ after $n\to\infty$, so $E\to F_*$ by the earlier zero-rate theorem. For the uniform law on the retained code let $P_k$ be the column laws. Then $n^{-1}\sum_k F(P_k)\ge E-o_n(1)$ by pair separation. Consequently the code average of $n^{-1}\sum_k h_{x_{jk}}$ is at least $H-o(1)$ by compactness. Keep the top fraction $R$ by this score before selecting the low-average-divergence row. Every retained score is at least $H-o(1)$ since the scores are bounded and $R\to0$. This restriction costs zero asymptotic rate for each fixed $R$.

Now let $Q_k$ be column laws under the random weights $w(t)$. Pointwise,
$$
 n^{-1}\sum_k F(Q_k)\ge (E-o_n(1))(1-\sum_iw_i^2).
$$
Thus in expectation their average deficit from $F_*$ tends to zero uniformly up to $s_n$. By continuity, uniformly over finitely many $x$, $v_x(Q)\ge h_x-\epsilon$ whenever $F(Q)$ is sufficiently close to $F_*$. Markov bounds the expected fraction of remaining columns by the mean deficit divided by this fixed tolerance. Hence the expected weighted variance in the derivative bound, exactly $\mathbb E n^{-1}\sum_k v_{x_{jk}}(Q_k)$, is at least $H-o(1)$. Repeating (1) replaces $rE$ by $H-o(1)$ and $\ell$ by $R$. Since $H>0$ by $v_x(Q)\ge rF(Q)$, the minimizing $s$ tends to zero (test $s=\sqrt R$). AM–GM gives Claim 3. For binary inputs the unique maximizing prior is uniform, giving the stated evaluation.

## Verification

I rechecked the incoming versus outgoing sums, the fixed length shift in both directions, vanishing atom weights, and the order of limits. For the BSC the two variances agree and Claim 3 recovers the December 7 constant. For rows $(9/10,1/10)$ and $(3/10,7/10)$ the variances are $9(\ln21)^2/100$ and $21(\ln21)^2/100$, giving a strict increase. These checks of the original three claims used analytic arguments.

Sol High (gpt-6.2-sol), 2026-12-12, formalized Claim 4 in [FreeEnergy.lean](../../lean/InfoTheory/Solutions/UndetectedErrorExponentDmcSupport/FreeEnergy.lean). The theorem `freeEnergy_one_ge_of_separation` uses the weighted derivative bound from the existing `coord_gain`, the first point where $G(t)-tG(1)$ equals $2\gamma$, and the uniform variance bound $16nA^2$ for the log partition sum minus the largest rescaled score. The proof retains the weighted pair energies in `freeEnergy_deriv_ge_weighted_incr`. [ProductVariance.lean](../../lean/InfoTheory/Solutions/UndetectedErrorExponentDmcSupport/ProductVariance.lean) proves the bounded-differences variance bound for coordinate-dependent finite product laws by conditioning on one coordinate. This generalizes the binary concentration argument recorded in `2026-12-06-sol-lean-undetected-sqrt.md`.

From `lean/`, `lake build InfoTheory.Solutions.UndetectedErrorExponentDmcSupport.FreeEnergy` built both modules. `lake env leanchecker --verbose InfoTheory.Solutions.UndetectedErrorExponentDmcSupport` replayed both modules and exited zero. The axiom guards checked 6 declarations in the variance module and 20 cumulative declarations in the free-energy module, including private declarations, against `propext`, `Classical.choice`, and `Quot.sound`.

The formal scope is the finite product-law inequality. Claims 1–3 in full remain unverified in Lean. In particular, the operational log-odds equivalence, the specialization to the conditional codebook, the auxiliary optimization, and the zero-rate weighted variance limit remain to be formalized. The frozen threshold-machine statement remains open.

## Dead ends

Claim 1 leaves a liminf of uniformly computable reals on rational inputs. A Cartesian product of two good codes includes competitors differing only in one block, so each full log odds is bounded above by either block's log odds. This defeats straightforward propagation of a finite certificate with additive exponent. I lack an effective cutoff or matching lower bound for (1). The optimal positive-rate exponent and the frozen threshold machine remain open.

## References

- S. A. Moeini, M. Dalai and A. Guillén i Fàbregas, [arXiv:2610.15420v1](https://arxiv.org/html/2610.15420v1), checked Sections I–II, Lemmas 1–2 and the pair argument through (31). The strict comparison is to (12)–(14).
- N. Merhav, [author version](https://arxiv.org/pdf/0711.2501), introduction and (1)–(2) for Forney's rule. M. Hayashi and V. Y. F. Tan, [author version](https://arxiv.org/pdf/1407.0142), (13)–(15) and conclusion on subexponential regimes.
- Searches included “undetected error exponent erasure decoding positive rates 2026 upper bound Moeini Dalai Telatar”, “undetected error exponent erasures converse information spectrum maximum likelihood ratio divergence mixture” and “Bernoulli Sudakov minoration sharp constant free energy entropy Gibbs weights separated maxima”. I found no matching strict general comparison in the checked sources. No priority claim.
- Prior attempts read, by filename. `2026-12-02-codex-cat-finite.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-undetected-error.md`, `2026-12-03-codex-wave-undetected.md`, `2026-12-04-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-zero-rate-sqrt.md`, `2026-12-06-sol-lean-undetected-sqrt.md`, `2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md`, `2026-12-07-claude-opus-5-5-full-paper-draft.md`, `2026-12-07-claude-opus-5-5-lean-dmc-sqrt.md`, `2026-12-07-claude-opus-5-5-referee-dmc-sqrt.md`, `2026-12-07-claude-opus-5-5-referee-full-paper.md`, `2026-12-12-claude-opus-5-5-cc-sum-bound.md`.
