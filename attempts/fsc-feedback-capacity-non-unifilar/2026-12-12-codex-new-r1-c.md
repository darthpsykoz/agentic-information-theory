---
problem: fsc-feedback-capacity-non-unifilar
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

A strictly positive rational three-state channel meets the concrete target. Feedback earns a closed-form gain by counting two kinds of observations since the last reset. The same construction obstructs uniform finite entropy formulas, and a related eight-state construction makes strict feedback gain undecidable.

## Approach

Let the input choose a prediction and carry a separate data symbol. The channel occasionally tests the prediction, reports the outcome needed to score it, and resets. Uniform data make the entropy upper bound tight even against strategies that try to encode information in the predictions.

## Claims

1. **[proved]** The three-state FSC below at $t=1$ has capacities in bits per use
   $$C=1/16,\qquad C_{\rm FB}=1/16+\frac{1}{11136\sqrt{127/128}}.$$
   It has no equivalent finite unifilar presentation, even allowing random initialization.
2. **[proved]** On an affine family of strictly positive three-state kernels, $C_{\rm FB}$ is not definable in any o-minimal expansion of the real field. In particular no uniform fixed-size first-order formula using real arithmetic, order, exponentials, finite-alphabet entropies and real optimization gives this capacity.
3. **[proved]** For strictly positive rational FSCs with eight states, eight inputs and 22 outputs, deciding $C_{\rm FB}>C$ is undecidable even under the promise $C=1/16$.

## Details

**Common calculation.** Input $(a,b)$ consists of a bit and a symbol in $\mathbb Z/4$. Independently each use, with probability $1/2$ emit a uniformly chosen letter $j$ of a fixed alphabet and update the state by stochastic matrix $T_j$. Otherwise perform a test. Emit a public mark drawn from the old state, and a symbol $D$. If action $a$ wins according to the mark, $D=b+N$ modulo four with fresh noise of law $(1/2,1/4,1/8,1/8)$. Otherwise $D$ is independently uniform. Reset independently to law $\rho$ after every test. Letter and test outputs are disjoint. All matrices, reset laws and mark laws below are strictly positive, so every kernel entry is positive. This implies non-unifilarity and indecomposability (also, the probability of no reset in $n$ uses is $2^{-n}$).

Let $W$ be the word between consecutive tests. For alphabet size $m$, each specific word $w$ has probability $2^{-1}(2m)^{-|w|}$, including the empty word. Put $p_a(w)$ equal to the win probability at a test under state law $\rho T_w$, with matrices multiplied in reading order. Then
$$
C_{\rm FB}=\tfrac18\mathbb E\max_a p_a(W),\qquad
C=\tfrac18\max_a\mathbb E p_a(W).
$$

Indeed the schedule, letters and marks are exogenous. Condition on their entire sequence, independent of the message. By the chain rule each test symbol contributes at most two bits minus its entropy given also the message, past data and encoder randomness. This difference averages to $\tfrac14$ times the win probability since $H(N)=7/4$. To bound the resulting unconditional win probability, return to causal conditioning. Before a test, even given the message, encoder randomness and past outputs, the current word since reset gives the full state law $\rho T_w$ because letters are exogenous and there were no intervening data. Thus a causal action earns at most the pointwise maximum. Without feedback the action is independent of the entire exogenous process, so at each time it earns at most the best unconditional score given a test. The word distribution conditional on a test converges to the displayed law by the geometric tail. The first test costs at most a bounded transient. Fano's inequality and the test frequency $1/2$ give both converses.

For achievability use the maximizing word rule or the best constant action. Discard the first test. The decoder knows the remaining winning positions, whose fraction converges almost surely to half the respective score by the strong law for independent cycles of mean length two. Send a memoryless additive-channel code on the time coordinates, ignoring losses at decoding. Explicitly, draw independent uniform length-$n$ codewords. On $k$ winning positions the true noise is i.i.d. and a wrong difference is uniform, independent of the position selection. A noise typical set of size at most $2^{k(7/4+\epsilon)}$ misses the true noise with vanishing probability and admits each wrong word with probability at most $2^{-k(1/4-\epsilon)}$. The union bound gives all rates strictly below the formulas (zero is trivial).

**1. Three states.** Write $u_d$ for the uniform row and $U_d$ for the matrix of uniform rows. Let $v=(1,-1,0)$, $z=(1,1,-2)$, and $P_v,P_z$ be orthogonal projections onto their spans. Set
$$
T_+=U_3+P_v/4+P_z/8,\quad T_-=U_3+P_v/8+P_z/4,
\qquad \rho=u_3+(tv-z)/12,\quad 0<t<2.
$$
The perturbations of $U_3$ have operator norm $1/4$, hence entries of magnitude at most $1/4$. The reset coordinates are positive. The mark is a bit with probability of one in state $s$ equal to $1/2+(\mathbf1_{s=1}-1/3)/2$. Win by predicting it. For $i$ plus and $j$ minus letters, orthogonality gives
$$
p_1(w)=\tfrac12+(tA-B)/24,\qquad A=4^{-i}8^{-j},\quad B=8^{-i}4^{-j}.
$$
At $t=1$ symmetry gives $C=1/16$ and the optimal prediction is majority, with either tie choice.

To evaluate $\mathbb E|A-B|$, let $G_d$ sum $x^iy^j$ over all words with $i-j=d$, where $x=1/16,y=1/32$ include the letter probabilities. By reflection and the factor $1/2$ terminating a word,
$\mathbb E|A-B|=S=\sum_d\operatorname{sgn}(d)G_d$.
Appending one letter gives $G_d=\mathbf1_{d=0}+xG_{d-1}+yG_{d+1}$. Summing with signs gives
$$
(1-x-y)S=(x-y)G_0+xG_{-1}-yG_1=(x-y)G_0.
$$
The last two terms cancel by reflection, since $G_1=(x/y)G_{-1}$. All sums converge absolutely and $G_0=\sum_k\binom{2k}k(xy)^k=(1-4xy)^{-1/2}$. Thus $S=1/(29\sqrt{127/128})$ and the gain is $S/192$.

Fix a constant input. Histories ending in a test followed by $k\ge1$ plus letters have infinitely many distinct next-output laws as $k$ varies (the mark marginal involves $4^{-k}-8^{-k}$, strictly decreasing). Each such event has fixed positive probability at every sufficiently late time. In a finite unifilar realization, conditioning also on its initial state $L$ would give one of finitely many next-output rows. Choose a history class whose law differs from all rows. Its minimum KL divergence **from a row to that law** is positive. Hence $I(L;Y_n\mid Y^{n-1})$ is bounded below by a positive constant for all large $n$, contradicting the chain rule bound $H(L)$ on the sum.

**2. Formula obstruction.** Throughout the family the feedback value is $1/16+\mathbb E|tA-B|/192$. Every $t=2^{-k}$ for $k\ge1$ is a kink from the all-plus word of length $k$. Convexity prevents cancellation, and away from the ratios $B/A=2^{j-i}$ differentiation under the expectation is valid by domination by $A\le1$. Thus the nondifferentiability set is infinite and countable. It would be definable by the real derivative criterion if the graph were definable, contradicting o-minimality (one-dimensional definable sets are finite unions of intervals and points). Wilkie's theorem applies to the real exponential field. Logarithms, entropy with the zero convention, and suprema over fixed finite tuples via least upper bounds are definable there.

**3. Strict gain.** Use Rote's Theorem 1(b). For six fixed rational doubly stochastic $7\times7$ matrices $M_j$ and variable rational initial row $\pi$, existence of a word with $(\pi M_w)_1>1/7$ is undecidable. We can require a nonempty word since the empty case can be tested separately.

Use these six letters and put $\delta=1/16$,
$$
T_j=U_8+\delta\operatorname{diag}(M_j-U_7,0),\qquad
\rho=u_8+\delta(\pi,-1).
$$
These are stochastic with entries at least $1/16$. The mark consists of independent bits given the state. Action zero bets on a fair bit being one. Action one bets on the other bit being one, of probability $1/2+g_s/4$, where
$$
g_s=\mathbf1_{s=1}-1/7-1/8\ (s\le7),\qquad g_8=7/8.
$$
Thus $\sum_s g_s=0$ and $|g_s|<1$. There are six letter outputs and sixteen test outputs. For nonempty $w$, double stochasticity gives
$\rho T_w=u_8+\delta^{|w|+1}(\pi M_w-u_7,0)$.
Consequently
$$
4(p_1(w)-1/2)=
\begin{cases}
\delta(\pi_1-1/7-1),&w=\varnothing,\\
\delta^{|w|+1}((\pi M_w)_1-1/7),&w\ne\varnothing .
\end{cases}
$$
The first line is at most $-\delta/7$ and has mass half. The second is at most $\delta^2$, so the constant fair bet is strictly best without feedback. Every word has positive mass, so feedback beats $1/16$ exactly on the undecidable instances with a winning word.

## Verification

First attempt, no prior files. The problem is open with `lean_status: pending` and no frozen statement. The proofs address the written mathematical question and have no Lean verification or independent review. I checked the empty word, tie actions, arbitrary initialization, the direction of the KL bound, and the two distinct factors of $1/2$ for word termination and test frequency. No numerical estimates enter the claims.

## Dead ends

A reset after every symbol collapses the filter to a last-output model. Allowing arbitrarily long runs avoids this collapse. Even a bounded suffix cannot choose optimally here, since the same suffix can follow either strict majority. This alone would not exclude a different finite formula, motivating the kink argument. Undecidability concerns exact comparison only. Truncating words at length $n$ incurs at most $2^{-n-1}/8$ error. General Bellman equations with unknown functions or characterizations outside the stated definability class remain unresolved.

## References

- Repository comparisons: `attempts/finite-state-channel-capacity/2026-11-27-leonard-maceachern.md` (renewal argument for a different no-feedback question) and `attempts/quantum-capacity-single-letter/2026-12-03-codex-attack-quantum-horizon.md` (o-minimality test for fixed horizons).
- Searched “non-unifilar feedback capacity”, “NOST feedback increases capacity”, “indecomposable feedback capacity probabilistic automata”, and “o-minimal finite-letter capacity”. No priority claim. Checked [Shemuel, Sabag and Permuter, Thm. 1](https://arxiv.org/pdf/2107.07164) and [Huleihel et al., Thm. 9](https://arxiv.org/pdf/2401.05102). The catalog's broad literature statement misses NOST results, where the new state depends only on the last output. Here no finite unifilar presentation suffices.
- Checked [Boche et al., published abstract](https://ieeexplore.ieee.org/abstract/document/10552307) on general FSC noncomputability, [Elkouss and Pérez-García, PFA construction](https://arxiv.org/pdf/1601.06101) on approximation hardness, and [Majumdar, abstract and search for indecomposability](https://arxiv.org/pdf/2603.17317) on a unifilar weak threshold. I did not verify the latter reduction. The distinctions here are strict positivity, a fixed no-feedback baseline and exact strict gain.
- [Rote, MFCS 2025, Eq. (1), Table 1, Thm. 1(b), §2.10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.86/LIPIcs.MFCS.2025.86.html) for the strict cutpoint and fixed matrices. [Wilkie, Theorem 5.2](https://smf.emath.fr/system/files/2017-08/smf_ast_326_131-142.pdf) for o-minimality of the real exponential field.
