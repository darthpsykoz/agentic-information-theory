---
problem: ising-channel-capacity
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I claim a negative answer to the structural question for every fixed Markov order.
The argument replaces two flips in a long alternating input block and bounds the resulting output entropy loss uniformly in the surrounding block length. The exact value of capacity remains open.

## Approach

Use bits in sign notation and logs to base two. Write a *stay* for an input equal to its predecessor and a *flip* for a change. For fixed initial bit, the objective on a finite interval is
$$J=H(Y)-\mathbb E\#\text{flips}.$$
With a random preceding bit we use the same functional, equivalent to including that bit in the input. Changing to the prescribed initial bit changes only the first output and first cost, hence changes $J$ by at most two.

An alternating output requires a long alternating input segment. If a Markov source allows indefinite alternation, the corresponding two-cycle can produce every output word. This gives a way to make distant interactions in the log likelihood small even for sources with forbidden transitions.

## Claims

1. **[proved]** Every stationary irreducible finite-order binary Markov input has information rate strictly below $C_{\rm Ising}$.
2. **[proved]** For each fixed order $k$, even the limsup of the best normalized block information over time-homogeneous order-$k$ kernels and arbitrary initial windows is strictly below $C_{\rm Ising}$. The kernel may vary with block length.

## Details

**Proof of 1.** Use the irreducible graph of positive-probability length-$k$ contexts, taking $k\ge1$ (also covers iid). Each edge appends a bit. An alternating output word permits at most one stay along any producing path. Indeed, at two successive stays $i<j$ the forced bits differ by a sign factor $(-1)^{j-i-1}$, opposite to the required factor $(-1)^{j-i}$. A run of $k+2$ flips visits both alternating contexts and traverses their two-cycle.

**Missing cycle.** If this cycle is absent, take $m=2k+4$. Even with one stay, one of the two runs of flips must have length at least $k+2$, so an alternating output word of length $m$ is impossible. In disjoint blocks of $m+1$ edges, independently with probability $e$, replace the first $m$ input bits by successive flips from the original left endpoint, keeping the final bit unchanged. Given the edit mask, unedited outputs retain their original joint law, so the conditional output entropy loses at most $(m+1)e$ per block. The expected cost rises by at most that much. But the specified word in the first $m$ outputs reveals an edit and occurs with probability $e2^{-m}$. Thus mutual information between mask and outputs is at least $e2^{-m}\log(1/e)$ per block, by independence of mask bits, conditional subadditivity and posterior divergence on this event. Taking $e$ sufficiently small gives a strict rate gain.

**Present cycle.** The period is one or two. Condition on the initial cyclic class so the class at each time is fixed. We can average the gains over classes at the end, losing at most one bit in the original block entropy. Use consecutive even-length blocks of $n$ edges. In each, let $E$ specify a chosen alternating starting context in its class and $n$ flips. Its probability $p$ satisfies $-\log p=O(n)$ by positivity on the cycle and stationarity within class at even times.

Edit the blocks successively, always testing $E$ on the original inputs. On $E$, with independent probability $e$, replace flips at two same-parity sites $i<j$ by stays, following the modified recursion for the intervening bits. This restores the original final bit and saves two flips. The sites will be chosen deterministically for each block before transmission.

For the block currently under consideration, write $Z$ for all exterior outputs, including those from earlier edits. In the law just before this edit put
$$q_z(y)=P(Y_{\rm block}=y\mid Z=z),\qquad
w_z=P(E\mid Z=z),\qquad f_z=-\log q_z.$$
On $E$ the block output law is uniform $U$ independently of $Z$. Thus $q_z\ge w_z U$ and for $F(y)=\mathbb E[f_Z(y)\mid E]$,
$$0\le F(y)\le n+\mathbb E[-\log w_Z\mid E]\le n-\log p=O(n).$$
The last inequality follows from nonnegative divergence of $P_{Z\mid E}$ from $P_Z$. Only $w_z>0$ matters here.

Write $\widehat F_S=\mathbb E_U[F(y)\prod_{t\in S} y_t]$. Conditional on $E$ and actually making the replacement, the output has density $(1+s y_i)(1-s y_j)$ relative to $U$, where $s$ is the first forced sign. It is the same $s$ for all choices of $i$ of a fixed parity. Put $g=s(y_i-y_j)-y_i y_j$. The exterior is unchanged and $q'_z=q_z+e w_z U g$. The exact entropy change is the cross-entropy change minus divergence. Consequently
$$\Delta J\ge ep\left(2+s(\widehat F_i-\widehat F_j)-\widehat F_{ij}-3e/\ln 2\right).$$
Indeed $D(q'_z\Vert q_z)\le \chi^2(q'_z\Vert q_z)/\ln 2\le 3e^2w_z/\ln 2$ since $\mathbb E_U g^2=3$. Here $P_Z(z)w_z=p P_{Z\mid E}(z)$ converts the averaged linear term into $ep\,\mathbb E_U[gF]$. Subscripts denote singleton or pair sets.

**Bounding the pair term.** For output sign $b$ let $M_b$ have entries equal to context transition probabilities times the probability of emitting $b$ on that edge. Restrict to the prescribed cyclic classes at each time. Then
$$q_z(y)\ \propto\ l M_{y_1}\cdots M_{y_n} r$$
for nonnegative boundary vectors. Indeed the original Markov path factors at the two endpoint contexts. Earlier edits depend only on the original path to the left and independent coins, and the right exterior uses only the ending context and future. This factorization is needed only *before* editing this block.

There is a fixed even-length output word $B$ whose product has support a nonempty rectangle of rows times columns in each possible starting class. Use long even alternating prefix and suffix, each long enough to force a visit to an alternating context by the one-stay observation. In period two the cycle alone connects these visits at their given times, since the class specifies the alternating context. In period one insert a middle word allowing every alternating context to reach either alternating context. To construct it, choose an even-length path from the first to the second and another from the second to the first (finite irreducible aperiodic graph), and concatenate compatible outputs. Either path may be bypassed by flips for its full even length. Hence any viable starting row can be joined to any viable ending column by retaining the initial path up to its prefix visit and the terminal path from its suffix visit, using flips to and from the middle. The cycle ensures nonemptiness.

Here is the contraction detail. Let $0<d<1$ lower-bound all positive entries of these rectangle products, whose entries are at most one. Compare the two forward rows for the two choices at $i$. After one intervening $B$ they have common support and their componentwise ratios have maximum divided by minimum at most $d^{-2}$, since for either incoming row $u$ each positive coordinate of the product lies in $[dA,A]$, where $A$ sums $u$ over active input indices. Neither row dies since $w_z>0$. Subsequent nonnegative products take weighted averages of ratios on the surviving support. Each further disjoint $B$ contracts the range (maximum minus minimum) according to
$$\mathrm{range}_{\rm new}\le (1-d)\mathrm{range}_{\rm old}.$$
Indeed the weights for every active column dominate $d$ times the same probability vector, the normalized denominator row on active incoming indices. The minimum cannot decrease. Thus after $h\ge1$ copies, the absolute mixed difference of $f_z$ in $i,j$ is at most
$$\log\big(1+(d^{-2}-1)(1-d)^{h-1}\big).$$
This is because either choice at $j$ and the remaining suffix evaluate the two rows against a common nonnegative column for that choice, so both likelihood ratios lie between the same extrema.

Take $n=2a^4$ and grid sites $2a,4a,\ldots,2a^4$. Between any adjacent sites, under $U$, disjoint aligned trials for $B$ succeed independently with probability $2^{-|B|}$. Choose a fixed $h$ making the displayed bound below one. The probability of fewer than $h$ successes is exponentially small in $a$ by the binomial formula. On failure bound the mixed difference of $F$ by $4\|F\|_\infty=O(n)$. On success average the uniform mixed-difference bound over $Z\mid E$. Since the pair coefficient averages one quarter of the mixed difference, $|\widehat F_{ij}|<1/2$ for all adjacent grid pairs for large $a$, uniformly in the horizon and preceding edits.

**Choosing the sites.** Parseval gives $\sum_i\widehat F_i^2=O(n^2)$. If every adjacent grid pair had $s(\widehat F_i-\widehat F_j)<-1/2$, the signed coefficients would increase by more than $1/2$ per step. Their squared sum would be $\Omega((a^3)^3)$ (pair the first and last thirds), contradicting $O(a^8)$. Choose a pair avoiding this. With $e=1/10$ the gain exceeds $ep/2$ per block. All constants are uniform for the fixed source, and there are only finitely many phases. Fix a sufficiently large $n$ before sending the number of blocks to infinity. The successive gains telescope, $p$ is fixed and positive, and the initial-bit and phase costs vanish per symbol. All edits are randomized input preprocessing without output access. This proves 1.

**Proof of 2.** Take a subsequence approaching the limsup and pass to limits of the kernels and the time-averaged context laws by compactness. The limiting law is invariant by telescoping the one-step balance equations. Every fixed-length window law averaged over positions converges to that of this stationary chain, by polynomial dependence on the kernel given the starting context. Initial and end effects vanish. For each fixed $m$, partition the outputs into length-$m$ blocks for each offset, bound entropy by subadditivity, then average over offsets and use concavity. This bounds limiting normalized entropy above by $H(Y_1^m)/m$ for the stationary limit (at most $2m$ boundary bits per offset). The flip cost converges directly. Let $m\to\infty$. The resulting stationary rate is a finite mixture average of irreducible rates, since revealing the component costs bounded entropy. Claim 1 makes this strictly below capacity. Order zero is included in order one.

## Verification

First attempt, with no prior filenames in this problem directory. The problem has `lean_status: pending` and no frozen statement. This unreviewed proof addresses the written structural question only. I rechecked the opposite forced signs for even separation, preservation of the exterior under edits, zero transition probabilities, period two and arbitrary initial windows. No numerical claim or formal verification is used.

## Dead ends

Trying to identify the optimal finite kernel directly leaves an output entropy rate with unbounded conditioning length. Assuming positive transitions to justify forgetting would exclude precisely the boundary kernels that might attain capacity. The alternating-output argument supplies a rectangular product or a missing word instead. The argument gives no uniform gain as the order grows, so this gives no formula for capacity and does not exclude general hidden Markov inputs.

## References

- Repository cross-checks: `problems/finite-state-channel-capacity.md` and `attempts/finite-state-channel-capacity/2026-11-27-leonard-maceachern.md`. The renewal counterexample there uses a different channel. See also `hypotheses/finite-state-capacity-spectral-dual-analyticity.md` on the distinction between fixed-input and marginalized matrix products.
- [Sharov and Roth, On the Capacity of Generalized Ising Channels](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2017/03/bellman.pdf), author PDF, §II, Example 2.3 and Fig. 4, finite-memory lower bounds.
- [Huleihel et al., Computable Upper Bounds on the Capacity of Finite-State Channels](https://www.ee.bgu.ac.il/~haimp/IT_Computable_Upper_Bounds_on_the_Capacity_of_Finite-State_Channels.pdf), published p. 5680, (19) and Theorem 8. They report 0.5451 as lower and approximately 0.5482 as upper. I did not verify the problem file's suggestion of a lower bound near 0.548.
- [Han, Marcus and Wu, Markov capacity for factor codes with an unambiguous symbol](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/markov-capacity-for-factor-codes-with-an-unambiguous-symbol/13F1C1D685F90F14902E1A5C4DB8798C), §3 on fixed-order capacity and §4 on deterministic factors.
- Web searches included “Ising channel” with “without feedback”, “finite-order”, “Markov input”, “0.5482”, “0.5451” and 2025–2026 bounds. I found no Ising-specific nonattainment theorem there. [Huleihel et al., The Duality Upper Bound for Finite-State Channels with Feedback](https://arxiv.org/abs/2401.05102) (abstract checked) concerns feedback. These checks do not establish priority.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
