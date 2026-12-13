---
problem: partially-asynchronous-mac
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Interleaving gives an exact multi-letter capacity formula for every finite DM-MAC and uniformly lower semicomputable rays on the rational instances. A computable phase-profile upper bound is exact for channels with rank-at-most-one output slices. For binary XOR at rational delay fractions, restricting the multi-letter formula to independent symbols loses symmetric capacity precisely above a quarter-block delay.

## Approach

Keep the neighboring words as noise with their **whole-word laws**. For a fixed short length, transmit many independent columns of short words, row by row. Each long delay induces a permutation of columns and a short delay per column. Sparse pilots identify both the delays and a small part of each current message, excluding neighboring messages from the packing argument.

## Claims

Use bits. For $m\ge1$ let $d=\lfloor\alpha m\rfloor$, $\theta=\alpha m-d$. Choose arbitrary laws $P_i$ on $\mathcal X_i^m$. Draw three independent words per sender from its law, independently across senders. Write $U_i$ for the current word and $Z_e$ for the $m+d$ outputs at delays $e\in\{0,\ldots,d\}^2$ under `shiftedSym`. For nonempty $S\subseteq\{1,2\}$ set
\[
 J_S(e)=I(U_S;Z_e\mid U_{S^c}),\qquad
 F_S=\frac{1-\theta}{m}\min_e J_S(e).
\]
Write $R(S)=\sum_{i\in S}R_i$ and similarly for weights.

1. **[proved]** $\mathcal C_\alpha$ is the closure of the union over $m,P_1,P_2$ of $R\ge0$ satisfying $R(S)\le F_S$ for every $S$. For rational $\alpha=a/b$ one can restrict to $b\mid m$ and drop the fractional loss. Thus $C_{\rm ray}=\sup_{m,P_1,P_2}\min_S F_S/w(S)$ is uniformly lower semicomputable on the frozen inputs.
2. **[proved]** Let $f_S(p,q)=I(X_S;Y\mid X_{S^c})$ for independent single letters of laws $p,q$, and $\Delta=\max_{p,q} I(X_1;X_2\mid Y)$. For measurable simplex-valued profiles on the unit circle put
   \[
   U=\sup_{p,q}\min_{S,\ |\delta|\le\alpha}
   \frac{\int_0^1 f_S(p(t),q(t+\delta))\,dt}{w(S)} .
   \]
   On rational instances $U$ is computable and
   $0\le U-C_{\rm ray}\le\alpha\Delta/\min_i w_i$.
   In particular the frozen threshold algorithm exists on the subclass where each matrix $[W(y\mid x_1,x_2)]_{x_1,x_2}$ has rank at most one.
3. **[proved]** For noiseless binary XOR and rational $\alpha$, the symmetric ray is $1/2$. With $b\mid m$ and the additional restriction $P_i=\bigotimes_j p_{ij}$, the supremum in Claim 1 equals $1/2$ for $\alpha\le1/4$ and is strictly smaller for $\alpha>1/4$.

## Details

**1. Converse.** Take $P_i$ induced by uniform messages in any length-$m$ code. Given the current words the output is independent of the current indices, even for noninjective encoders. Independence across senders therefore gives exactly $J_S(e)$ for the information about the current indices in $S$ conditional on the other current indices. Fano bounds $(1-\varepsilon)\sum_{i\in S}\log M_i-1$ by this quantity simultaneously for all $e$. Take lengths tending to infinity with $\theta\to0$ (multiples of $b$, or density of irrational rotations) and errors tending to zero, possible by all-length achievability. Since $\log M_i/m\to R_i$, trimming each rate by a vanishing amount, clipped at zero, gives the claimed closure.

**1. Achievability.** Fix $m,P_i$ and strictly positive rates with all inequalities strict. Each sender must affect some channel row when the other input is fixed, or its individual information would vanish. At long length $n=mB+r$, $0\le r<m$, use exactly the prescribed message counts. Independently for every sender and index draw $B$ independent columns of law $P_i$, transmitting entry $j$ of column $h$ at $jB+h$ (zero-based), with fixed padding at the end. Repeat the same book. We will overwrite at most $2\rho n$ positions per sender for arbitrarily small fixed $\rho>0$.

*Pilots.* Let $D=\lfloor\alpha n\rfloor$. Partition each message set as evenly as possible into $\lceil 2^{\kappa n}\rceil$ colors for sufficiently small $\kappa>0$ below both rates. Independently mark each phase of each sender with probability $\rho$, using one mask per sender. At each mark replace data by an independent uniform input indexed by sender, phase and color, shared within that color.

Compare any two distinct hypotheses for both delays and current colors on $[D,n)$, where all hypotheses use current words. Use only positions marked for both senders under both hypotheses. At each time the probability of all required marks is at least $\rho^4$. Conditional on those marks, some sender has independent symbols across the hypotheses because its phase or color differs. The other sender can take the same suitable symbol under both with positive probability. Thus the two predictions are both marked and their output laws differ with probability bounded below by a positive constant independent of the hypotheses and $n$.

The count of such distinguishing positions has exponentially small probability of falling below half its linear lower bound on the mean, by bounded differences. For a fixed comparison only $O(n)$ independent mark bits and symbols enter and each phase mark or symbol affects at most two times. The number of hypothesis pairs is $O(n^4 2^{4\kappa n})$, so for small $\kappa$ we can fix pilots meeting every bound and the mask size limits (by Chernoff). Compare product likelihoods on the common marked positions. Under truth the probability a rival ties or wins is bounded by the product of the affinities $\sum_y\sqrt{P(y)Q(y)}$ of the predicted laws, by summing the geometric mean on that event. Distinct rows have maximum affinity strictly below one. Reducing $\kappa$ if necessary, a union bound gives exponentially small error for the rule requiring a unique winner against all rivals. This works uniformly over data. Independent uniform previous, current and next indices have pairwise distinct colors within each sender except with exponentially small probability by balance.

*Columns.* Analyze the decoder supplied the true delays $D_i$ and colors, adding the preceding error separately. For $0\le c<B$ use output times $jB+c$, $0\le j<m+d$, which fit since $D\ge dB$. Write
\[
 c-D_i=h_i-e_iB,\qquad 0\le h_i<B.
\]
Discard $c<\max(0,D-dB)$, at most $\theta B+O(m)$ columns, so $0\le e_i\le d$. Discard also unless $r\le h_i<B-r$ for both senders, costing at most $4r$ since $c\mapsto h_i$ is a permutation. The input at row $j$ now uses
\[
\begin{array}{c|c|c}
 \text{word}&\text{row}&\text{column}\\\hline
 \text{previous }(j<e_i)&j-e_i+m&h_i+r\\
 \text{current }(e_i\le j<e_i+m)&j-e_i&h_i\\
 \text{next }(j\ge e_i+m)&j-e_i-m&h_i-r .
\end{array}
\]
This follows by adding or subtracting $n$ and avoids all padding. Discard columns meeting any actual pilot, at most $12\rho n$ since each mask occurs in at most three blocks. Thus at least $(1-\theta)B-O(m)-12\rho n$ columns survive.

Fix actual indices with distinct colors per sender. In the random book, retained columns give independent copies of the short experiments with their respective $e$'s. Indeed each of the three column maps is injective on retained residues and distinct indices use independently drawn books of columns. For each candidate pair of the decoded colors, test every $S$ by summing over retained columns
\[
 \log\frac{\Pr_e(Z_e=z\mid U_1=u_1,U_2=u_2)}
                {\Pr_e(Z_e=z\mid U_{S^c}=u_{S^c})}
\]
using the candidate current columns and the original short laws, integrating out neighbors. Require each sum to exceed $n(R(S)+\eta)$ and a unique passing pair, assigning arbitrary defaults on failure. Reject undefined or zero ratios. Under truth the summands are bounded on support for fixed $m$, with means $J_S(e)$. The mean sum divided by $n$ is at least $F_S-(12\rho+o(1))\min_e J_S(e)$. For small $\rho,\eta>0$ this exceeds $R(S)+\eta$ by a fixed margin, giving exponentially small misses by Hoeffding.

For an incorrect pair differing exactly on $S$, none of its changed indices is an actual neighbor by the color test. Its changed columns are fresh independent draws even given the outputs and correct columns. The product of likelihood ratios for this $S$ has conditional mean one by the denominator. Markov and at most $2^{nR(S)}$ competitors give error at most $2^{-n\eta}$ per $S$. Summing expected average errors over the polynomially many delays selects a deterministic book working at every delay, for each sufficiently large $n$.

On an axis the individual bound is at most $\max_{x_{-i},p_i} I(X_i;Y\mid X_{-i}=x_{-i})$ by taking $e=0$ and entropy subadditivity. Use a constant helper attaining this maximum and the same one-sender pilot comparison and packing on the full current word with independent capacity-achieving letters (discard marked phases). Only the active delay and color are tested, with the helper fixed throughout. Zero capacity needs only singleton messages. Closure now gives all boundaries. The ray formula follows by downward closure and continuity of $\min_i R_i/w_i$. Enumerating rational laws at multiples of $b$ and taking running maxima of certified rational lower evaluations converges by continuity, since all distributions are finite and rational before taking entropies.

**2. Computable comparison.** The per-delay converse in the collision separation attempt (Claim 1) applied at $b\mid m$ gives the upper bound $U$, since equal-cell profile integrals interpolate affinely between grid shifts and both endpoints are grid shifts. For the reverse estimate take such profiles and independent letters in Claim 1. At shift $\delta=(e_1-e_2)/m$, positions with two current letters contribute the usual $f_S$. Each cyclic pair crossing the block boundary occurs twice, once with each letter current against an independent neighbor. For a singleton its contribution is $I(X_i;Y)$, for the sum it is $I(X_1;Y)+I(X_2;Y)$. In all three cases this subtracts exactly $I(X_1;X_2\mid Y)$ from $f_S$ by independence. The remaining positions carry no current input. These contributions add by temporal independence. At most $d$ pairs cross, proving the estimate since equal-cell profiles with $b\mid m$ approximate arbitrary profiles in $L^1$, uniformly in shift for the integrals by uniform continuity. Rank at most one makes the posterior a product for every positive-probability output, hence $\Delta=0$.

Here are details ensuring two-sided computation of $U$. Use rational equal-cell profiles for lower bounds. For upper bounds restrict shifts to $[-\min(\alpha,1/2),\min(\alpha,1/2)]$ by periodicity. Use the averaged constraints on grid bins $I=[j/t,(j+1)/t]$ contained in this band, starting with $t$ large enough for a bin to fit. Replace both profiles by averages on $M=t^2$ cells, adding $8\log|\mathcal Y|/(M|I|)$ to each averaged numerator. Indeed the unnormalized integral is over $(x,y)$ with $y-x\in I$ modulo one. On whole cell squares separate concavity of $f_S$ gives Jensen in each variable (conditional information is linear in the conditioning law). Squares cut by either boundary have total area at most $8/M$, since the difference there is within $2/M$ of an endpoint. This proves the upper bound. The finite optimizations are computable by rational meshes with certified entropy evaluation and a uniform modulus, e.g. $h_2(s)+s\log N$ for entropy on $N$ outcomes at total variation $s\le1/2$, applied to joint entropies. Cell overlap areas are rational.

For convergence take a weak-* converging subsequence of maximizing profiles along the limsup (bounded in $L^\infty$, separable predual, simplex constraints preserved). Average the bin inequalities over bins inside any fixed interior interval $J$, losing at most $2/t$ in length. The integral on $J$ is weak-* upper semicontinuous along this sequence. Indeed apply the same square estimate at fixed mesh size, pass to the limit of the cell averages, then refine using $L^1$ approximation of the limiting profiles. Thus the limiting profiles satisfy the interval inequalities without slack. Translation continuity in $L^1$ gives every shift, including endpoints. The upper and lower searches therefore close to any tolerance. When $\Delta=0$, compare an approximation of error less than $1/\mathrm{prec}$ to $p/q$, returning true below and false otherwise, including halting inside the gap.

**3. XOR.** Zero delay bounds the sum by one. At even multiples $m$ of $b$, take independent fair bits repeated in adjacent pairs for sender 1 and independent fair bits alternating with fixed zeros for sender 2. With delays given in $J_S$, each current pair of sender 1 has a clean copy. Each current fair bit of sender 2 can be recovered by XORing its output with the other output in the same sender-1 pair, even in a neighboring block, except at most two window endpoints. Thus the conditional entropy of the current pair given output is at most two bits and Claim 1 gives $1/2$. For $\alpha\le1/4$ independent letters also suffice. Make sender 1 deterministic on the first and last $d$ positions and fair elsewhere, sender 2 fair throughout. Crossing pairs have zero penalty and the individual normalized bounds are $1-2\alpha$ and $1$.

Suppose independent-letter symmetric values approach $1/2$ for $\alpha>1/4$. Fix $1/4<\beta<\min(\alpha,1/2)$. For a cyclic pair write $u,v$ for input entropies and $z$ for XOR entropy. The sum contribution is $z$ off the crossing set and $2z-u-v$ on it. Both are at most one since $z\le\min(1,u+v)$. The latter equals one only at $(u,v)=(1,0),(0,1)$, since fair XOR needs a fair input. As functions of the shift the integrated sums still interpolate affinely, since the crossing boundary is itself a translated cell endpoint. Thus the sum deficit tends uniformly to zero on $[-\beta,\beta]$.

Integrate the crossing deficit over positive shift magnitudes $s<\beta$ in each direction. Writing $x$ for distance into a prefix and $y$ for distance back into the opposite suffix, $s=x+y$. Hence on $x,y>0,\ x+y<\beta$ the integral of $1-2z+u+v$ tends to zero for each prefix/opposite-suffix pairing. By compactness and the equality cases, so do the integrals of $|u+v-1|$ and $\min(u,1-u)$ and $\min(v,1-v)$.

Consequently each edge entropy profile tends along a subsequence in $L^1(0,\beta)$ to a constant zero or one, opposite across each pairing. Indeed on the square $(0,\beta/3)^2$ averaging $|u+v-1|$ over one variable forces the other close to a constant, then extract convergent means. Extend to $(0,\beta-\epsilon)$ by pairing with $(0,\epsilon)$ for every $0<\epsilon<\beta/3$, then use boundedness. At zero delay the two prefixes cannot both tend to zero because $z\le u+v$ and the integrated deficit vanishes. Likewise for the suffixes. Thus one sender has both edges tending to zero. Its zero-delay rate is at most $1-2\beta+o(1)<1/2$, a contradiction.

## Verification

The original analytic check covered both padding signs, the extreme delays, the case $r=0$, and independence when neighboring indices might repeat. Color collisions are charged to average error before conditioning on distinct indices.

**Lean verification by Sol High (`gpt-6.2-sol`, 2026-12-12).** In [Interleaving.lean](../../lean/InfoTheory/Solutions/PartiallyAsynchronousMacSupport/Interleaving.lean), `shiftedSym_interleave` proves the symbol identity in Claim 1's Columns step against the frozen `shiftedSym`. For a retained column $c$ it matches every observed row to the short experiment with delay $e_i$ and sender columns $h_i+r$, $h_i$, and $h_i-r$ in the previous, current, and next words. The identity includes zero padding length and allows repeated long message indices. The module also proves the exact short-delay trimming criterion $e_i\le d\iff D_i\le dB+c$ and injectivity of the current-column map.

From `lean/`, both `lake build InfoTheory.Solutions.PartiallyAsynchronousMacSupport.Interleaving` and `lake env leanchecker InfoTheory.Solutions.PartiallyAsynchronousMacSupport.Interleaving` passed. The module's axiom guard checked all five public theorems against the allowlist `propext`, `Classical.choice`, and `Quot.sound`.

The complete multi-letter capacity formula and the results in Claims 2–3 remain unverified in Lean. In Claim 1, the retained-column count, random-code independence, pilot detection and packing, and Fano converse are analytic. The frozen `Statement` remains open.

## Dead ends

The phase converse forgets that the two appearances of a crossing pair involve different messages. Claim 3 rules out closing the gap simply by optimizing all time-varying independent letters in the finite-window formula. It does not refute tightness of the phase converse itself. Claim 1 supplies no effective cutoff on correlated word length. For general $\Delta>0$ below half-block delay I have neither converging upper certificates nor a single-letter characterization. The frozen uniform halting statement remains open.

## References

- I read `2026-12-02-claude-opus-5-5-collision-mac-separation.md` (Claim 1 converse), `2026-12-02-gemini-audit.md`, `2026-12-02-codex-open-network.md` and `2026-12-06-claude-opus-5-5-review-alpha-half.md` (short codes and half-block result), `2026-12-03-codex-attack-async-mac.md` (interval compactness, visible activities and fair XOR obstruction), `2026-12-08-claude-opus-5-5-tdma-not-optimal.md` (collision schedules).
- El Gamal and Kim, [Lecture Notes, v1](https://arxiv.org/pdf/1001.3404v1), checked Lecture 24 pp. 24–7 to 24–9 and 24–23. Farkas and Kói, [Kybernetika 2014](https://www.kybernetika.cz/content/2014/6/1003/paper.pdf), checked Theorem 4.10, Remark 4.11 and opening of §5. Their even-delay theorem leaves the contiguous band open.
- Csiszár, Farkas and Kói, [Error Exponents, §II-B](https://arxiv.org/pdf/1907.05139), checked the synchronization sequences and split-word convention. Wu et al., [Wrap-Decoding, 2025 v2](https://arxiv.org/abs/2501.12294v2), checked abstract only, on unsourced access and per-user error.
- Searched for discrete partially asynchronous MAC capacity and linear delays (including 2025–26), frame-asynchronous multi-letter formulas, interleaving, lower semicomputability, rank-one output slices and binary XOR delay thresholds. I found no matching interleaved formula or independent-letter threshold in the sources checked. No priority claim.
