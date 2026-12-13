---
problem: list-decoding-capacity-binary-linear
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain an exact threshold and a parity-dependent logarithmic correction to the threshold dimension for uniform random binary linear subcodes of a repeated fixed inner code, for sufficiently large fixed lists. This includes ordinary random binary linear codes and gives reciprocal-gap lists at all binary centers for fixed disjoint parity blocks. The converse for every code remains open.

## Approach

I tried to force an affinely independent list in a fixed code by counting difference matrices modulo common translation. The obstruction appears below. In the random ensemble, counting each matrix once yields a minority-weight enumerator. Entropy submodularity under transpositions controls proper projections in the second moment.

## Claims

Fix $0<p<1/2$ and a binary linear space $U\le\mathbb F_2^b$ of dimension $d>0$ with every position active. Use bits, $n=bm$, $R=\lfloor pn\rfloor$, and $C$ uniform among binary $k$-subspaces of $U^m$. Write $|x|$ for Hamming weight. Set
$$
 A(z)=\sum_{x\in U}z^{|x|},\qquad
 F=\min_{0<z\le1}(\log_2 A(z)-bp\log_2 z).
$$
For $t=L+1$, let $D=U^t/\operatorname{diag}(U)$ and
$$
 w([x])=\min_{y\in\mathbb F_2^b}\sum_{i=1}^t|x_i+y|,\quad
 P_t(z)=\sum_{v\in D}z^{w(v)},\quad
 H_t=\min_{0<z\le1}(\log_2 P_t(z)-tbp\log_2 z).
$$
Put $r=t-1$, $a_t=t/2$ for odd $t$ and $a_t=1/2$ for even $t$.

1. **[proved]** For every sufficiently large fixed $t$ depending on $U,p$, set
   $$
   K_t(m)=m(d-H_t/r)+(a_t/r)\log_2 m.
   $$
   The probability that some binary radius-$R$ ball contains at least $t$ words of $C$ tends to zero if $k-K_t(m)\to-\infty$ and to one if $k-K_t(m)\to+\infty$.
2. **[proved]** $H_t=tF+O(e^{-ct})$ for some $c>0$. Hence the limiting threshold rate is $(d-F)/b-F/(bL)+O(e^{-ct}/L)$. At rate $(d-F)/b-\varepsilon$ rounded down in dimension, the maximum list size is $F/(b\varepsilon)+O(1)$ with high probability for each sufficiently small fixed gap. For $U=\mathbb F_2$, $F=h_2(p)$ and the threshold rate strictly exceeds $1-th_2(p)/(t-1)$.

## Details

**The tilts.** Under $\mu_z(x)=z^{|x|}/A(z)$ on $U$, mean weight increases strictly from zero to $b/2$ (derivative in $\ln z$ equals variance). Thus the optimizer $z_*$ for $F$ is interior and $H(\mu_{z_*})=F\in(0,d)$. For a coset $O=y+U$ its enumerator is
$$
 A_O(z)=2^{d-b}(1+z)^b\sum_{u\in U^\perp}(-1)^{u\cdot y}
 ((1-z)/(1+z))^{|u|}
$$
by character expansion. For $0<z<1$, $A_O<A$ outside $U$ since some sign is negative. Each bit under $\mu_z$ has probability strictly below half of being one, since inserting $(-1)^{x_j}$ into $A$ replaces $|u|$ by $|u+e_j|$ with all signs positive.

Choosing minimizing centers embeds quotient letters into tuples of errors in a common coset, giving $P_t(z)\le\sum_O A_O(z)^t$. Conversely $t$ independent $\mu_z$ samples have strict zero majority in every bit except with probability $O(e^{-ct})$ by Hoeffding. Such tuples are unique in their class among tuples with this property and their total weight equals $w$. Thus
$$
 P_t(z)=A(z)^t(1+O(e^{-ct}))
$$
uniformly on compact subintervals of $(0,1)$. By matching these tuples, the quotient law of the independent samples differs from $Q_z(v)=z^{w(v)}/P_t(z)$ by $O(e^{-ct})$ in total variation.

The optimizer $z_t$ for $H_t$ tends to $z_*$. In $\ln z$ the convex objectives divided by $t$ converge locally uniformly to the objective for $F$. Any two interior points bracketing $z_*$ have strictly larger limiting values, trapping all minima between them eventually. Uniform comparison there proves the estimate for $H_t$. Write $Q=Q_{z_t}$, so $\mathbb E_Q w=tbp$ and $H(Q)=H_t$. Claim 2's list assertion follows from Claim 1 by taking $L$ on either side of $F/(b\varepsilon)$ with margin two, rounding outwards. In the scalar case $P_t(z)=\tfrac12\sum_j\binom tj z^{\min(j,t-j)}<(1+z)^t$ for $z>0$, giving strictness at $z_*$.

**Strict projection gap.** Identify $D$ with $U^r$ by differences from the last entry. The binary coefficient space is $E=\{a\in\mathbb F_2^t:\sum a_i=0\}$. For $V\le E$ let $f(V)$ be the joint entropy under $Q$ of the $U$-valued sums $\sum a_i x_i$ for a basis of $V$. For sufficiently large $t$,
$$
 f(V)>(\dim V)H_t/r\qquad(0<V<E).
$$
Every line has entropy at least $H(\mu_{z_t}*\mu_{z_t})-o(1)$ uniformly, by the total variation estimate, continuity on the fixed alphabet $U$, and entropy monotonicity under independent additions. The limit strictly exceeds $F$ by strict concavity applied to translates of a nonuniform full-support law, while $H_t/r\to F$.

Now $f$ is permutation invariant and submodular, since intersection outputs are common functions of both output sets and joint outputs give the sum space. Minimize $f(V)/\dim V$ over nonzero spaces and choose a minimizer of least dimension. Two minimizers with nonzero intersection have a minimizing intersection by submodularity and modularity of dimension. Our minimizer has dimension at least two by the line bound. It intersects each transposed copy in codimension at most one since a transposition fixes a hyperplane pointwise. Thus it is invariant under all transpositions. It contains a nonconstant vector, hence by adding a transposed copy contains a pair vector $e_i+e_j$, whose orbit spans $E$. This proves strictness.

**Counting witnesses.** A word in $D^m$ gives $r$ difference columns in $U^m$. Call it feasible if the corresponding $t$ words (last word zero) admit a center at distance at most $R$ from each. Translating any ordered list by its last word gives such a witness with columns in $C$. Conversely a feasible witness with independent columns in $C$ gives $t$ distinct codewords there. For fixed sufficiently large $t$ the count of feasible witnesses before testing inclusion is
$$
 \Theta(2^{mH_t}m^{-a_t}).
$$
The lower bound holds within any fixed small empirical neighborhood of $Q$. Choose it small enough to ensure full support, hence column rank $r$, and preserve the strict projection gaps.

Under $Q^m$ put $W=\sum w$ and $j=tR-W$. Feasibility requires $j\ge0$. To convert probability at slack $j$ to count multiply by $2^{mH_t}z_t^{tmbp-tR+j}$. Rounding costs only a constant.

For iid increments of fixed finite support in $\mathbb Z^s$ containing $0,h e_1,\ldots,h e_s$ with positive probabilities ($h$ a positive integer), every atom of the sum has probability $O(m^{-s/2})$. A closed box of side $h$ just below the mean in every coordinate has probability $\Omega(m^{-s/2})$, also after a bounded shift. Indeed condition on locations and values outside these designated atoms. Except with exponentially small probability the remaining count is linear in $m$, and the residual multinomial has maximum mass $O(m^{-s/2})$ by Stirling (a mode has counts within $O(1)$ of their means by single-count exchanges). With probability bounded below the conditional mean is within $O(\sqrt m)$ of the mean by total variance and Chebyshev. The box then contains a compatible lattice point with counts within $O(\sqrt m)$ of conditional means, of mass $\Omega(m^{-s/2})$ by Stirling. Excluding empirical laws outside a fixed neighborhood costs exponentially little by Hoeffding.

For odd $t$ use the $t$ distances to the unique bitwise majority in each block as increments. Their means are $bp$ by symmetry. The designated atoms come from zero and a single outlier equal to any fixed nonzero $u\in U$, with $h=|u|$. The box below $(R,\ldots,R)$ gives feasible tuples with bounded slack. Conversely each change from majority costs at least one in total distance. For feasible tuples majority distances are each at most $R+j$ and by their sum at least $R-tj$. Sum the atom bound over $O_t((1+j)^t)$ possibilities and then against $z_t^j$.

For even $t$ use scalar increments $w$ with the same $h$. This gives the upper bound immediately. For the lower bound restrict $W$ to a width-$h$ interval just below $tR-B$ for a sufficiently large constant $B$. At tied bits initially split the two center choices equally, giving fractional distances with equal expectations. On a sufficiently small empirical neighborhood of $Q$ the totals differ from $W/t$ by at most $\eta m$ for arbitrarily small fixed $\eta$. For each unordered equal bipartition $S,S^c$, a positive fraction of blocks have letter represented by $u$ on $S$ and zero elsewhere. Reserve one tied bit per such block. Varying its split changes distances in direction $\mathbf1_S-\mathbf1_{S^c}$. These directions span the real zero-sum hyperplane by exchanging two indices. A fixed basis thus permits equalization using $O_t(\eta m)$ change per basis direction, within the available half-counts for small enough $\eta$. Round aggregate splits per tie pattern to nearest integers, incurring at most $2^t$ error per word. Taking $B>t2^t$ proves feasibility.

**Second moment.** Put $s=dm-k$. By nesting uniform subspaces it suffices to work within $O(\log m)$ of $K_t(m)$. The inclusion probability for fixed $j$ independent columns is
$\prod_{i=0}^{j-1}\frac{2^k-2^i}{2^{dm}-2^i}=(1+o(1))2^{-sj}$
by symmetry on ordered independent tuples, since $d>H_t/r$ eventually. The expected count of feasible rank-$r$ witnesses is $\Theta(2^{r(k-K_t(m))})$, even restricting to the neighborhood above. This gives the vanishing side for independent witnesses.

On the diverging side count only nearby witnesses. Pairs with disjoint spans contribute at most $(1+o(1))$ times the squared expectation. Equal spans give at most a constant times the expectation since there are boundedly many ordered bases. For intersection dimension $0<j<r$, fix the first matrix. Some $j$ independent combinations of columns of the second are specified combinations of the first, with boundedly many coefficient choices. For each empirical law $T$ of the second, conditional multinomial counting gives at most $2^{m(H(T)-H(AT))}$ completions for this projection $A$ (group positions by projected letter). There are polynomially many laws. Shrinking the neighborhood makes the exponent per block at most $H_t-jH_t/r-\delta$ for some $\delta>0$ for all such projections. Relative to independent pairs the inclusion probability increases by $O(2^{sj})$, with $s=mH_t/r+O(\log m)$. Thus these overlaps contribute exponentially little relative to the squared expectation. Chebyshev proves existence with high probability.

**Dependent lists.** Choose $0<\tau<1/2$ with $b h_2(\tau)<F$. With high probability every nonzero codeword weighs at least $\tau n$ by the ball bound and a union bound. For a coset $O$ of $U^m$ put $M_O=2^{mF}\beta^{q(O)}$, where $q(O)$ counts nonzero coset blocks and $\beta<1$ is the square root of the largest ratio $A_{O'}(z_*)/A(z_*)$ over nonzero block cosets (use $1/2$ if none). Then $|O\cap B(0,R)|\le M_O$ by tilting. For $v\in U^m$ of weight at least $\tau n$,
$$
 |\{x\in O:|x|,|x+v|\le R\}|\le M_O\,2^{-\gamma m}
$$
for a fixed $\gamma>0$. Bound the indicator by $z_*^{(|x|+|x+v|)/2-mbp}$ and factor over blocks. Cauchy–Schwarz bounds each block sum by its coset enumerator. Each nonzero coset block saves an extra factor $\beta$ relative to the budget. Each shifted zero coset block saves a fixed factor by strict Cauchy–Schwarz, since translating zero changes its weight. At least $\tau m$ blocks are shifted.

Take an affine basis of $l+1$ errors in one coset for a list of rank $l<r$. Its $N=t-l-1$ extra points yield at least $J=\max(1,\lfloor\log_2 N\rfloor-1)$ successive intersection savings. Here is the binary triangular argument of Yuan–Zhu. For one saving isolate any term in a nonbasis odd sum. For more, among extra coefficient vectors find $a_0,\ldots,a_h$ with $h\ge\lfloor\log_2 N\rfloor$ and distinct pivots $i_j$ where $a_j+a_0$ is one and earlier differences vanish. Recurse on the larger side of a varying bit and append one vector from the other side. If $a_0$ uses a pivot, replace the basis element at its last such pivot by $a_0$ and skip that index. In $a_j=a_0+(a_j+a_0)$ substitution for the removed element introduces only earlier pivots whenever needed. If no pivot is used by $a_0$ no replacement is needed. Thus after choosing nonpivot elements first, each retained pivot error $x$ must also satisfy $x+v$ in the ball with $v$ determined earlier. It is a nonzero codeword since the extra and basis points are distinct.

For fixed coefficients count only tuples satisfying the minimum-distance restriction on their difference span. At each retained pivot, discard prefixes with $|v|<\tau n$ and apply the intersection bound to the rest. All other basis choices cost at most $M_O$ each. The expected count surviving inclusion is at most
$$
 2^{-sl}2^{-\gamma mJ}\sum_O M_O^{l+1}
 =2^{m[(l+1)F-lH_t/r-\gamma J+\log_2(1+(2^{b-d}-1)\beta^{l+1})]+O_t(\log m)}.
$$
The inclusion bound follows factor by factor. Since $2^l\ge t$, the logarithm vanishes uniformly as $t$ grows. For bounded $N$, $(l+1)F-lH_t/r=FN/r+o(1)$ tends to zero. For $N$ above a sufficiently large fixed constant, $\gamma J>2F$. Thus every exponent is negative for sufficiently large $t$, and there are only constantly many coefficient patterns for fixed $t$. This finishes Claim 1.

## Verification

Analytic self-check only. I checked the inclusive radius and all binary centers against `IsListDecodable` and the dimension and quantifiers against `ListDecodingCapacityBinaryLinear.Statement`. I checked the invariant line for even $t$, ties, rounding, and the order of limits ($m$ first). No numerical or Lean certification is claimed.

## Dead ends

For fixed $C$ I tried Fourier positivity on feasible difference matrices. Requiring full rank makes the indicator vanish at zero, so a nonempty such set cannot have nonnegative Fourier transform by inversion. Allowing repetitions creates a large lower-rank contribution. In the scalar case the uniform-subspace expectation for independent witnesses at gap $\varepsilon$ has exponent $H_t-(t-1)(h_2(p)+\varepsilon)$ by the count and inclusion formula. Repeating one entry of an independent $(t-1)$-tuple gives an exponent larger by $\varepsilon+O(e^{-ct})$, a positive difference at $\varepsilon=c'/L$ for fixed $0<c'<h_2(p)$ and large $L$. Thus a lower bound at the independent scale for unrestricted counts cannot by itself certify distinctness. The second moment uses uniform inclusion probabilities unavailable for a specified kernel. Even a universal reciprocal-gap converse remains unresolved.

For the intersection bound, a shift can preserve all weights on a nonzero coset (swap 01 and 10 by adding 11). This is why the budget spends only half the logarithmic coset penalty.

## References

- Prior attempts read here were `2026-11-28-claude-opus-5-5-provenance-audit.md`, `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-linear-list-decoding.md`, `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-disjoint-checks-exact-counts.md`, `2026-12-06-gemini-4-neon-gv-reduction-barriers-ambient-list-size.md`, `2026-12-08-claude-opus-5-5-fixed-list-ensemble-barrier.md`. This addresses the all-centers question in the Gemini attempt for repeated fixed full-support blocks and goes beyond the December 8 expectation bound. See also `../explicit-list-decodable-binary/2026-12-03-codex-wave-explicit-list.md`, Claim 1, for fixed-inner capacity.
- I searched for arbitrary binary list-size converses, exact random linear list-decoding thresholds, fixed inner codes, entropy submodularity, and critical windows. I checked [Guruswami–Narayanan, abstract](https://arxiv.org/abs/1202.6086) on ordinary versus average radius, [Guruswami et al., Theorem 6.1](https://arxiv.org/pdf/2009.04553) on three-word thresholds, and [Resch–Yuan, abstract](https://arxiv.org/abs/2205.01513) on small lists.
- [Silas, v2, §1.1 and §1.4](https://arxiv.org/pdf/2609.06570) bounds the random linear threshold to exponentially small error in list size. [Yuan–Zhu, v3, §2.3 and §3](https://arxiv.org/html/2609.01070v3) supply the implied-type background and triangular counting method. The scalar formula here evaluates the large-list threshold including that error and locates the logarithmic dimension shift. I did not find this refinement or its repeated-block extension in the sources checked. No priority claim.
