---
problem: substitution-deletion-channel
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I obtain a limiting coefficient $0.0525\le\kappa<0.846$ for the high-noise loss in the high-deletion limit, with a convergent variational formula and error bounds. The two costs in the formula are the information revealed about a Gaussian bridge by moving sign changes, and the divergence from white noise of a random signal of local correlations. The latter cost is evaluated **after mixing** over input profiles.

## Approach

The two earlier attempts give the exponent. To identify the coefficient, I compare two independent surviving strings from the **same** input. Their distance can be bounded below by looking at how many plus signs enter and leave a sliding window. A separate compactness estimate, using the earlier shift argument on much shorter intervals, makes this work even for inputs with arbitrarily fine oscillations. For the reverse bound, sampling a local binary pattern on a grid reproduces both its correlations and the required density of changes. Randomizing the grid origin matters.

## Claims

Write $\rho=1-2p$, $c=1-H_2(p)$ and $L$ as in the problem. All intermediate information quantities use **nats**.

1. **[proved]** There is a constant $0<\kappa<\infty$ such that
$$
(\ln 2)(c-L(p))=\kappa\rho^{12/5}+o(\rho^{12/5}).
$$
In particular the relative deficit is asymptotic to $2\kappa\rho^{2/5}$.

2. **[proved]** The following optimizations over laws on finite-dimensional profiles determine the constant. For integers $T\ge2$, the values $V_T$ below satisfy
$$
V_T-10^6/T^2\ \le\ \kappa\ \le\ V_T+(40+30\ln T)/T .
\tag{1}
$$
The grids are chosen for simplicity of proof. I have no practical numerical evaluation of the limit.

3. **[proved]** Explicitly,
$$
0.0525=21/400\le\kappa\le 1/2+\tfrac14\sqrt{6/\pi}<0.846 .
$$

### Definition of $V_T$

Take
$$
B=T^2,\quad s=T^{-24},\quad J=B/s,\quad \delta=T^{-56}.
$$
Divide $[0,T]$ into cells $i$ of length $\delta$ with left endpoints $u_i$. A profile $P$ specifies in each cell a probability distribution of $J$ signs $A_0,\ldots,A_{J-1}$ with identical prefix and suffix laws of length $J-1$. Write
$$
r_{ij}=\mathbb E_P A_0 A_j,\qquad
\lambda_i=(1-r_{i1})/(2s).
$$
Use $r_{i0}=1$. On cell $i$, let $R_P(u,v)$ be linear in lag $v$ between the values $(1-j/J)r_{ij}$ at $v=js$, $0\le j<J$, with value zero at $B$.

For a random profile with law $\nu$, let
$$
\mathcal D(\nu)=D(\mathcal L(N+R_P)\Vert\mathcal L(N)),
$$
where $N$ is independent standard Gaussian noise in the span of these functions with the $L^2([0,T]\times[0,B])$ inner product. Adding independent noise coordinates does not change the divergence.

Let $Z_i$ be centered jointly Gaussian with covariance $\min(u_i,u_j)-u_i u_j/T$. Write $g_z$ for the signed indicator from 0 to $z$ (negative on $[z,0]$ if $z<0$). Define
$$
\mathcal A(P)=I(Z;N'+(2\sqrt{\delta\lambda_i}\,g_{Z_i})_i),
\qquad V_T=\frac1T\inf_\nu\left[\mathcal D(\nu)+\mathbb E_\nu\mathcal A(P)\right].
\tag{2}
$$
Here $N'$ denotes independent standard Gaussian coordinates in an orthonormal basis of the direct sum of copies of $L^2(\mathbb R)$. Equivalently take successively finer finite quantizations of $Z$ as explained below. The squared distance between signals at $z,z'$ is
$4\sum_i\delta\lambda_i|z_i-z'_i|$. All the randomness in (2) apart from the choice of prior comes from finite Gaussian vectors or their noisy observations. Finitely supported priors suffice for the infimum.

## Details

### Block model and scales

Put
$$
t=\rho^{2/5},\quad M=t^{-6},\quad m=t^{-4},\quad w=t^{-3},\quad F=TM.
$$
In particular $w=\sqrt M$, $w/m=t$, $\rho^2 Mw/m=1$ and $\rho^4 Mm=1$. Take $t\downarrow0$ at **fixed** $T$ throughout the proof of the two bounds.

Use a binary step function $x$ on $[0,F]$ as input. Sample it at a rate-one Poisson process $D$ on this interval, in order, producing a sign word $W$ of length $K$, and pass the signs through the BSC to get $Y$. The input $X$ is independent of the sampling. Put $c_e=c\ln 2$, and let $U_k$ denote uniform signs. The loss is
$$
G=Fc_e-I(X;Y)
=\mathbb E_K D(P_{Y|K}\Vert U_K)+I(D;Y\mid X,K).
\tag{3}
$$
This follows by conditioning the entropy on the visible length and then inserting the sampling locations. The loss is at least the sum of the marginal block losses for any partition, by revealing the separate lengths and applying entropy subadditivity.

Here are the two precise uses of the Poisson model.

- For every $t,T$, we can take a finite prior with
$G\le F(c_e-L\ln 2)+o_t(1)$. Indeed take $n$ equal intervals and survival $F/n$. The finite block maximum divided by $F$ bounds $L\ln 2$ from above by normalized monotonicity and subadditivity. Independent Poisson counts of mean $F/n$ couple to the Bernoulli counts with total error $O(F^2/n)$. At fixed $F$ the output and conditional output entropies converge uniformly in the prior by truncating lengths (uniform exponential moment and at most $k\ln 2$ sign entropy at length $k$), then using finite alphabet continuity. Choose $n$ large enough at each $t$.
- For any fixed finite number of concatenated blocks, the Poisson mutual information less the entropy of the **total** length, divided by total duration, is a lower bound on $L\ln 2$. Approximate the inputs by equal-grid step functions and then by Bernoulli survival as above. Grid rounding with vanishing expected length of disagreement changes the sampled word with vanishing probability. Equivalently for random real breakpoints, use the original random seed as input in both experiments, since its information equals that of the function it specifies. Concatenating independent copies in the Bernoulli model costs at most the entropy of one length per copy, by revealing the splits. Pass to the high-deletion limit first, then let the number of Poisson blocks grow. Total count entropy grows only logarithmically by comparison with a geometric law.

These arguments use the existence and monotonicity from Rahmati–Duman (13), also proved in [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md), Claim 1. For the converse we may suppose $G\le100T$ for small $t$. Indeed (1) in the low-bias proof there, with mean repetition $m+O(1)$ and group mean $M(1+o(1))$, gives after multiplication by $M\ln 2$ a bound tending to $1/4+5\ln 2+8$ on $M(c_e-L\ln 2)$.

### Gaussian comparisons used below

In the second term of (3) we can replace the BSC by independent unit Gaussian noise added to $\rho W$, at cost $O(F\rho^4)=o(1)$. This also works with extra side information about the sampling, or on concatenations with the error multiplied by the number of blocks. Replace one coordinate at a time conditioning on all the other observations and side information. For any sign of conditional mean $a$ the two scalar informations are $\rho^2(1-a^2)/2+O(\rho^4)$ uniformly. For the BSC expand binary entropy. For Gaussian noise use I–MMSE, since the posterior mean is $\tanh(\operatorname{arctanh} a+\sqrt\gamma Y)$ at SNR $\gamma$ and its mean square change from $a$ is at most $\gamma(1+\gamma)$ (constant signs are immediate).

For two Gaussian signal maps $f,h$ on the same random index $Q$, denote their squared distances by $d_f,d_h$. If
$$
d_f(a,b)\le d_h(a,b)+e(a)+e(b),\quad e\ge0,
$$
then the information for $f$ is at most that for $h$ plus $\mathbb E e/2$. For finite indices interpolate with independent observations at amplitudes $\sqrt v f,\sqrt{1-v}h$. Differentiation by conditional vector I–MMSE gives $\mathbb E(d_f-d_h)/4$ on two independent posterior draws, since half their mean squared distance is the posterior variance trace. Each draw has the original marginal on averaging. Integrate from 0 to 1. This proof also allows an extra uniform error $b$ in squared distance at cost $b/4$.

For precision about limits, Gaussian information of a square-integrable signal equals the limit of the **expected** information of the uniform prior on $l$ iid samples of that signal as $l\to\infty$. Indeed choose a uniform label independently of the list and observe its noisy signal. The information of the pair (list, label) equals the original information, and dropping the information of the list leaves exactly the expected list information. The lower limit follows by the strong law for empirical measures and lower semicontinuity of mutual information on each finite coordinate projection, followed by increasing projections. This proves the comparison for general signals by sampling. It also allows lower bounds from fixed lists before taking any channel limit. Information for a fixed finite list is continuous in its squared distances by the comparison in both directions.

For Gaussian shifts $U,V$ coupled in a ball of radius $b$, their output divergences from pure noise differ by at most $b\mathbb E\|U-V\|$. Indeed the log density ratio for either mixture is $b$-Lipschitz by the Gaussian density formula. Test each ratio against the other output using nonnegativity of relative entropy. We use this only in finite dimensions. In (2) this gives continuity in the prior for $\mathcal D$, and the distance comparison gives continuity for $\mathcal A$ since $\mathbb E|Z_i|\le\sqrt T$. The profile space is a compact polytope, proving the finite-prior assertion. Rounding and clipping $Z$ to $\widehat Z$ changes $\mathcal A$ by at most $2\sum_i\delta\lambda_i\mathbb E|Z_i-\widehat Z_i|$ by the comparison. The resulting finite signals span a finite space. Thus one can approximate (2) with ordinary finite grids and Gaussian integrals, with Gaussian tails controlled by first moments for rounding and the linear growth of log likelihood ratios for bounded signals.

### Why arbitrary near-optimal inputs have little fine oscillation

For a circular sign function of length $F$ let $d_x(h)$ be its fraction of disagreements with its translate by $h$. For $0<a\le1/8$ we will use
$$
\limsup_{t\downarrow0}\mathbb E\sup_{|h|\le am} d_X(h)
\le 10^6 a^{2/5}.
\tag{4}
$$
Also the expected fraction of disagreement between $W$ (as unit-length steps) and $X$ at the same positions tends to zero, padding or cutting at $F$. The circle is only a convention for averages.

First prove a bound $10^5 a^{2/5}$ for the padded survivor word. Set $r=a^{2/5}$. Partition into intervals of length $rM$ and use each full interior interval as the middle of a triple. The sum of the triple losses is at most $3G$ by coloring centers modulo three. Reveal the middle sampling locations and the sum $b$ of the two exterior counts. The offset of the fixed middle word is binomial $(b,1/2)$. Except with probability tending to zero $b\ge rM$ and the middle length is at most $2rM$.

Here is the shift test of [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md), Claim 1, in this model. For any integer $1\le h\le H=\lfloor\sqrt r w/4\rfloor$, two conditional samples can have offsets differing by $h$ with probability at least $1/2$, by matching the binomial with its translate (loss at most $h/\sqrt{b+1}$ by unimodality and the central binomial bound). If the middle word has at least $\rho^{-2}$ disagreements at any such lag on the overlap, choose that lag. The two BSC product laws on a match have squared Hellinger distance $1-\text{affinity}\ge1-e^{-1/2}$. The mean squared distance is at most twice the conditional information in nats by the triangle inequality through the mixture and $2(1-\text{affinity})\le D$. The revealed variables determine the length, so the residual conditional information averaged over them and $X$ is at most the triple loss. Thus the sum of bad-middle probabilities is at most $12G/(1-e^{-1/2})+o(1)$.

On good middles the disagreement count at all integer lags up to $am+1$ is at most $(1+(am+1)/H)\rho^{-2}$ by chaining. Real shifts interpolate the counts of adjacent integer shifts up to end effects. Divide by $F$ and sum. Bad middles cost at most $2rM$ each apart from a negligible Poisson tail, omitted ends cost at most $3r/T$ in expectation, and crossing boundaries or changing the total length by $O_{L^1}(w)$ costs $o(1)$. The good contribution has limsup at most $5a/r^{3/2}$. This proves the asserted survivor bound.

For fixed $a$ let $A$ be forward averaging over $am$ on the circle. Then $\mathbb E\|AW-AX\|_1/F=o(1)$ uniformly in the input. Indeed at deterministic interval endpoints the mean absolute count discrepancy is at most $\sqrt F$, and the signed Poisson sum on the interval has standard deviation $\sqrt{am}$. Replacing the sampled interval by the same ranks costs at most the two count discrepancies plus rounding, with wraparound or padding contributing $o(1)$ after normalization. Here $w/m\to0$. The survivor bound gives
$\limsup\mathbb E\|W-AX\|_1/F\le2\cdot10^5 a^{2/5}$, padding by signs. Thus $\mathbb E(1-\|AX\|_2^2/F)$ has limsup at most $4\cdot10^5 a^{2/5}$. This is also $\mathbb E\|X-A^*AX\|_1/F$ since $X$ is sign-valued. The same bound on $W-A^*AX$ up to $o(1)$ follows by backward averaging and the survivor bound for $W-A^*AW$. Letting $a\downarrow0$ gives the claimed $L^1$ agreement, and translation invariance transfers the survivor modulus to $X$, proving (4).

### Converse for the alignment cost

From each $x$ form a profile $P_t$ by choosing a uniform starting position in each physical cell $[u_i M,(u_i+\delta)M)$ and reading $J$ signs spaced $sm$ apart, wrapping within the cell. Only the word laws are used. This gives consistent prefix and suffix marginals. Pass to a subsequence with profile laws converging weakly to $\nu$.

Conditional on $X,K$, draw two independent sets of locations, with counts $C_j(y)$ up to $y$, $j=1,2$. Put
$$
Z_{ji}^{(t)}=(C_j(u_i M)-K u_i/T)/w .
$$
These vectors converge jointly to independent copies of $Z$, independently of the profile, by the multinomial CLT given $K$ with $K/F\to1$. We prove the distance estimate
$$
4\rho^2 d_{\rm Ham}(W_1,W_2)
\ge 4\sum_i\delta\lambda_i(P_t)|Z_{1i}^{(t)}-Z_{2i}^{(t)}|
-e_1-e_2-o_{L^1}(1),
\qquad \mathbb E e_j\le 4T\sqrt\delta/s .
\tag{5}
$$
Here each $e_j$ depends only on its own sample and the input and length, which avoids paying a factor proportional to the number of sampled pairs.

Let $f=(1+x)/2$, $l=sm$, and let $H_j(y)$ count plus signs up to rank $y$ with fractional interpolation. Work on $0\le y\le F-l$, extending the word by minus signs if needed. Write $C_j^+(y)$ for the sampled plus count up to physical time $y$. Then
$$
H_j(y)=C_j^+(y)+(y-C_j(y))f(y)+E_j(y),\qquad
\mathbb E\int_0^F |E_j(y)|\,dy=o(Fw).
\tag{6}
$$
To see this, restrict first to $|C_j(y)-y|\le Aw$ and $|C_j(y\pm 4Aw)-(y\pm4Aw)|\le Aw$ away from the ends. The correction uses only samples in $[y-4Aw,y+4Aw]$. Its error is at most the number there with a different sign from $x(y)$, plus one. Averaging over $y$ and the Poisson sample gives $o(Fw)$ for fixed $A$ by (4) since $w=o(m)$. On the complement use $|E_j|\le |C_j(y)-y|+1$, the second moment bound $F$, Chebyshev and Cauchy–Schwarz, then let $A\to\infty$. End regions have vanishing relative length. This argument needs only the marginal Poisson law of each draw.

Take increments of (6) over $[y,y+l]$. The centered sampled plus count on that interval and the centered total count have mean absolute value at most $\sqrt l=o(w)$. Consequently the increment is
$$
\int_y^{y+l} f(v)\,dv+(y-C_j(y))(f(y+l)-f(y))
$$
up to integrated expected absolute error $o(Fw)$. Subtract the two increments and integrate their absolute difference. This is at most $l$ times the Hamming distance, since each differing rank contributes for at most length $l$. In the count difference the common linear term $Ky/F$ cancels. Replacing $(C_j(y)-Ky/F)/w$ by its cell-left value costs at most $\sqrt\delta$ in mean absolute value pointwise, by conditional binomial variance averaged over $K$. Take $e_j$ equal to $4/(sM)$ times the integral of that absolute replacement error. Within-cell wraparound affects only length $l$ per cell, negligible at fixed grid by bounded second moments of the left values. The cell average of $|f(y+l)-f(y)|$ with wrapping is $s\lambda_i$. Multiplication by $4\rho^2/l$, using $\rho^2 w/l=1/(sM)$, proves (5).

Replace the channel by Gaussian observations as above. Apply the finite-list lower bound conditional on $X,K$ with any fixed number of samples, using (5) for every pair. The maximum of the $o_{L^1}(1)$ remainders still tends to zero in mean for fixed list size. Gaussian comparison and the joint CLT give a lower bound by the expected list information for (2) minus $2T\sqrt\delta/s$. List information is bounded by the log list size. Let the size tend to infinity to obtain
$$
\liminf I(D;Y\mid X,K)\ge \mathbb E_\nu\mathcal A(P)-2T\sqrt\delta/s .
\tag{7}
$$

### Converse for the output cost

For a bounded piecewise continuous test $b$ on the time-lag rectangle, extended by zero, use
$$
Q_b=\rho^2\sum_{1\le j<k\le K} b(j/M,(k-j)/m)Y_jY_k .
\tag{8}
$$
Only piecewise polynomial tests on rectangles are needed. Under uniform signs these statistics converge jointly to centered Gaussian observations with covariance $\langle b,b'\rangle$. Under the actual law, conditionally on $W$, the same limit for the centered statistics holds uniformly for $K/F\to1$, and the shifts are
$$
\rho^4\sum_{j<k} b(j/M,(k-j)/m)W_jW_k.
\tag{9}
$$

Here are details. Write the observations as independent centered bounded variables plus their means $\rho W_j$. The linear part has variance $O(\rho^6 M m^2)=o(1)$ with constants depending on the fixed tests and $T$. For the quadratic part replace each centered variable by a Gaussian of the same variance. Taylor expanding the characteristic function through second order costs $O((\rho^4 m)^{3/2})$ per replacement by the fourth moment bound for the independent linear combination multiplying that variable (expand the fourth power, keeping only pairs and fourth powers). The total tends to zero. The Gaussian quadratic form has zero trace, operator norm $O(\rho^2 m)=o(1)$ by row sums, and variance tending to $\|b\|_2^2$ by Riemann sums and $\rho^4 M m=1$. Diagonalizing and applying the independent-sum CLT proves the assertion for each linear combination, including the zero-variance case by the variance bound.

Take the normalized rectangle indicators for the cells and lag bins $[js,(j+1)s]$. In (9) one may replace $W$ by $X$ on unit intervals, with expected error $o(1)$ by the agreement proved after (4), bounded row sums after normalization, and $\mathbb E|K-F|=O(w)$. Passing from the sum with step signs to the corresponding double integral moves the test boundaries by at most $2/m$ in lag and $1/M$ in time. Equivalently the shifts are the coordinates of the step function $S_t$ of bin averages of
$$
\frac1{\delta M}\int_{\text{cell }i} x(y)x(y+vm)\,dy
$$
with the same within-cell wrap convention. Wrap effects vanish since $Bm/(\delta M)\to0$. Extract a further joint weak limit $(P,S)$ of $(P_t,S_t)$. By data processing on $(K,Y)$ and lower semicontinuity of divergence, the first term of (3) has liminf at least the divergence of $N+S$ from $N$ in the step space. The conditional characteristic function argument makes the limiting noise independent of the shift.

Multiply the signal by $1-v/B$ at no increase in divergence. Indeed this linear contraction $H$ into the space of piecewise linear functions is implemented by adding independent Gaussian noise of covariance $I-HH^*$ after applying $H$. For comparing $HS$ to $R_P$, the expected absolute difference integrated over the rectangle is bounded by
$$
TB(2\cdot10^6 s^{2/5}+2s/B).
$$
In fact, each bin average differs from either untapered endpoint correlation, averaged with cell weights, by at most twice the supremum of the disagreement fraction for shifts at most $sm$, up to vanishing cell-edge errors. This uses translation in the integral, then (4). Linear interpolation and tapering add at most $2s/B$ (at $B$ the endpoint weight is zero). Both functions are bounded by one. The Gaussian divergence comparison with radius $\sqrt{TB}$ and $|a-b|^2\le2|a-b|$ thus gives
$$
\liminf \mathbb E_K D(P_{Y|K}\Vert U_K)
\ge \mathcal D(\nu)-TB\sqrt{4\cdot10^6s^{2/5}+4s/B}.
\tag{10}
$$
Choose subsequences along the lower limit of $M(c_e-L\ln 2)$. Combining (7) and (10), dividing by $T$, gives the left side of (1) for that lower limit, since $2\sqrt\delta/s=2T^{-4}$ and $B s^{1/5}=T^{-14/5}$.

### Constructing inputs from profiles

Fix any finite prior $\nu$. Independently in each length-$F$ block draw a profile. In cell $i$ make a stationary process in units of $m$ by tiling the line with independent words of law $P_i$, each sign occupying length $s$. Multiply each word by its own independent fair sign and randomize the origin uniformly over one word length $B$. Its correlation at lag $v$ is precisely $R_P(u,v)$ and is zero beyond $B$. At grid lag $js$ this is the probability $1-j/J$ of staying in a word times $r_{ij}$, and for intermediate lags the random phase interpolates. Its mean number of changes per unit length is
$$
\lambda'_i=(1-1/J)\lambda_i+1/(2B).
$$
For independence restart this process on successive chunks of length $D_0 m$ in each cell, cutting the last chunk at the cell end. Here $D_0>B$ is fixed until after the channel limit. All chunks are independent given the profile. The resulting input has finitely many jumps almost surely. If $n_i$ is the number of internal jumps in cell $i$ (assign any cell-boundary jumps to the right), then
$$
\frac mM n_i\le \delta(\lambda_i+1/(2B)+1/D_0)+o_{L^1}(1)
\tag{11}
$$
in the sense of a vanishing positive excess. This follows by averaging independent bounded chunk counts with at most one extra jump at each restart. The total count times $m/M$ is bounded for fixed grids.

### Attaining the output cost

Use convexity to bound the output divergence on a concatenation by the sum of single-block divergences conditioned on their lengths, since the blocks are independent and their splits can be revealed. In one block use the identity
$$
\mathbb E_K D(P_{Y|K}\Vert U_K)
=\mathbb E_{P,K}D(P_{Y|P,K}\Vert U_K)-I(P;Y,K).
\tag{12}
$$
For the first term we can further condition on the Poisson locations, independent of the profile. Given them and the profile the chunks separate.

For a chunk with $k$ sample points, let $a_{jl}$ denote the conditional correlation of signs there given the locations and profile. Its output density relative to uniform signs is the average of $\prod_j(1+\rho W_j Y_j)$ over the input. Subtract one and denote the result by $U$. Linear and all odd terms vanish by symmetry. Orthogonality gives
$$
\mathbb E_0 U^2=\rho^4\sum_{j<l}a_{jl}^2+O((k\rho^2)^3)
$$
for $k\rho^2\le1$, by summing the squared higher coefficients. Also $\|U\|_4=O(k\rho^2)$ under uniform signs. For a fixed word averaged with its negative the density is
$(1-\rho^2)^{k/2}\cosh(\operatorname{arctanh}(\rho)\sum W_jY_j)$.
Use $\cosh z-1\le z^2 e^{|z|}$, Cauchy–Schwarz, and the subgaussian bound $\mathbb E_0 e^{a\sum W_jY_j}\le e^{ka^2/2}$ (also giving the sixteenth moment $O(k^8)$), then average. Expanding $(1+U)\ln(1+U)$ with absolute remainder bounded by a constant times $|U|^3$ on $U\ge-1$ yields divergence
$\rho^4\sum_{j<l}a_{jl}^2/2+O((k\rho^2)^3)$.
Counts above $2D_0m$ contribute negligibly by Poisson tails and the bound $k\ln 2$, and the total remainder is $O((M/m)(m\rho^2)^3)=o(1)$. Integrating pairs of locations gives at most $\mathbb E\|R_P\|_2^2/2$ for the leading sum, using unit Poisson intensity, ordered pairs with first position smaller, and dropping chunk end restrictions.

For the second term in (12) use (8) in an orthonormal basis spanning $R_P$. The conditional shifts (9) converge in probability given the profile to the projections of
$$
(1-v/D_0)R_P(u,v).
$$
For detail, replace $b(j/M,(k-j)/m)$ by the test evaluated at the two physical sample positions with the same scaling. The maximum rank displacement is $O_{\Pr}(w)$ by the Poisson martingale maximal inequality. Since $w=o(m)$, only vanishing relative strips at test boundaries matter, with $O(Mm)$ pairs overall in the enlarged lag range with high probability. This also follows by counting integer ranks on the displacement event. For the physical sum, conditional on $x$ the variance after scaling is $O(\rho^8(Mm+Mm^2))=o(1)$ by expanding pairs, since disjoint Poisson tuples cancel and only one or two shared points remain. Its mean is the double integral with factor $\rho^4$. Changing one chunk changes this integral by $O(m/M)$, giving vanishing variance given the profile by independent replacements. Its expectation retains correlations only inside a chunk. For lag $v$ the fraction of such starts tends to $1-v/D_0$ within each cell, giving the stated shift. Thus lower semicontinuity bounds the liminf of $I(P;Y,K)$ below by the information in this projected Gaussian observation. As $D_0\to\infty$ this tends to $I(P;N+R_P)$ by finite-list continuity (or the distance comparison for the given prior). Subtracting from the energy bound gives exactly $\mathcal D(\nu)$ by the Gaussian divergence chain rule. This subtraction allows arbitrary mixing of profiles.

### Attaining the alignment cost without giving away the exact lengths

Use $n$ independent blocks. In the second term of (3) for the concatenation, the total length is visible. Reveal the cumulative counts at block ends rounded **down** to multiples of $h=\lfloor\eta w\rfloor$, $\eta=s/T$, for small enough $t$. The entropy charge per block is at most
$$
\ln[2e(4+2\sqrt T/\eta)] .
\tag{13}
$$
Indeed the successive rounded increments in units of $h$, minus $\lfloor F/h\rfloor$, have mean absolute value at most $2+\sqrt F/h$. Encode the sign and compare the magnitude with a geometric law of the same mean. The increments recover the rounded sequence.

Condition on the inputs, rounded sequence and exact total length. One may also condition on the profiles, which carry no further sampling information given the inputs and count data. Replace the BSC by Gaussian noise with error $o(n)$ uniform in $n$ as $t\downarrow0$. A sample of the locations determines, within each block of count $k$, the vector $Z^{(t)}$ of centered cell-left counts used in (5). Couple it to a Gaussian bridge vector $Z$ so that
$$
\mathbb E\max_i |Z_i^{(t)}-Z_i|=o(1)
$$
per block **on averaging over counts**. In fact, conditional on all block counts, use independent couplings in each block, with Gaussian marginal independent of the counts. For any deterministic sequence $k/F\to1$, multinomial convergence and bounded second moments give such couplings by weak convergence with first moments (or couple on a fine finite partition of a large cube, then bound tails). The conditional first moments are $O_T(1+\sqrt{k/F})$ with fixed grid, so averaging over Poisson counts is valid. Thus even conditional on the rounded data and total, the auxiliary bridges have independent standard bridge laws. Adding the coupled variables to the signal index does not change its information.

For any two such joint draws, the Hamming distance of the entire surviving words is at most the sum over all input jumps of the absolute differences of their cumulative sample ranks. Indeed each output disagreement crosses at least one displaced boundary. This works with repeated ranks, empty blocks and boundary jumps. At a jump in cell $i$ of a block, the rank difference divided by $w$ is bounded by
$$
|Z_i-\widetilde Z_i|+\eta+E(y)+\widetilde E(y)
$$
where tildes denote the second draw. The rank is the interpolation of the block's two endpoint counts plus the centered count at the jump. The endpoint differences are at most $h$ by rounding. Take $E(y)$ to be the absolute difference between that block's centered count at physical position $y$, divided by $w$, and $Z_i$. Its expectation conditional on input and profile but averaged over the count data is at most $\sqrt\delta+o(1)$ by the variance bound in (5) and the coupling. The location of the jump depends only on the input.

Multiply the rank bound by $4\rho^2 w=4m/M$ to compare squared distances. The reference experiment has independent bridges per block as in (2), with intensities $(m/M)n_i$. By Gaussian comparison the excess information per block, averaged over all data, is at most
$$
(\eta+2\sqrt\delta+o(1))\,\mathbb E\sum_i (m/M)n_i .
$$
Here the $\eta$ term is a uniform pair error, and the other two terms are separate errors for the two draws. This uses no independence of the **actual** block counts after conditioning on the rounded sequence. Applying (11) and the comparison once more, the reference information per block is at most
$$
\mathbb E_\nu\mathcal A(P)+
2T\sqrt T\left(1/(2B)+1/D_0\right)+o(1).
$$
Indeed the positive excess of each weight multiplies $4|Z_i-\widetilde Z_i|\le4(|Z_i|+|\widetilde Z_i|)$. All errors per block are uniform in $n$.

First let $n\to\infty$ for the concatenation argument following (3). Then let $t\downarrow0$, then $D_0\to\infty$. Adding the output and alignment bounds and dividing by $T$ gives
$$
\limsup M(c_e-L\ln 2)
\le \frac{\mathcal D(\nu)+\mathbb E_\nu\mathcal A(P)}T
+\frac{\ln[2e(4+2\sqrt T/\eta)]}{T}
+(\eta+2\sqrt\delta)(1/s+1/(2B))+\sqrt T/B .
$$
The three errors sum to at most $(40+30\ln T)/T$ by substitution. Taking the infimum gives the right side of (1) for the upper limit. The bounds squeeze the upper and lower limits together as $T\to\infty$. Positivity follows either from the matching order in Claim 1 of the December 12 scheduled attempt or directly from the next bounds. This completes Claims 1 and 2.

### Explicit bounds without optimizing the prior

Use even $T$, so unit intervals and their quarters are unions of cells. We first lower bound the bridge information. Condition on its values at all integer times, which can only lower the information because those values are part of the index. The remaining fluctuations on successive unit intervals are independent unit bridges, as follows by subtracting the linear interpolation and computing Gaussian covariances. Observations in distinct intervals now separate. In one interval retain only its middle half. Let $b=\sum_{i\text{ in middle}}\delta\lambda_i$. If $b\ge1/3$, reduce the weights proportionally to have sum $1/3$, which decreases information by Gaussian comparison.

For any input to a Gaussian shift channel with squared signal distance $d$ between independent draws, its information is at least $1-\mathbb E e^{-d/8}$. Indeed the affinity of two conditional laws is $e^{-d/8}$ by Gaussian integration. Its average is the squared norm of the mean square-root density, at least the square of the average affinity with the output mixture by Cauchy–Schwarz. This last square is at least $e^{-I}$ by Jensen applied to the log likelihood ratios. Use $1-e^{-I}\le I$. This proof applies in finite dimensions and passes to increasing projections by bounded convergence.

Here $d/8$ after reduction is a weighted average of $|Z_i-\widetilde Z_i|/6$ with weights summing to one, for independent conditional draws. Each difference has variance at least $3/8$ in the middle half. By convexity of the exponential and monotonicity under scaling the absolute Gaussian, the information is therefore at least
$$
1-\mathbb E e^{-|G_0|/6}
\ge \frac16\sqrt{3/(4\pi)}-\frac1{192}>\frac3{40},
\qquad G_0\sim N(0,3/8).
$$
We used $e^{-x}\le1-x+x^2/2$ for $x\ge0$. If $f$ is the probability of $b\ge1/3$ for a uniform interval and the random profile, the alignment cost divided by $T$ is at least $3f/40$.

By a union bound on sign changes and prefix-suffix consistency,
$r_{ij}\ge1-2\lambda_i js$. Even after taper and interpolation,
$R_P(u,v)\ge1-(2\lambda_i+1/B)v$.
Put $a=(4/3+1/B)^{-1}$ and $g(v)=(1-v/a)_+$. On an interval with $b<1/3$, averaging over its middle half gives at least $g(v)$ on $[0,a]$. In the other intervals individual correlations may be negative. Crucially, **their projection on $g$ is nonnegative** in every cell. Indeed for the stationary sign process $S$ constructed from the word law above, before chunk cuts,
$$
\int_0^a g(v)R_P(u,v)\,dv
=\frac1{2a}\mathbb E\left(\int_0^a S(z)\,dz\right)^2\ge0 .
$$
Test the Gaussian mixture along the function $g$ restricted in time to all middle halves. Divergence from standard Gaussian is at least half the squared mean along a unit direction, by comparison with the mean-shifted Gaussian. The test has squared norm $Ta/6$ and mean inner product at least $(1-f)Ta/6$. Consequently
$$
V_T\ge\min_{0\le f\le1}\left[3f/40+a(1-f)^2/12\right].
$$
In the limit $a\to3/4$, the minimum occurs at $f=2/5$ and equals $21/400$.

For the upper bound take the same deterministic profile everywhere. Its word law is a segment of independent fair signs repeated $2/s$ times each, with uniform discrete phase. Thus $\lambda_i=1/4$ and $0\le R_P(u,v)\le(1-v/2)_+$, giving $\mathcal D/T\le1/3$. To bound the bridge cost, give an extra independent-noise observation $x\sqrt\delta Z_i+N_i$ at every interior grid point, with $x>0$. Set $n=T/\delta$. The bridge precision on the $n-1$ interior coordinates is $L_n/\delta$, where $L_n$ has diagonal 2 and adjacent entries $-1$ (multiply by the covariance to check). For $\cosh\theta=1+x^2\delta^2/2$, the added observation costs
$$
\frac12\ln\frac{\det(L_n+x^2\delta^2 I)}{\det L_n}
=\frac12\ln\frac{\sinh(n\theta)}{n\sinh\theta}\le Tx/2 .
$$
The tridiagonal determinant satisfies the two-term recursion with coefficients $2\cosh\theta,-1$ and initial values $1,2\cosh\theta$. The ratio is an average of $n$ exponentials bounded by $e^{n\theta}$, and $\theta\le x\delta$. The posterior variance at site $i$ is
$$
\delta\frac{\sinh(i\theta)\sinh((n-i)\theta)}
{\sinh\theta\sinh(n\theta)}
\le\frac{\delta}{2\sinh\theta}\le\frac1{2x}
$$
by the diagonal cofactor formula and $2\sinh u\sinh v\le\sinh(u+v)$ for positive $u,v$.

The remaining information is at most one quarter of the expected squared signal distance on independent posterior draws, by comparison with noise shifted by the conditional mean signal. Their pointwise difference in bridge values has mean absolute value at most $\sqrt{2/(\pi x)}$. Hence
$$
V_T\le1/3+x/2+\tfrac14\sqrt{2/(\pi x)}.
$$
Take $x=1/3$ and let even $T\to\infty$. This proves Claim 3 independently of any numerical optimization.

## Verification

Run `python3 -B attempts/substitution-deletion-channel/code/high_noise_checks.py` from the repository root. The [checker](code/high_noise_checks.py) uses integer and rational arithmetic. It tests the sliding-window and displaced-boundary inequalities on 403,804 trace pairs, phase averaging in 13,044 cases, 16 density second moments, the scalar simplifications in (1) for $2\le T\le1000$, and the rational bounds used in Claim 3. These finite checks do not establish the probabilistic limits or evaluate $\kappa$. This is an unrefereed analytic argument. The problem has `lean_status: pending` and there is no paired frozen Lean statement at the base revision.

## Dead ends

Degrading the BSC compares unnormalized rates, but in (3) it reduces both losses as well as the benchmark. I could not order $L(p)/c$ at general crossovers. The previous uniform finite approximations still apply to interior $L(p)$. The present result determines a second term at the endpoint and leaves a simpler interior characterization open.

Two shortcuts to the coefficient fail. Estimating the distance between independent traces by matching each sampled sign to the input at the same rank produces an error on the very scale of the desired distance. Window **counts** instead have fluctuations of order $\sqrt m=o(w)$, allowing (6) to see the flux at both ends. And using only a fixed-phase repetition pattern to reproduce an averaged correlation can overcharge the divergence. At lag half a repetition length, the conditional correlation of fair repeated signs is either zero or one according to position. Its mean square is $1/2$ whereas the square of its mean is $1/4$. Restarting an independently randomized phase on long chunks resolves this issue.

## References

I read both prior attempts, `2026-12-12-codex-new-r1-d.md` and `2026-12-12-codex-scheduled.md`, including the latter's finite checker. The former proves existence, effective approximation and the achievable endpoint order. The latter proves the matching converse but explicitly leaves coefficient convergence open. I searched for “deletion substitution channel capacity high noise high deletion BSC limit”, “synchronization binary deletion channel high substitution probability asymptotic capacity low SNR repetition Brownian motion” and Gaussian information comparisons for expanding signal constellations. I did not find the coefficient formula or its convergence proof in the following sources. This is a limited novelty check.

- M. Rahmati and T. M. Duman, [Upper Bounds on the Capacity of Deletion Channels Using Channel Fragmentation](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf), IEEE Trans. Inf. Theory, Sec. III-C, (13). Their normalized monotonicity is in deletion probability at fixed conditional crossover.
- A. Aghajan and T. M. Duman, [Lower Bounds on Deletion Channel Capacity in the High-Deletion Regime via Channel Composition](https://arxiv.org/pdf/2611.36585), November 2026 preprint, Corollary 8, (13) and its proof. The all-deletion lower bound divided by survival tends to $-0.4043$ bits at this endpoint. The earlier attempts already improve it there.
- D. Guo, S. Shamai (Shitz) and S. Verdú, [Mutual Information and Minimum Mean-Square Error in Gaussian Channels](https://arxiv.org/pdf/cs/0412108), Theorems 1 and 2. The interpolation used here is a consequence of their scalar and vector identities.
