---
problem: poisson-channel-isi-bandwidth
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

At every finite peak the stationary maximizing input is unique and mixing, even for equal taps. I obtain the high-peak constant and the unique limiting input law for any finite number of nonnegative taps, including mixed-phase filters and a proportional mean constraint. This proves the two extensions conjectured in the [two-tap note](../../paper/poisson-isi-high-peak-constant/main.tex) and gives a strict asymptotic penalty for i.i.d. signaling. Two filters with identical frequency-response magnitude have provably different constants.

## Approach

At finite peak, spend a bounded amount of information to restart an optimal process. Randomizing the restart location forces two measures on the output past and future to be mutually absolutely continuous. This makes the output mixing. Deconvolution still has a nullspace, but a mixing process cannot provide a phase reference for an invisible sinusoid, and optimality leaves no room to add an independent one.

At high peak, pass to a limit in the **entropy of the square root of the noisy output**. This allows arbitrary peak-dependent, possibly atomic input laws. Only after taking this limit do we need an inverse filter. We can now reverse time separately for each real polynomial factor.

Use nats. Write $p(z)=\sum_{j=0}^L p_j z^j$ with $L\ge1$, $p_j\ge0$, $p_0p_L>0$, $b=p(1)$. Set $U_t=X_t/A$, $S_t=\sum_j p_j U_{t-j}$, $\mu_t=\lambda_0+AS_t$, and $P=qA$ for fixed $0<q\le1$ ($q=1$ includes peak alone). Use the stated independent Poisson observations, zero prehistory for blocks and two-sided processes for stationary laws. Write $\bar H,\bar h$ for discrete and differential entropy rates. Singular finite-dimensional laws have differential entropy $-\infty$. All weak process limits below mean convergence of every fixed window.

## Claims

1. **[proved]** For each $A>0$ and $\lambda_0\ge0$ there is exactly one stationary input attaining $C$. It is mixing, its output is absolutely regular, and zero belongs to its marginal support. If the mean constraint is slack, one belongs to the support of $U_0$ too. Capacity is strictly decreasing in dark current. There are converging finite-window enclosures for expectations of continuous functions of any fixed input window. For rational channel parameters and cap, polynomial moments with rational coefficients are computable to arbitrary prescribed precision.
2. **[proved]** Put
   $$
   M(p)=\exp\int_0^{2\pi}\log|p(e^{i\theta})|\,\frac{d\theta}{2\pi},
   \qquad
   F(U)=\bar h(U)-\tfrac12\mathbb E\log S_0
   $$
   on stationary $[0,1]$ processes of finite differential entropy rate, with $F=-\infty$ otherwise. Then
   $$
   C=\tfrac12\log A-\tfrac12\log(2\pi e)+\log M(p)+
   \max_{\mathbb E U_0\le q} F(U)+o(1).
   $$
   The expansion holds with **both** optimizations restricted to i.i.d. inputs as well.
3. **[proved]** For $x=(x_1,\ldots,x_L)$ oldest first, $x'=(x_2,\ldots,x_L,y)$, set $s=p_0y+\sum_{j=1}^Lp_j x_{L+1-j}$. Let $\rho_\nu$ be the spectral radius on continuous functions of
   $$
   T_\nu f(x)=\int_0^1 e^{-\nu y}s^{-1/2} f(x')\,dy .
   $$
   The maximum over all stationary inputs under the mean cap is $\min_{\nu\ge0}(\log\rho_\nu+\nu q)$. Its unique maximizing process is the stationary order-$L$ chain given below. Every sequence of stationary inputs within $o(1)$ of capacity converges after normalization to this chain. Restricting to stationary hidden Markov models with a fixed finite state count and conditionally independent state emissions incurs a strictly positive liminf loss, even with peak-dependent parameters. In particular the two i.i.d. and unrestricted constants differ strictly.
4. **[proved]** With peak alone the limiting advantage of taps $(4,4,1)$ over $(2,5,2)$ lies strictly between $0.001910$ and $0.002343$ nats per use. Both have the same $|p(e^{i\theta})|$ at every frequency. The bounds use a finite integer certificate.

## Details

### 1. Finite peak

**Stationary reduction.** Write $B=L H_{\max}$, where $H_{\max}$ is geometric entropy at mean $\lambda_0+Ab$, an upper bound per output. For stationary inputs the information rate is
$$
R=\bar H(Y)-\mathbb E H(\mathrm{Pois}(\mu_0)).
$$
Indeed include the preceding $L$ inputs for conditional independence, or discard the first $L$ outputs at cost at most $B$. Resetting the prehistory also leaves the remaining outputs unchanged. Stationary feasible laws are compact. Block output entropies are continuous by the product envelope $\prod_i(\lambda_0+Ab)^{y_i}/y_i!$, whose square root is summable and controls entropy tails. Thus $R$ is upper semicontinuous by subadditivity.

The maximum is the limit in the question. Stationary restrictions give the lower bound. Conversely concatenate independent copies of a feasible length-$n$ law and randomize the origin uniformly modulo $n$. The internal outputs after the first $L$ per block give independent experiments conditional on the origin, whose entropy costs at most $\log n$ over the whole transmission. Thus the stationary maximum is at least the block information minus $B$, divided by $n$. This also applies to a block with stationary prehistory. This extends [the small-peak attempt](2026-12-12-codex-new-r1-d.md), Claim 1. Capacity is positive by using independent nonconstant binary symbols spaced $L+1$ slots apart with sufficiently small duty cycle.

For any stationary optimizer this gives
$$
0\le H(Y_1^n)-n\bar H(Y)\le B.
\tag{1}
$$
In particular the mutual information across any cut is at most $B$, by conditioning the right block on the entire past and taking limits.

**Reverse divergence across a gap.** Divide a block into $N$ cells of length $m+L$. Independently cut at each internal cell boundary with probability $u$. In each resulting run draw an independent restriction of the optimizer. This preserves the mean. Conditional on the flags, discarding the initial $L$ outputs per run gives information at least the total length times $C$ minus $B$ per run, by (1). The unconditional information adds the information carried by the flags, since the flags affect the output only through the inputs.

Independence of the flags and the conditional entropy bound by a sum show that their information is at least the sum of their individual informations from any respective local observations. Use the final $m$ outputs in the cells immediately left and right of each boundary. Their law is $J_m$, the true stationary pair of blocks separated by $L$ omitted slots, if uncut, and $Q_m$, the product of its marginals, if cut. These laws hold regardless of the other flags. By the capacity limit, dividing by $N-1$ and sending $N$ to infinity gives
$$
u D(Q_m\Vert (1-u)J_m+u Q_m)\le uB
$$
after dropping the uncut contribution. Divide by $u$ and let $u\downarrow0$. By lower semicontinuity and increasing windows,
$$
D(P_{Y_{\le0}}\otimes P_{Y_{\ge L+1}}\Vert P_{Y_{\le0},Y_{\ge L+1}})\le B .
\tag{2}
$$
The opposite divergence is bounded by (1). This is a cut version of the rare insertions in [the trapdoor attempt](../trapdoor-channel-capacity/2026-12-14-codex-scheduled.md).

**Mixing and output uniqueness.** Let $\mathcal T$ be the completed future tail of $Y$. Each finite partition in $\mathcal T$ has information at most $B$ with $Y_{\le k}$ for every $k$, hence entropy at most $B$ by sending $k\to\infty$. Thus the tail is purely atomic modulo null sets (a nonatomic part could be divided into arbitrarily many equal pieces). The shift permutes its positive atoms, each in a finite cycle by equal mass. Each atom is therefore measurable also in the past. Indeed approximate it by a cylinder and shift the cylinder arbitrarily far into the past by a multiple of its period. A nontrivial atom would contradict (2), since the past and future versions must agree under the joint law but disagree with positive probability under the product.

Hence the tail is trivial. For absolute regularity, take the joint density of past and future relative to their product, available by (1). Its conditional expectations under the product given the past and $Y_{\ge k}$ converge to one in $L^1$. This follows first on sums of products of bounded past and future functions by reverse martingale convergence, then by $L^1$ approximation. These conditional expectations are the densities for the separated halves, so total variation from independence tends to zero. In particular $Y$ is mixing. A half-half mixture of two optimizers is optimal by concavity, and its output is ergodic by what we just proved. Extremality of ergodic measures gives output uniqueness.

**Strict degradation.** We need strictness at the level of rates. Start with an optimizer, with clean counts $V$, and either add independent positive-mean Poisson noise to each count, or independently thin with retention in $(0,1)$, optionally followed by Poisson addition. The information rate drops strictly.

To see this take $m$ so large that $d=mC-2B>0$. In a long string replace successive disjoint $m$-blocks by degraded versions. At each replacement let $W$ be the current observations off that block. The information between the clean block and $W$ is at most $2B$. Indeed the left side costs at most $B$ by (1), and the right side given the left costs at most its information with the left and block together, again at most $B$. Degrading either side only decreases the joint bound by data processing. Given the input path the block and $W$ are independent, so the conditional information from the clean block about the path is at least $d$ on average.

For any prior on the compact box of $m$ means, the clean information and its loss are continuous by the same factorial bounds. Positive information implies strictly positive loss. Equality in data processing would make the posterior given the clean vector agree with that given any reachable degraded vector almost surely. Under thinning, zero is reachable from every vector (also with subsequent Poisson addition). Under addition alone, any two vectors have a common reachable upper vector. Thus equality would make all positive-probability clean posteriors identical. Compactness now gives a positive minimum loss for clean information at least $d/2$. Conditional on $W$, this range occurs with probability at least $d/(2mH_{\max})$ by the average bound. Each replacement therefore costs a fixed positive amount by the chain rule. Divide by length and send the number of blocks to infinity.

At a higher dark current an optimizer used at the lower current would achieve at least the higher capacity. If the capacities were equal it would be optimal at the lower current too, contradicting strict degradation. Likewise if $U$ were bounded away from zero, subtracting a small positive constant would yield a feasible cleaner experiment, necessarily also optimal, with the old one obtained by Poisson addition. If the mean cap is slack and the essential supremum is below one, scale up by a factor $a>1$ close to one. Thinning with retention $1/a$ and restoring the lost dark current gives the same contradiction.

**Input uniqueness, including unit roots.** The joint count generating functions are Laplace transforms of the finite mean vectors on an open box, so they identify the process law of $S$. Also $S$ is mixing. For separated windows products of the Laplace tests factor in the limit by mixing of $Y$ and conditional independence. Compactness and uniqueness of Laplace transforms give weak convergence to independence, which extends to measurable events by approximating each test in $L^1$ of its fixed marginal by continuous functions, then by cylinder approximation.

For any lift $U$ of this law define $W_t=\mathbb E[U_t\mid S_{\mathbb Z}]$ equivariantly. It too is feasible, filters to $S$ and is optimal. Any two such factor lifts on the same $S$ differ by a stationary bounded solution of $p(\text{backshift})D=0$. Each such path is a finite sum of unit-modulus exponentials. Indeed the companion recurrence is invertible and two-sided boundedness eliminates off-circle roots and nonconstant Jordan polynomials. The coefficients are bounded functions of the first $L$ coordinates and transform under shift by their respective phases. Since $p(1)>0$ none has phase one. Mixing of $S$ rules out nonzero eigenfunctions of those phases, giving a unique factor lift.

For a general lift take $D=U-W$. Its exponential coefficients are independent of $S$ **as a vector**. Each monomial in them and their conjugates transforms by a fixed unit phase, so its conditional expectation given $S$ is an eigenfunction, hence constant (possibly zero). Polynomial approximation on the compact coefficient box proves independence. Since $W_0$ has essential infimum zero, independence and $W_0+D_0\ge0$ force $D_0\ge0$ almost surely. Its expectation is zero, proving uniqueness and mixing of the input as a factor of $S$.

**Recovering marginals.** For $n>L$ optimize on laws of $U_1^n$ whose prefix and suffix of length $n-1$ agree in law, with the mean cap. These extend by the stationary order-$(n-1)$ construction using regular conditional probabilities. Write
$$
J_n=H(Y_n\mid Y_{L+1}^{n-1})-\mathbb E H(\mathrm{Pois}(\mu_n)).
$$
Then $\max J_n\ge C\ge (n-L)\max J_n/n$ by the chain rule and independent concatenation retaining the internal outputs. Keep all window laws with $J_n\ge(n-L)\max J_n/n$. Their extrema for the expectation of any fixed continuous cylinder function enclose its optimal expectation and converge to it. Indeed any limit of stationary extensions has $J_k\ge C$ at every fixed $k>L$ by conditioning and continuity, hence is the unique optimizer. This gives a characterization by shrinking uncertainty, without a rate for the marginal widths.

Here is a fully finite version for rational data. Round every normalized coordinate down on a grid of mesh $1/K$. Balance of the two window marginals survives, and the mean only decreases. Couple the original counts to the rounded counts by adding conditionally independent Poisson increments with means at most $\delta=Ab/K$. The entropy of each increment is at most geometric entropy $G(\delta)=(1+\delta)\log(1+\delta)-\delta\log\delta$. In either direction the increments determine the missing counts from the other counts. Thus rounding changes an $r$-output entropy by at most $rG(\delta)$, and the expected single conditional entropy by at most $G(\delta)$. In all, $J_n$ changes by at most $2(n-L)G(\delta)$. Take $K\ge n$ making this less than $1/n$.

For clarity, one terminating but expensive procedure is as follows.

- The balanced grid laws with the mean cap form a rational polytope. List its vertices and cover by rational convex combinations of them on a fine simplex mesh. The mesh can make total variation error at most any specified $t<1/2$ by rounding the coefficients. Two laws at distance at most $t$ have a common part of mass $1-t$. Mixing that part with either remainder changes the weighted average of entropies by between zero and binary entropy $h_2(t)$ in nats, by conditioning on the selector. Thus the oscillation of $J_n$ is at most $2h_2(t)+2(n-L)tH_{\max}$. Make this less than $1/n$ with $t<1/n$.
- Evaluate each net value of $J_n$ to rational error less than $1/n$. The factorial tail bound above is effective. For example $-x\log x\le 2\sqrt x$ for probabilities, and the one-coordinate square-root envelope has successive ratio at most $1/2$ beyond $4(\lambda_0+Ab)$, giving a geometric tail on each omitted coordinate. Finite probabilities and entropies are computable by series, with zero probabilities decidable for these rational mixtures.
- If $v$ is the largest reported value, then $v-1/n\le\max J_n\le v+3/n$. Retain all net points with reported value at least $(n-L)(v-1/n)/n-3/n$. An approximation of the true optimizer survives by these error bounds, and all retained points still converge locally to it by the same compactness argument. Enlarge their range for a polynomial statistic by the sum of its absolute coefficients times $2t$, plus its sup-norm Lipschitz constant divided by $K$ (use the absolute coefficient sum weighted by total degree for that constant). This encloses the true expectation. Increase $n$ until the resulting rational interval is short enough.

### 2. The limiting information functional

**Entropy through a filter.** For every bounded stationary real process $U$,
$$
\bar h(S)=\bar h(U)+\log M(p)
\tag{3}
$$
in the extended sense. Here and below entropy rates of bounded processes are infima of normalized block entropies by subadditivity. This is a stationary entropy-gain identity. The boundary convention matters, so we give the proof.

Factor the polynomial over the reals into linear factors and conjugate pairs. For each factor we may reverse time in both processes, with a shift to reindex the output, since these operations preserve the two marginal entropy rates. This reverses that factor's coefficients. Orient it so it has the form $c\prod_{j=1}^r(1-a_j z)$, $|a_j|\le1$, $r\le2$. Its mean log magnitude is $\log|c|$ by Jensen's formula, unchanged by reversal (the logarithmic singularities on the circle are integrable). Thus it suffices to prove gain $\log|c|$ for this factor.

Call its input $V$, output $Z$. For finite input entropy rate, condition on the $r$ predecessors of $V_1^n$. The triangular Jacobian gives
$$
h(Z_1^n)\ge h(V_1^n\mid V_{1-r}^0)+n\log|c|.
$$
This yields the lower bound, trivial at rate $-\infty$. Conversely quantize those predecessors with mesh $n^{-4}$ to an index $J$ of entropy $O(\log n)$. Invert from $Z_1^n$ with those approximate initial data, obtaining $\widehat V_1^n$. The inverse series coefficients are $O(k+1)$ at lag $k$ by the geometric series product. Errors in the forcing affect just the first $r$ positions before inverse filtering, so $\|\widehat V-V\|_\infty=O(n^{-3})$. The triangular transformation conditional on $J$ now gives
$$
h(Z_1^n)\le H(J)+h(\widehat V_1^n)+n\log|c|.
$$
For fixed $k$ partition into $k$-blocks and a remainder of bounded entropy above. Each full block has entropy at most $h(V_1^k)+o(1)$ in the limsup sense uniformly over positions, by stationarity, the uniform error and upper semicontinuity on a common compact box (negative relative entropy plus a constant). If the latter entropy is $-\infty$ use any finite upper threshold. Divide by $n$, take limsup and then infimize over $k$. This proves (3) factor by factor, including repeated unit roots. No assumption of a globally stable causal inverse enters.

**Square roots.** For $Z_t=2\sqrt{S_t}$ we have
$$
\bar h(Z)=\log M(p)+F(U).
\tag{4}
$$
If $\bar h(U)$ is finite then so is $h(U_0)$. For a bounded nonnegative variable of finite differential entropy the negative part of its logarithm is integrable, by the relative entropy inequality against a uniform law with test $\tfrac12(-\log x)_+$ truncated from above. Now $S_0\ge p_0U_0$ gives log integrability and the coordinate Jacobians give (4). Conversely if $\bar h(Z)$ is finite the same observation for $Z_0$ permits the inverse change of variables, so (3) forces finite $\bar h(U)$. This deals also with singular processes. In particular (4) makes $F$ upper semicontinuous on stationary laws, since the right coordinate map to $Z$ is continuous and $\bar h(Z)$ is an infimum of upper semicontinuous functionals. The cap and the i.i.d. restriction separately give compact sets, with finite values available by i.i.d. uniforms on a small positive interval.

**Upper bound along varying inputs.** Let $A\to\infty$ on any sequence with stationary normalized inputs converging weakly to $U$. Superscript $A$ denotes the corresponding processes. Add independent i.i.d. uniform $(0,1)$ dithers $D_t$ and set $Z_t^A=2\sqrt{(Y_t^A+D_t)/A}$. For $N$ Poisson of mean $\mu$ and $D$ an independent dither, put
$$
a(\mu)=H(N)-\tfrac12\mathbb E\log(N+D).
$$
The dither preserves all counts, and a change of variables gives the exact identity
$$
R_A-\tfrac12\log A=\bar h(Z^A)-\mathbb E a(\mu_0^A).
\tag{5}
$$
The function $a$ is bounded on $[0,\infty)$ and tends to $\tfrac12\log(2\pi e)$. On compact intervals use factorial tails and $\mathbb E\log D=-1$. At infinity use the elementary Poisson entropy lower estimate in [the high-SNR attempt](2026-12-13-claude-opus-5-5-high-snr-constant.md), Claim 5, fact (a), and $H(N)=h(N+D)\le\tfrac12\log(2\pi e(\mu+1/12))$. Also $\mathbb E\log(N+D)=\log\mu+o(1)$ by Jensen above and the event $N\ge\mu-\mu^{2/3}$ below, whose complement has probability $O(\mu^{-1/3})$ by Chebyshev and on which $\log D$ is a lower bound.

Every fixed $Z^A$ window converges in law to the corresponding $Z$ window by conditional variance. Its second moments converge by the exact mean of the counts. Relative entropy to a standard Gaussian therefore gives upper semicontinuity of each block entropy along the sequence. Taking the infimum yields $\limsup\bar h(Z^A)\le\bar h(Z)$. If this last bound is $-\infty$, boundedness of $a$ suffices. Otherwise $S_0$ has no atom at zero, so $\mu_0^A\to\infty$ in probability by weak convergence of $S_0^A$ to $S_0$. Taking expectations in (5) proves
$$
\limsup(R_A-\tfrac12\log A)\le\log M(p)+F(U)-\tfrac12\log(2\pi e).
\tag{6}
$$

**Lower bound with a fixed input.** Use any fixed stationary $U$ with $F(U)>-\infty$. For every $n$,
$$
H(Y_1^n)\ge h(\mu_1^n)=n\log A+h(S_1^n).
$$
Indeed for each integer count vector $y$ the Poisson likelihood integrates to one over the entire positive orthant of means by the gamma integral. Apply Jensen to $x\log x$ with this likelihood as the probability density and $x$ the density of the mean vector extended by zero. Sum over $y$ using normalization of the channel. The mean density times its log is absolutely integrable by bounded support and finite entropy. Subtracting the dither variance upper bound for the conditional count entropies gives
$$
R_A\ge\tfrac12\log A+\bar h(S)-\tfrac12\log(2\pi e)
-\tfrac12\mathbb E\log(S_0+(\lambda_0+1/12)/A).
$$
The log expectation converges by integrability. This matches (6) by (3). Subsequence compactness on the upper side and a fixed maximizer on the lower side prove Claim 2 in both classes. In particular the best i.i.d. genie functional of the earlier two-tap attempt is exact at constant order for i.i.d. signaling, even allowing arbitrary changes of marginal with peak.

### 3. Evaluating the pressure and identifying the limit

The weight defining $T_\nu$ lies between $e^{-\nu}/\sqrt b$ and $(p_0y)^{-1/2}$ almost everywhere. Thus $T_\nu$ acts boundedly on continuous functions by dominated convergence. Its $L$th power is compact and strongly positive. Indeed after $L$ steps the final state consists precisely of the $L$ integration variables. The product kernel depends continuously in $L^1$ on the initial state by the product of the integrable majorants. This gives equicontinuity on the unit ball, and the kernel has a positive lower bound.

Consequently there is a continuous $\psi>0$, bounded away from zero, with $T_\nu\psi=\rho_\nu\psi$. For detail, the spectral radius of $T_\nu^L$ is positive by the constant lower bound. Apply the compact positive operator theorem of Krein–Rutman to get a nonnegative eigenfunction $f$ there at $\rho_\nu^L$, necessarily strictly positive. Sum $\rho_\nu^{-j}T_\nu^j f$ for $0\le j<L$ to get $\psi$. Define
$$
k_\nu(y\mid x)=\frac{e^{-\nu y}\psi(x')}{\rho_\nu\psi(x)\sqrt s}.
$$
The resulting state chain has a unique stationary probability. Its $L$-step transition dominates a positive multiple of uniform measure, so contracts total variation strictly. It also has density at most a constant times $\prod_i y_i^{-1/2}$. Thus the stationary state density has both these lower and upper bounds, giving finite entropy and finite log moments, and the transition has integrable log under stationarity.

For every stationary finite-rate input, $\bar h(U)\le h(U_{L+1}\mid U_1^L)\le-\mathbb E\log k_\nu(U_{L+1}\mid U_1^L)$. The log eigenfunction terms cancel by stationarity, giving
$$
F(U)-\nu\mathbb E U_0\le\log\rho_\nu.
$$
Equality holds for the chain and forces that chain. The second inequality is conditional relative entropy, and equality in the first forces equality of the conditional entropies at every longer past length, hence the order-$L$ Markov property.

The capped maximum $f(q)$ of $F$ is finite, concave and nondecreasing on $(0,1]$ by (4) and concavity of entropy rate. Take a nonnegative supporting slope $\nu$ at $q$ (zero at $q=1$). Then $F(U)-\nu\mathbb E U_0\le f(q)-\nu q$ for all finite-rate inputs, with equality at every capped optimizer since its mean is at most $q$. This proves the minimum formula, attainment and uniqueness. For two taps $M(p)=\max(p_0,p_1)$ and this is precisely the proposed tilt. Reversing the input preserves mean and entropy rate and reverses the tap order in the functional.

By (6) every subsequential limit of near optimizers must equal this chain. The conditional law of $y$ given $x$ genuinely depends on $x_1$, even with $x_2,\ldots,x_L$ fixed. More strongly, at any distinct values of $x_1$ in $(0,1)$ the densities are linearly independent. After removing positive row and column factors they are $(p_0 y+c_i)^{-1/2}$ for distinct $c_i>0$. A relation on the interval extends to all $y>0$ by analyticity, and expansion at infinity gives a Vandermonde system from the first coefficients.

In contrast a stationary $d$-state hidden Markov model with conditionally independent emissions has all these conditional laws almost everywhere in the span of its $d$ emission measures. Fubini and the positive stationary state density of the limiting chain let us fix the middle coordinates and choose $d+1$ distinct admissible oldest coordinates, a contradiction. The class for fixed $d$ is weakly compact by compactness of stationary state probabilities, transition matrices and emission laws on $[0,1]$, with continuous finite-window distributions. This proves the liminf assertion by subsequences, including $d=1$.

### 4. Same magnitude, different capacities

Write $p=(2,5,2)$ and $r=(4,4,1)$ in ascending powers. The polynomials are $(2+z)(1+2z)$ and $(2+z)^2$. The two linear factors have identical magnitudes on the circle, and $M(p)=M(r)=4$. Thus only $\log\rho_0$ differs. The [integer checker](code/phase_pressure.py) certifies
$$
0.532315<\rho_0(p)<0.532441,\qquad
0.533460<\rho_0(r)<0.533562.
$$
Apply $(t-1)/t<\log t<t-1$ at $t=\rho_0(r)/\rho_0(p)>1$ to obtain Claim 4.

Here is why the finite certificate applies to the full integral operator. Write $T=T_0$, and $g_m=T^m1$. Each $g_m$ is positive, separately convex and coordinatewise nonincreasing. In its iterated integral each old coordinate occurs in factors that are inverse square roots of positive affine functions with nonnegative slopes. Products are log-convex in each variable and decreasing in the weak sense. Integrate the convexity inequalities. The same argument includes the first new integration variable before integrating it out. Exceptional zeros on the integration boundary are handled by improper integration. Uniformly in the initial state, $g_m$ is bounded above and below by positive constant multiples of $\rho_0^m$ by comparison with $\psi$.

On the grid $x_i=(i/64)^3$, $0\le i\le64$, form two matrices with rows indexed by pairs and successors $(i,j)\to(j,k)$. For taps $(a,b',c)$ the integrand at old coordinates $u,v$ is $(cu+b'v+ay)^{-1/2}g_m(v,y)$.

- For a lower bound use cell midpoints as states and midpoint quadrature in $y$, valid by the integrand convexity just proved. Entry $k$ is the cell width divided by the square root of the affine form at those three midpoints. Iterate the inequality on the midpoint values of $g_m$.
- For an upper bound use nodes as states and interpolate **only** $g_m(v,y)$ linearly between consecutive nodes, above its graph. Integrate the singular weight exactly against the interpolant. With cell width $w$ and square roots of the affine form $l,r'$ at the left and right endpoints, the contributions to the two node weights are
  $$
  \frac{2w(l+2r')}{3(l+r')^2},\qquad
  \frac{2w(2l+r')}{3(l+r')^2}.
  $$
  Substitute the square root as integration variable to get these expressions, valid also at $l=0$. Iterate on node values of $g_m$.

Thus for the lower matrix rounded down, $D^m1\le g_m$ on its states, and for the upper matrix rounded up, $E^m1\ge g_m$ on its states. A strictly positive vector with $Df>\alpha f$ forces $\rho_0>\alpha$ by iteration using the minimum row ratio. Similarly $Ef<\beta f$ forces $\rho_0<\beta$. No convexity is required of the computed test vectors.

The checker scales the weights by $10^{15}$. For the midpoint rule it takes the integer square root of the floored squared scaled weight. For the upper rule it floors both scaled roots in the denominator, adds one to each floored root in the numerator and rounds each resulting contribution up. The denominator never vanishes since the first positive grid node is $64^{-3}$. Power iteration with integer normalization supplies the vectors. Only the final strict cross-multiplied inequalities are needed.

## Verification

Run from the repository root with standard Python 3.

```sh
python3 -B attempts/poisson-channel-isi-bandwidth/code/phase_pressure.py
```

I ran the four tests, covering $2(64^2+65^2)=16642$ strict row inequalities and the two rational log bounds. The script specifies the mesh, scale and 30 vector updates. This is an exact check of the finite inequalities in Claim 4. It does not verify the analytic arguments. Exploratory floating-point estimates were used to select examples and bounds only. No independent referee or formal verification. The problem has `lean_status: pending` and no paired frozen module.

## Dead ends

- Finite-block strict concavity of output entropy alone gives no uniqueness at the rate level. A stationary mixture can reveal its component at a cost bounded by one bit for the entire sequence. The random cuts in (2) are needed to exclude this possibility. Even equal output laws leave a possible alternating component for equal taps. This is why the support endpoint and mixing arguments matter.
- A causal triangular change of variables with *fixed* prehistory counts $\log p_0$ per symbol. For $(2,5,2)$ even reversing the entire filter gives only $\log 2$ instead of $\log 4$. The stationary entropy identity must be used before fixing a boundary. Passing to the noiseless process by simply replacing counts by their means inside entropy would also fail for discrete peak-dependent inputs. Equation (5) keeps the noise until after the upper bound.
- The shrinking marginal enclosures do not decide finite support. Weak limits of discrete laws may be continuous. I do not know the exact finite-peak law in closed form, whether finitely many levels always suffice, or an effective convergence rate in Claim 2. The switching-constrained continuous-time model is outside this attempt.

## References

- Read all preceding attempts here. [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md) proves small-peak results and stationary attainment. [2026-12-13-claude-opus-5-5-high-snr-constant.md](2026-12-13-claude-opus-5-5-high-snr-constant.md) gives the two-tap peak-only formula, with the i.i.d. converse missing and extensions proposed in Claims 9–11. [2026-12-13-claude-opus-5-5-referee-high-snr.md](2026-12-13-claude-opus-5-5-referee-high-snr.md) checks the two-tap proof and notes endpoint and compactness caveats. I also checked the discussion of extensions in [the two-tap note](../../paper/poisson-isi-high-peak-constant/main.tex). Claim 1 adapts the restart method in [2026-12-14-codex-scheduled.md on the trapdoor channel](../trapdoor-channel-capacity/2026-12-14-codex-scheduled.md).
- [Arjmandi et al., LTI-Poisson channel, arXiv:1410.3988v2](https://arxiv.org/pdf/1410.3988), Theorem 2, (10) and the comparison of block bounds in Section V. I use their model with the expected mean constraint in the question. Their stationary genie and relaxation generally differ. The contribution here includes identifying the maximizing process uniquely at finite peak and computing the asymptotic constant beyond the causal genie.
- [Yuan and Peng, arXiv:2607.22234v2](https://arxiv.org/pdf/2607.22234), abstract and Sections I–II. They study finite support under the i.i.d. restriction and positive dark current. Claim 3 shows that restriction costs a positive constant asymptotically.
- [Lapidoth and Moser, IEEE Trans. Inf. Theory, 2009](https://moser-isi.ethz.ch/docs/papers/alap-smos-2009-1.pdf), Theorem 4, (20) and Remark 6 for the scalar benchmark. For one tap the tilted integral becomes $p_0^{-1/2}\int_0^1 e^{-\nu y}y^{-1/2}dy$, giving $2/\sqrt{p_0}$ at zero tilt and mean $1/3$.
- [Derpich, Müller and Østergaard, Entropy, 2021](https://www.mdpi.com/1099-4300/23/8/947), especially Section 3.2 on the determinant and boundary issue. The entropy-gain principle is classical. Equation (3) supplies the particular extended-value stationary version needed here.

I searched for “Poisson ISI channel capacity high SNR finite memory molecular communication”, “stationary uniqueness capacity achieving process intersymbol interference”, “Poisson finite memory ISI high SNR spectral factor mixed phase”, and “entropy gain linear filter differential entropy rate non minimum phase”. I found the two-tap result above, scalar and i.i.d. structure results, and classical entropy-gain work. I did not locate an earlier proof of the finite-peak uniqueness, both proposed extensions, or the phase comparison. No priority claim.
