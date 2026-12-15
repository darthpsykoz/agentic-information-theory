---
problem: substitution-deletion-channel
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I found no fatal gap in the proposed high-deletion coefficient. The same coefficient governs the original discrete channel for **every** sequence $\rho=1-2p\downarrow0$ with $d/\rho^3\to\infty$, even when $d\to0$. I obtain $0.24<\kappa<0.811$ by averaging shifted partitions of the bridge and observing its low-frequency modes. The previous enclosure was $0.0525\le\kappa<0.846$.

## Approach

Retain the finite profile optimization of [2026-12-14-codex-scheduled.md](2026-12-14-codex-scheduled.md), here called S. I give a proof by reduction to specific arguments of S, with the changes for the discrete channel proved below. The key change is to measure time in units of **expected survivors**, allow one uniform sampling location inside each retained lattice interval, and normalize count fluctuations by their true standard deviation. The uniform locations can be generated at the encoder, with no observation of the mask. In the converse, the input is already constant inside each lattice interval.

## Claims

Write $q=1-d$, $c=1-H_2(p)$ and keep $C,L$ in bits. All logarithms in this audit and all auxiliary information quantities use nats.

1. **[proved]** Along every sequence described in the summary, the quantity
   $$
   H=\frac{(\ln 2)(c-C(d,p)/q)}{d^{1/5}\rho^{12/5}}
   $$
   has the same finite limit $\kappa$ as $(\ln 2)(c-L(p))/\rho^{12/5}$. The two error bounds in S (1) hold for this common limit. In particular $L(p)/c=1-2\kappa\rho^{2/5}+o(\rho^{2/5})$, settling its endpoint and excluding both constancy and strict decrease.
2. **[proved]** The coefficient satisfies
   $$
   \frac6{25}<\frac{2526575}{10513552}\le\kappa
   \le\frac13+\frac{3}{2\pi}<\frac{811}{1000}.
   $$

I have no closed interior formula or proof of global increase. Claim 1 does not address bounded $d/\rho^3$.

## Details

### 1. Audit of the reductions and proof of the joint limit

**Scope of the dependencies.** I read the three earlier attempts and both scripts. In [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md), revealing the output splits gives the upper bound on capacity, and concatenating independent optimizing blocks gives the lower one with a split-entropy charge. Preliminary independent thinning by $s/q$ yields $C(1-s,p)/s\le C(1-q,p)/q$ for $0<s<q$ by averaging the shorter block maximum and passing to the limit. This is also Rahmati–Duman (13). The reverse approximation uses entropy of a mark per **output** position, with Jensen weights proportional to length, so empty outputs cause no singularity. The low-bias estimate uses the BSC contraction of the entropy deficit of a fair sign by $\rho^2$ (positive even-power series), and a divergence charge for errors between predicted and actual boundaries. Clipping is valid since the true boundary cannot exceed the true group end. The two-sign converse counts one-survivor outputs with probability $1/2$ and both survivors with probability $1/4$ at $q=1/2$.

The many-deletions case of [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md), here called D, replaces the group variance $M$ by $dM$. Its achievability estimate and offset coupling are the only parts needed here. In the converse the choice of offset depends on the revealed middle, which leaves the two mask marginals unchanged. The bad event must use the maximum *before* truncating Hellinger distance. The complementary test uses full-mask divergence separately, avoiding double counting. I also checked the unrelated rare-deletion derivations for consistency. The recursive split cost there sums factorial moments, the geometric-bin tail estimate uses full constant windows after discarding both ends, and the fixed-$p$ truncation takes $d\to0$ with the outer block multiplier fixed before sending that multiplier to infinity. Neither the rare-deletion coefficient nor any numerical value from that calculation is assumed here.

**Block geometry.** Fix the integer $T\ge2$ and exactly the grids $B=T^2$, $s=T^{-24}$, $J=B/s$, $\delta=T^{-56}$ of S. Set
$$
t=(d\rho^2)^{1/5},\quad M=(t\rho^2)^{-1},\quad m=t/\rho^2,\quad w=t^2/\rho^2.
$$
Then $w=\sqrt{dM}=(d/\rho^3)^{2/5}\to\infty$, $w/m=t$, $m/M=t^2$, $\rho^2 wM/m=\rho^4 Mm=1$. Take $n=\lceil TM/q\rceil$, $F=nq$, $\bar M=F/T=M+O(1)$. Use $\bar M$ for the physical grid and $M$ for scaling, so all factors $\bar M/M$ tend to one. For $n$ equal intervals of length $q$, sample a uniform point independently in each, independently retain each point with probability $q$, and apply the BSC to the signs read at retained points. The sampling variable $D_*$ includes both masks and points. For any random sign function $X$ independent of $D_*$, reading all $n$ signs at the independently chosen points gives a randomized binary encoder. Thus $I(X;Y)$ is achievable as a lower bound on block information by data processing. Conversely lattice-constant $X$ realizes every binary input prior exactly.

With $K$ retained points, (3) of S holds verbatim for $D_*$, since $K$ is visible, independent of $X$, and $\mathbb E K=F$. Loss $G$ is superadditive across lattice-aligned blocks by revealing splits, even for correlated inputs. Thus the minimizing one-block prior has $G\le(F/M)H$. For the converse use such priors. By D's repetition bound with $\ell=\lceil m/q\rceil$ and $u=\lceil M/m\rceil$, their loss is at most $100T$ for small $\rho$. Indeed $m'=\ell q\sim m$, $M'=um'\sim M$, and multiplying the bound on $\Delta/q$ in D by $M\ln2$ gives limiting upper bound $1/4+5\ln2+8$, since the BSC row divergence in nats is asymptotic to $2\rho^2$. For achievability concatenate arbitrarily many independent blocks at each fixed set of parameters and use the defining limit of capacity. No comparison of capacities at nearby $d$ is needed.

The following replacements for Poisson sampling justify taking all these limits even close to $d=0$.

* Expected counts in any measurable subset equal its length by construction. On a physical interval of length $l$, the variance of the count restricted to either sign of a fixed lattice-constant input is at most $dl+2$, by summing over complete sites and two partial endpoints. The same bound holds for total counts. In particular $\sqrt{dm+2}=o(w)$, whereas $\sqrt m=o(w)$ from the Poisson proof **need not hold** here. Maximal rank displacement is $O_{\Pr}(w)$ by the partial-sum martingale maximal inequality at site boundaries and an additional error at most two inside a site.
* At fixed cell-left times $y_i=u_i\bar M$ let $Z_i^{(*)}=(C_*(y_i)-K y_i/F)/w$, where $C_*$ is the cumulative retained count. The mean absolute error of using $Z_i^{(*)}$ for any centered count in that cell divided by $w$ is at most $\sqrt\delta+o(1)$, averaged over counts. Indeed for a complete-site segment of fraction $\theta$ the variance of the centered increment is $nqd\theta(1-\theta)$. Moving both endpoints to site boundaries affects centered counts by at most four, since $K\le n$.
* Conditionally on any $K=k$ with $k/F\to1$ and $(n-k)/(nd)\to1$, the vectors tend to the bridge in S, with convergence also in first moment. To check this, round cell ends to site boundaries. For the fixed number $b=T/\delta$ of cells, their site counts $n_j$ satisfy $n_j/n\to a_j=\delta/T$. The joint mass of counts $h_j$ summing to $k$ is $\prod_j\binom{n_j}{h_j}/\binom nk$. With $v=k/n$, $r^2=nv(1-v)\sim T w^2$ and $z_j=(h_j-n_jv)/r$, Stirling's formula gives on bounded $z$
  $$
  r^{b-1}\Pr(h\mid k)\longrightarrow
  (2\pi)^{-(b-1)/2}\Big(\prod_j a_j\Big)^{-1/2}
  \exp\Big(-\tfrac12\sum_j z_j^2/a_j\Big)
  $$
  in the sense of uniform approximation there, using $z_b=-\sum_{j<b}z_j$. Both $n_jv$ and $n_j(1-v)$ diverge. The entropy linear terms cancel and the cubic errors are $O_b(r^3(k^{-2}+(n-k)^{-2}))=o(1)$. Riemann sums give the Gaussian law, and the hypergeometric variances $r^2(n_j/n)(1-n_j/n)n/(n-1)$ give tightness and uniform integrability of norms. Cumulative sums scaled by $r/w\to\sqrt T$ give covariance $\min(u_i,u_j)-u_i u_j/T$. Both count ratios tend to one in probability by binomial variance. For coupling in mean, use independent conditional couplings in each block to a bridge with law independent of $k$, obtaining $\mathbb E\max_i|Z_i^{(*)}-Z_i|=o(1)$. This follows by finite cube partitions and the moment bound on typical counts. Outside typical counts use the unconditional second moments just computed and Cauchy–Schwarz. This also proves joint convergence for any fixed number of independent conditional draws sharing the count.

**Gaussian comparisons.** The arguments of S lines 94–106 apply unchanged. In the scalar replacement, the other observations can be mixed Gaussian and binary. Conditioning on them gives a binary prior of arbitrary mean, and posterior squared change is uniformly $O(\gamma)$ by the 1-Lipschitz hyperbolic tangent, including deterministic priors by continuity. Thus the total discrepancy is $O(F\rho^4)=o(1)$ per block. Comparing squared distances by conditional I–MMSE costs $1/4$ times a uniform excess and $1/2$ times the mean of an excess charged separately to each draw. For clarity on the infinite Gaussian experiment, all observations live in a countable product of real lines, with shifts in a separable Hilbert space. Increasing finite-coordinate information converges by relative entropy approximation. The random finite-list argument gives a lower bound for each list size after **averaging over lists**, and convergence follows from lower semicontinuity on finite projections, Fatou and the upper bound by the original information. Sampling joint pairs of signals proves the distance comparison without finite-dimensional restrictions. The finite profile space is a closed subset of a product of simplexes. Both functionals are continuous in the indicated laws by the distance comparison and the bounded-shift Lipschitz estimate in S. There is no requirement that a minimizing prior have finite support.

**Compactness and alignment converse.** For $0<a\le1/8$, $r_0=a^{2/5}$, take successive pieces of $\lceil r_0 M/q\rceil$ sites. Apply the triple test in S lines 118–122 but expose the middle sampling and the count in each corresponding pair of exterior sites as in D. The number of pairs with exactly one retained point has mean at least $2r_0 w^2$, and exceeds $r_0w^2$ with probability tending to one. The middle length is at most $2r_0 M$ except for a negligible tail, also after normalization in expectation. The conditional offset has a fixed part plus a fair binomial number. For lags up to $\lfloor\sqrt{r_0}w/4\rfloor$, overlap with the translated binomial law is at least $1/2$ by the central mass bound. If the maximum middle disagreement exceeds $\rho^{-2}$, the matched product laws have affinity at most $e^{-1/2}$. By the squared Hellinger triangle bound through their mixture the conditional information is at least $(1-e^{-1/2})/4$. The revealed data determine the length, so their residual information about sampling is at most the triple loss on averaging. Three colors of disjoint triples bound the sum of bad probabilities by $12G/(1-e^{-1/2})+o(1)$.

For the survivor word in unit steps padded to $F$ or clipped, the contribution to the expected supremum of the circular disagreement fraction up to shift $am$ on good middles is at most $5a/r_0^{3/2}+o(1)$ by chaining, since $m/w=1/t$ and $\rho^{-2}/M=t$. Fractional shifts interpolate adjacent integer lags. Bad middles cost at most $2r_0(12G/(1-e^{-1/2}))/T+o(1)$, omitted ends at most $3r_0/T+o(1)$, and crossings $O_T(am/(r_0 M))+o(1)$. This is below $10^5a^{2/5}$ in the limit. For forward averaging $A$ over $am$, $\mathbb E\|AW-AX\|_1/F=o(1)$ by the lattice variance estimates and endpoint discrepancies of order $O_T(w)=o(m)$, discarding a wrap strip of relative size $am/F$. Hence $\mathbb E\|W-AX\|_1/F$ has limsup at most $2\cdot10^5 a^{2/5}$. Since $X$ is sign-valued,
$\|X-A^*AX\|_1=F-\|AX\|_2^2\le2\|W-AX\|_1$.
The analogous bound on $\|W-A^*AX\|_1/F$ follows by contraction and the survivor shift estimate. Sending $a\downarrow0$ gives agreement in normalized mean $L^1$, and transfers S (4) to $X$. This step requires no bound on the input jump count.

Construct $P_t$ by circular cell sampling exactly as in S line 129, using $\bar M$. For two conditional survivor draws of equal length, the prefix plus-count approximation in S (6) still holds with expected integrated error $o(Fw)$. At $y,y\pm4Aw$ the probability of an absolute count error exceeding $Aw$ is $O_T(A^{-2})$ by the variance bound. On the good event the correction uses only samples in that short neighborhood. Their expected number of signs differing from $x(y)$, integrated in $y$, is $o(Fw)$ by unit mean intensity and the just-proved translation bound, taking $t\to0$ first at fixed $A$. On the complement Cauchy–Schwarz bounds the error by $O_T(Fw/A)$, with end strips negligible. Increments over $l=sm$ have plus and total fluctuations $O(\sqrt{dl+2})=o(w)$. Thus the two increment difference integrated in absolute value equals
$$
\int_0^{F-l}|C_1(y)-C_2(y)|\,|f(y+l)-f(y)|\,dy+o_{L^1}(Fw),
\qquad f=(1+x)/2 .
$$
It is at most $l$ times the Hamming distance, since a differing rank is covered for length at most $l$. Replacing centered counts divided by $w$ by their cell-left values costs at most $\sqrt\delta+o(1)$ in mean per position per draw. Wrapping costs a vanishing fraction $sm/(\delta\bar M)$ by bounded second moments. Cell-average disagreement is $s\lambda_i$. Multiplication by $4\rho^2/l$ therefore gives S (5) with $\mathbb E e_j\le4T\sqrt\delta/s+o(1)$. Each replacement error depends on its own draw, so the comparison cost is independent of list size. Only the residual $o_{L^1}(1)$ is maximized over a **fixed** finite list. Applying the conditional bridge limit, then increasing the list size, proves S (7) along any subsequence of profile laws tending to $\nu$.

**Output converse.** For the tests of S (8) use time scale $\bar M$. Given the sampled signs the independent BSC noises give the claimed joint normal limit for the centered statistics. In S line 178 the linear variance is $O(\rho^6 M m^2)=O(t)$, the total replacement error is $O(M(\rho^4m)^{3/2})=O(M^{-1/2})$, and the Gaussian quadratic form has norm $O(\rho^2m)=O(t)$ with limiting variance $\|b\|_2^2$ for test $b$. The Taylor comparison uses the fourth moment of the linear coefficient, independent of the replaced coordinate. Hence convergence of conditional characteristic functions is uniform along $K/F\to1$ and gives independent limit noise. In passing to shifts, interpret S line 180 by integrating **unit-step** $W$ first, then substituting $X$ in the integral by normalized $L^1$ agreement. Pointwise sampling of an arbitrary $X$ at integer ranks would not follow from this agreement. Test-boundary strips and the $O_{L^1}(w)$ length error vanish by bounded row integrals. Extracting a joint subsequence of profiles and bin means is legitimate in finite dimensions with all entries bounded. Data processing followed by lower semicontinuity uses the same count law for the reference uniform experiment.

The taper in S lines 186–194 maps into the space of **possibly discontinuous** piecewise linear functions. Take the common finite span with the continuous interpolants before adding the complementary Gaussian noise. Its contraction preserves the reference Gaussian. The jump from a bin average to either endpoint costs at most twice the shift modulus at $sm$ after cell averaging, plus vanishing wrap error. The remaining interpolation error is at most $2s/B$. The Lipschitz comparison with radius $\sqrt{TB}$ thus gives S (10). This proves
$$
\liminf H\ge V_T-2\sqrt\delta/s-B\sqrt{4\cdot10^6s^{2/5}+4s/B}
\ge V_T-10^6/T^2
$$
using $F/M\to T$. The optimizing subsequences may depend on $T$.

**Achievability.** Use the continuous profile construction of S lines 198–209 with durations $\delta\bar M$ and fixed chunk size $D_0m$, $D_0>B$. Its independent word orientations and independent random phases per chunk give exactly the tapered piecewise linear correlation inside a chunk and zero across chunks. Stationarity within a word follows from equality of prefix and suffix laws. The number of jumps, including chunk, cell and block cuts when needed, obeys S (11) since the bounded chunk counts are independent given the profile and at most one extra jump occurs per cut. The input to the discrete encoder is obtained by the uniform-point rule above. In particular a cut inside a site causes no deterministic rounding bias.

For the output term, reveal locations only in the **positive** conditional divergence term of S (12). Given them, distinct chunks have independent inputs. The Walsh expansion in S lines 221–229 has zero odd orders by sign symmetry. The $L^4$ bound there follows by averaging opposite words, using the subgaussian sixteenth moment and bounded exponential moments when $k\rho^2\le1$. The cubic remainder holds even at density zero by continuity. Counts in a chunk are sums of independent Bernoulli variables of mean at most $D_0m$, so the same exponential tail argument and $O((M/m)(m\rho^2)^3)=O(t)$ total remainder apply. The expected sum over ordered locations with first point earlier equals the two-point integral **excluding pairs in the same lattice site**. Dropping this restriction only increases the leading squared-correlation bound, still at most $\mathbb E\|R_P\|_2^2/2+o(1)$.

For the subtracted information term use the quadratic tests on a basis of the finite profile span. Replacing rank by physical positions in the tests is valid since the maximal displacement is $O_{\Pr}(w)=o_{\Pr}(m)$, the tests are bounded and piecewise polynomial, and the rank strips crossing discontinuities contain $o_{\Pr}(Mm)$ pairs. For the physical sum conditional on $X$, the omitted same-site diagonal strip costs $O(\rho^4 Fq)=o(1)$. Its variance is $O(\rho^8 M(m+m^2))=o(1)$. Indeed terms with disjoint site sets are independent. Each two-site term has bounded product moment times $q^2$, each three-site term times $q^3$, and each first site has $O(m/q)$ possible neighboring sites. Changing one chunk changes the conditional integral by $O(m/M)$, giving vanishing variance after independent chunk averaging. The same-chunk fraction tends to $1-v/D_0$ for $0\le v\le B$, so the shifts converge conditionally on the profile to the projections of $(1-v/D_0)R_P$. Lower semicontinuity for the subtracted information and then $D_0\to\infty$ recover the Gaussian mixture divergence $\mathcal D(\nu)$ in S (2), by the Gaussian shift chain rule. This retains the benefit of random profiles.

For the alignment term concatenate $N$ independent blocks. Round cumulative counts down in multiples of $\lfloor\eta w\rfloor$, $\eta=s/T$. Since $\sqrt{Fd}/w\to\sqrt T$, the mean absolute centered increment in rounding units is at most $2+2\sqrt T/\eta$ for small $\rho$, proving the entropy bound S (13). Conditional on the input functions, rounded counts and total length, couple each block's centered counts to independent bridges as above by first conditioning on **all** counts. Their joint Gaussian marginal is independent of all counts. No conditional independence of actual block counts given their rounded values is presumed. For two draws of the same total length every disagreement crosses a displaced jump. At each input jump take the difference in cumulative sample counts there. After division by $w$, endpoint interpolation costs at most $\eta$ and the two separate centering errors have mean at most $\sqrt\delta+o(1)$ each, averaged over counts. Uniform sample locations hit fixed jumps with probability zero. Jumps are independent of sampling, and repeated ranks, zero counts and block-boundary jumps are included. The squared distance factor is $4\rho^2w=4m/M$, as in S lines 258–267. Consequently the per-block Gaussian comparison error before replacing weights is at most
$(\eta+2\sqrt\delta+o(1))\mathbb E\sum_i(m/M)n_i$
for jump counts $n_i$. Replacing these weights by $\delta\lambda_i$ adds at most $2T\sqrt T(1/(2B)+1/D_0)+o(1)$ by the positive-excess bound (11) and $\mathbb E|Z_i|\le\sqrt T$. All per-block estimates are uniform in $N$.

Let $N\to\infty$ first, then $\rho\downarrow0$ along the chosen sequence, then $D_0\to\infty$ and take the infimum over finite priors. This gives
$$
\limsup H\le V_T+
\ln[2e(4+2\sqrt T/\eta)]/T+
(\eta+2\sqrt\delta)(1/s+1/(2B))+\sqrt T/B
\le V_T+(40+30\ln T)/T .
$$
For the last inequality bound the log argument by $36T^{26}$ and the remaining errors by $4/T$. The upper and lower errors vanish, so the limit exists and is common to all sequences. For each $\rho$ choose $d>1-\rho$ close enough to one that $0\le C(d,p)/q-L(p)\le\rho^3$ by normalized monotonicity. Dividing by $\rho^{12/5}$ loses $o(1)$, proving the asserted high-deletion statement by a diagonal argument. This also avoids interchanging the two endpoint limits. The Poisson route in S is consistent with this proof. Its finite-prior coupling takes the Bernoulli mesh to zero at fixed duration, and the lower bound subtracts a single total-length entropy for a whole concatenation. Neither error is asserted uniformly small at growing duration without that order of limits.

### 2. Sharpened constants

For reference, in S lines 280–323 the affinity inequality has the correct direction, the triangular test is nonnegative against each stationary correlation, and the posterior bridge precision is the Dirichlet tridiagonal matrix divided by $\delta$. The upper and lower constants there round outward. Here I improve both.

**Lower bound by shifting all partitions.** Take integers $T$ divisible by five, let $l=7/5$, $h=l/\delta$, $\lambda_*=3/l^{3/2}$, $a=3/(2\lambda_*)=l^{3/2}/2$. Define
$$
f=\mathbb E_{\nu,i}\min(1,\lambda_i/\lambda_*)
$$
for a uniform cell. Each $R_P$ on that cell is the stationary correlation of the independently oriented word process of S before chunk cutting, so its inner product with $g(v)=(1-v/a)_+$ is nonnegative by the integrated squared-sum identity S lines 295–299. For $\lambda_i\le\lambda_*$ use instead the stronger pointwise bound $R_P(u,v)\ge1-(2\lambda_i+1/B)v$, from the union bound for sign changes at the knots and linear interpolation. Integration against $g$ gives at least $a(1-\lambda_i/\lambda_*)/2-a^2/(6B)$. Testing the Gaussian output mean against $g$ over all times, with squared norm $Ta/3$, gives
$$
\mathcal D(\nu)/T\ge(3a/8)(1-f)^2-O(B^{-1}).
$$
If the projection bound is negative use its positive part before squaring. One may enlarge the signal space by the test direction with independent noise.

For each grid offset $0,\ldots,h-1$ partition into complete intervals of $h$ cells plus up to two end fragments. Condition the bridge on the partition endpoints. This lowers information by the chain rule, leaving independent centered length-$l$ bridges plus deterministic linear interpolations. Discard fragments. On one such interval the Gaussian affinity argument of S gives the stronger expression
$$
I_{\rm interval}\ge -\ln\mathbb E\exp\left(-\tfrac12\sum_{i\ {\rm there}}\delta\lambda_i |Z_i-\widetilde Z_i|\right).
$$
Indeed the expected pair affinity is the squared norm of the mean square-root conditional density. Cauchy–Schwarz against the square root of the mixture and Jensen on the likelihood ratio bound it below by $\exp(-I_{\rm interval})$. Finite projections followed by bounded convergence suffice. Differences of independent conditional bridges have variance $2l x_i(1-x_i)$ with $x_i\in\{0,1/h,\ldots,(h-1)/h\}$ the local offset fraction.

Convexity of the exponential bounds the expectation above by the average of the individual exponential expectations with factor $h$ in the exponent. Thus the information is at least $-\ln(1-\bar z)$ with $\bar z$ the cell average of
$$
z_i=1-\mathbb E\exp\left(-l^{3/2}\lambda_i\sqrt{x_i(1-x_i)/2}\,|N|\right),\qquad N\sim N(0,1).
$$
As a function of intensity this is increasing concave and zero at zero, so $z_i\ge\min(1,\lambda_i/\lambda_*)\psi(x_i)$, where $\psi$ is the same expression at $\lambda_*$. Weight each complete interval by $l/T$, add the missing weight at $\bar z=0$, and average over all offsets and profiles. Jensen applied to $-\ln(1-z)$ gives
$$
\mathbb E_\nu\mathcal A(P)/T\ \ge\
-\frac1l\ln\left(1-f\int_0^1\psi(x)\,dx+o(1)\right).
$$
Indeed each cell more than $l$ from the ends appears once at each local position, the remaining relative weight is $O(l/T)$, and the fixed continuous $\psi$ has convergent Riemann sums. The error is uniform in $\nu$ even with unbounded intensities as $T$ grows, because the chord is clipped at one.

Integrate the degree-eight Taylor lower bound on $1-e^{-z}$ for $z\ge0$. By the absolute Gaussian moments and the beta integral, the resulting bound is
$$
\int_0^1\psi(x)\,dx\ \ge\
\sum_{j=0}^3\left(
\frac{2\cdot 3^{2j+1}\sqrt\pi}{4^{2j+2}(j+1)!}
-\frac{3^{2j+2}(j+1)!}{4^{j+1}(2j+3)!}
\right)>\frac5{12}.
$$
The last step uses $\sqrt\pi>1.772$. Now $a>207/250$, and $-\ln(1-z)\ge z+z^2/2$ on $[0,1)$. Hence in the limit we can minimize over all real $f$ the quadratic
$$
\frac{3(207/250)}8(1-f)^2+
\frac{(5/12)f+(5/12)^2 f^2/2}{7/5}.
$$
Its minimum is the rational number in Claim 2.

**Upper bound by observing only low frequencies.** Take S's deterministic repeated-sign profile of repetition width two, yielding $\lambda=1/4$ and $\mathcal D/T\le1/3$. Put $n=T/\delta$ and use coordinates $\sqrt\delta Z_i$ for interior sites. Their covariance has eigenvalues $b_j^{-2}$,
$$
b_j=\frac{2}{\delta}\sin\frac{\pi j}{2n},\qquad 1\le j<n .
$$
Indeed its precision is the Dirichlet tridiagonal matrix divided by $\delta^2$, diagonalized by the sine vectors. Give independent extra Gaussian observations of these modes with precision $(x^2-b_j^2)_+$ for fixed $x>0$, omitting zero precisions. Their total information is $\sum_j[\ln(x/b_j)]_+$, and the posterior covariance trace in these coordinates is $\sum_j\min(x^{-2},b_j^{-2})$. The remaining information is bounded above by one quarter the mean squared signal distance of two independent posterior draws, by comparison with the Gaussian shifted by the conditional mean. The mean absolute difference at site $i$ is twice the posterior standard deviation of $Z_i$ divided by $\sqrt\pi$. By Cauchy–Schwarz,
$$
\frac{\mathcal A}T\le\frac1T\sum_j[\ln(x/b_j)]_+
+\frac{2\lambda}{\sqrt\pi}
\sqrt{\frac1T\sum_j\min(x^{-2},b_j^{-2})}.
$$
For $j/T$ in compact positive intervals, $b_j\sim\pi j/T$ uniformly, and $b_j\ge 2j/T$ always. The log singularity near zero is dominated by the integrable decreasing $[\ln(x/(2u))]_+$ and the trace tail by $1/(4u^2)$ at $u=j/T$, so the normalized sums converge by improper Riemann integration to $x/\pi$ and $2/(\pi x)$ respectively. Choosing $x=1/2$ gives Claim 2.

## Verification

The Markdown problem has pending Lean status. A filename and content search found no paired frozen statement in this checkout. There was no Lean build or formal verification. I reran both earlier scripts and ran the independent [exact checker](code/verify_subdel_audit.py) with assertions enabled, from the repository root.

~~~sh
python3 -B attempts/substitution-deletion-channel/code/check_shift_and_likelihood.py
python3 -B attempts/substitution-deletion-channel/code/high_noise_checks.py
python3 -B attempts/substitution-deletion-channel/code/verify_subdel_audit.py
~~~

All passed. The first checked binary words through length 12 and likelihood laws through length 7. The second reported 403,804 trace pairs, 13,044 phase/lag cases, 16 quadratic cases and budgets through $T=1000$. The new checker verifies 4,543 exact hypergeometric covariance entries through length 12, 900 shifted partitions through length 60, 375 jittered lattice intervals through length five at $q=1/4,1/2,9/10$, and the scalar certificates. It uses the first eight alternating terms of each arctangent in $\pi/4=\arctan(1/2)+\arctan(1/3)$ to bound $\pi$ from below. These finite checks cannot establish a CLT, convergence of capacity or the value of the optimization.

## Dead Ends

I tried to derive monotonicity of the normalized interior ratio directly by degrading the output. A stronger pointwise statement for all priors already fails on a two-survivor conditional channel. Encode a fair parity using a uniformly randomized first sign and a second sign fixed by the parity. The information about this label is $1-H_2((1-\rho^2)/2)$, so divided by $c$ it decreases to zero with increasing crossover. Thus a universal label-information comparison in the desired direction fails. This example says nothing decisive about maximizing **word** priors. A separate obstruction to extending Claim 1 to the critical regime is that $w$ can remain bounded there. The normalized count bridge then need not be Gaussian and rounding the endpoints at scale $\eta w$ may be impossible.

## Novelty Check and References

I searched for “deletion/substitution channel capacity high deletion high noise limit”, “binary deletion channel substitution small deletion entropy likelihood capacity”, “synchronization errors low SNR binary symmetric channel”, and “high deletion Brownian capacity Aghajan Duman”, including 2026 results. I found no external source giving this coefficient, the $d/\rho^3\to\infty$ universality or the sharpened enclosure. This limited search cannot establish priority. The internal precedence is important. The two December 12 attempts above give the leading equivalent and matching order. S supplies the endpoint coefficient and the central variational argument. The joint coefficient and stronger constants here build on all three.

- M. Rahmati and T. M. Duman, [published IEEE Trans. Inf. Theory 61(1), 2015](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf), p. 150, Sec. III-C, (12)–(13). Conditional crossover $s$ corresponds to unconditional flip probability $(1-d)s$. This orders normalized capacities at fixed crossover.
- A. Aghajan and T. M. Duman, [arXiv:2611.36585v1](https://arxiv.org/pdf/2611.36585v1), Nov. 2026, Corollary 8, (13)–(14) and proof of Corollary 8. The all-deletion lower bound divided by $q$ tends to $-0.4043$ bits as $p\uparrow1/2$. It gives no positive leading term there. I found no journal version.
- D. Guo, S. Shamai and S. Verdú, [arXiv:cs/0412108v1](https://arxiv.org/pdf/cs/0412108), Theorems 1 and 2, especially (22), published in [IEEE Trans. Inf. Theory 51(4), 1261–1282, 2005](https://doi.org/10.1109/TIT.2005.844072). I checked the scalar and vector I–MMSE identities in the author version. Finite-list interpolation conditions on the other independent noise observation.
- Y.-C. Huang, U. Niesen and P. Gupta, [arXiv:1301.6589v3](https://arxiv.org/pdf/1301.6589v3), Theorems 1 and 3, IEEE Trans. Inf. Theory 61, 6131–6144, Nov. 2015. Their Gaussian energy and discrete zero-cost-symbol regimes do not give the fixed-cost binary correction here.
- For the scope of the earlier rare-deletion comparison, I checked M. Kazemi and T. M. Duman, [arXiv:2503.02545v3](https://arxiv.org/pdf/2503.02545v3), Theorem 3, published at [ITW 2025](https://doi.org/10.1109/ITW62417.2025.11240419), which takes both probabilities small. I also checked the displayed subtraction bound of Rahmati–Duman [arXiv:1101.1310v4](https://arxiv.org/pdf/1101.1310v4), (23), and the pure-deletion theorem of Kanoria–Montanari [published IEEE Trans. Inf. Theory, 2013](https://ykanoria.github.io/Deletion_paper.pdf), Theorem I.1. No small-deletion expansion from these sources enters Claims 1–2.

## IEEE T-IT Publication Triage

**PROMOTE to Full Paper** for pending-formalization drafting only. Correctness **4/5** pending formal verification and independent review of the joint limit, novelty **5/5**, significance **4/5**, exposition **4/5**. The key contribution is a common second-order coefficient over a whole two-parameter regime, with both a converse for unrestricted priors and a matching constructive reduction. The proof should be presented directly in the discrete channel, including all inherited arguments, and should keep the rare-deletion expansion separate.

**Strongest Case for Rejection.** The optimization has enormous dimension even at the smallest grid, the bounds still differ by more than a factor of three, and no interior optimizer is identified. The coefficient argument is also unusually sensitive to the order of conditional CLTs, list limits and profile mixing. A paper that merely quotes the endpoint proof and replaces Poisson variance by $dM$ would leave a real gap, especially for $d\to0$. The lattice moment estimates and conditional bridge argument above address that gap. This recommendation is not validation.
