---
problem: binary-input-isi-capacity
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I claim the exactly computable alternative in the sense of certified rational enclosures of any prescribed width, for every computable positive variance. The block construction is elementary and expensive. The more substantive results are a sharp low-SNR expansion and a lower bound on the Markov order needed to match it.

## Approach

Allow both ends of a block to vary, then count the cost of joining blocks. At high noise, change signs on alternate symbols. A rare change of the transformed sign costs signal energy, but too few changes force large correlations. Randomizing the positions of repetition boundaries within independent blocks attains the resulting tradeoff.

## Claims

Use nats throughout (divide by $\ln 2$ for bits), write $s=1/\sigma$, $C=C_{\rm dicode}(\sigma^2)$, and put $a_*=\sqrt{2/3}$.

1. **[proved]** Let $B_n$ be the maximum of $I(X_0^n;Y_1^n)$ over laws on all $n+1$ signs, including $X_0$. Then $B_n/(n+1)\le C\le B_n/n$. Both endpoints are uniformly computable given positive variance by an approximation oracle, and their gap is at most $(\ln 2)/n$.
2. **[proved]** As $s\downarrow0$,
   $$C=2s^2-4\sqrt{2/3}\,s^3+O(s^{7/2}).$$
3. **[proved]** For any family of homogeneous binary Markov inputs of order $r=r(s)$ with information rates within $o(s^3)$ of capacity, even with arbitrary initialization,
   $$\liminf_{s\downarrow0}s\,r(s)\ \ge\ 1/(2a_*)=\sqrt{3/8}.$$
   In particular each fixed order fails at all sufficiently high noise levels.

## Details

**1. Effective block bounds.** Partition the fixed-start channel into groups of $n$ outputs. By subadditivity of differential entropy and additivity of conditional noise entropy each group contributes at most $B_n$ to the upper bound, even with dependent inputs. A remainder of fewer than $n$ outputs costs at most $n\ln 2$. Conversely send independent groups of $n+1$ signs with the optimizing law and discard the first output in each group. The retained channels are independent copies of the free-start block. Thus the bounds hold for limsup and liminf respectively, proving existence since $B_n\le(n+1)\ln 2$. The same argument with uniform product laws computes the i.u.d. rate. For finite taps of memory $L$, use $n+L$ free signs and discard $L$ outputs, giving gap at most $L\ln 2/n$.

Here is a finite algorithm for $B_n$. Quantize each output into intervals of width at most $d$ on $[-T,T]$, $T>2$, and two tails. The information loss per output is at most
$$4d/\sigma^2+(\ln 3)\sigma^2/(T-2)^2.$$
Indeed replace coordinates one at a time, conditioning on the other observations. The remaining channel is a single Gaussian shift by $A\in\{-2,0,2\}$ with arbitrary prior, since its noise is independent. On an interior bin the log ratio of any two densities oscillates by at most $4d/\sigma^2$. Normalizing each on the bin makes the ratio straddle one, so the same upper bound holds for log density relative to the conditional mixture. On tails use $H(A\mid\text{bin})\le\ln 3$ and Chebyshev. For general taps replace $2,4,3$ by a bound on absolute shift, twice that bound, and the number of possible input windows.

Choose $n$, then rational $T,d$ so the block gap and normalized quantization loss each use less than one third of the tolerance. Gaussian bin probabilities are computable by integration on bounded intervals and symmetry for tails. Maximize the finite channel information on a rational simplex grid of denominator $D$. Rounding down and redistributing the remainder costs total variation at most $u=2^{n+1}/D$. For $u<1/2$ and $M$ output words the grid error is at most $h_2(u)+2u\ln M$, with $h_2$ binary entropy in nats. Indeed couple the output laws with mismatch probability at most $u$ and condition on mismatch to bound the entropy difference, then bound the linear conditional entropy term by $u\ln M$. Increase $D$ and evaluation precision to fit the remaining tolerance, using continuity of $-x\ln x$ at zero and outward rational rounding. Quantization converges uniformly in the prior, also establishing continuity and attainment in the original simplex. This gives a stopping rule requiring no oracle for an optimizer.

**2. Converse.** We may take the supremum over stationary inputs on the whole line. Their rate is output entropy rate minus noise entropy by subadditivity, and discarding the first output changes block information by at most $\ln 3$, so the initial sign is immaterial. Conversely randomizing the origin uniformly in the independent block construction above makes it stationary. Conditioning on the phase only lowers output entropy and complete blocks retain the same lower bound.

Write $U_i=(-1)^iX_i$, $A_i=U_i+U_{i-1}$. After invertible scaling and sign changes the output is $sA_i+G_i$ with independent standard Gaussian noise. Put
$$p=P(U_i\ne U_{i-1}),\quad R_k=E[U_iU_{i+k}],\quad b_k=E[A_i A_{i+k}]/4.$$
These moments are shift invariant even if the transformed process is not. We have $b_0=1-p$ and for $k\ge1$
$$b_k=(2R_k+R_{k-1}+R_{k+1})/4\ge1-2kp,$$
by the union bound on sign changes. Also $|R_{k+1}-R_k|\le2p$.

Take $m=\lceil s^{-3/2}\rceil$ and $K=E[AA^\top]$ on $m$ consecutive outputs. The stationary rate $J$ is bounded by $\log\det(I+s^2 K)/(2m)$ by Gaussian maximum entropy, using raw second moments to cover biased inputs. Since $\|K\|\le4m$, expanding the logarithm with the cubic remainder bounded by $x^3/3$ for $x\ge0$ gives
$$\frac{2s^2-J}{s^3}\ge 2p/s+
8s(1-O(\sqrt s))\sum_{k=1}^{m-1}(1-k/m)b_k^2. \tag{1}$$
Here $\operatorname{tr}K^2/m=16[b_0^2+2\sum_{k=1}^{m-1}(1-k/m)b_k^2]$ and we dropped the diagonal penalty.

For bounded left side, $a=p/s$ stays bounded above and away from zero. Indeed if $a\to0$, the first $\lfloor H/s\rfloor$ terms have $b_k\to1$ uniformly for any fixed $H$, forcing arbitrarily large loss. On a compact positive range of $a$, substitute $(1-2kp)_+^2$ for $b_k^2$ as a lower bound. Its support has length $O(1/s)$ so the weights differ from one by $O(\sqrt s)$ there. The decreasing Riemann sum times $s$ differs from $\int_0^\infty(1-2ax)_+^2\,dx=1/(6a)$ by at most $s$. Hence the loss is at least
$$2a+4/(3a)-O(\sqrt s)\ge4a_*-O(\sqrt s),$$
with unique leading minimizer $a_*$. It suffices to consider losses bounded by any fixed constant above $4a_*$, making the error uniform.

**Achievability.** In each independent group of $m+1$ signs choose a fresh uniform offset modulo $\ell$, the nearest integer to $1/(2a_*s)$ for small $s$. Restrict to the group a partition of the integer line into intervals of length $\ell$ with that offset. Assign independent fair $U$ signs to intervals and undo the modulation. For the $m$ internal outputs, $p=1/(2\ell)$ and $R_k=(1-k/\ell)_+$ by counting offsets. Thus $b_k=R_k$ for $1\le k<\ell$, $b_\ell=1/(4\ell)$ and later terms vanish. In particular $\operatorname{tr}K^2/m\le16(1+2\ell/3+O(1))$.

To control the growing dimension, let $\phi$ be standard Gaussian measure in $m$ dimensions and $f$ the output density relative to it. Then
$$I(A;sA+G)=s^2\operatorname{tr}K/2-D(f\phi\Vert\phi).$$
Jensen gives $f(y)=E\exp(sy^\top A-s^2\|A\|^2/2)\ge e^{-2ms^2}$ since $EA=0$. Taylor's theorem for $x\ln x$ at one therefore gives
$$D(f\phi\Vert\phi)\le\tfrac12 e^{2ms^2}\int(f-1)^2\,d\phi
=\tfrac12 e^{2ms^2} E[e^{s^2 A^\top A'}-1]
\le (1+O(\sqrt s))s^4\operatorname{tr}K^2/4.$$
The equality integrates Gaussian exponentials for an independent copy $A'$. The exponent has mean zero, absolute value at most $4ms^2$, and second moment $s^4\operatorname{tr}K^2$. Dividing by $m+1$ costs $O(s^2/m)$ relative to division by $m$, yielding
$$C\ge 2s^2-s^2/\ell-(8/3)s^4\ell-O(s^{7/2}).$$
Substitution gives Claim 2.

**3. Required memory.** For homogeneous Markov inputs it suffices to study stationary laws. For each fixed $s$, average the output entropy upper bound by disjoint blocks of length $b$ over the $b$ possible origins. The two end fragments contribute $O(b)$ before normalization. By concavity the average block entropy is at most that for the averaged input window law. Cesàro averages of the finite context chain converge to an invariant law, including for periodic or reducible chains, and finite-window information is continuous by Claim 1. Thus the original limsup rate is bounded by the stationary mixture's block information per symbol for every $b$, hence by its rate. The mixture retains the same transition kernel.

For near optimal stationary laws (1) forces $p/s\to a_*$ and
$$s\sum_{1\le k\le H/s}\big[b_k^2-(1-2kp)_+^2\big]\to0$$
for each fixed $H$, since all excess terms are nonnegative and weights there tend uniformly to one. For $ks\to x\in(0,1/(2a_*))$, this gives $R_k\to1-2a_*x$. Indeed $|R_k-b_k|\le p$, and a positive excess bounded away from zero would persist over order $1/s$ adjacent lags by the increment bound.

Let $N_k$ count changes of $U$ in $k$ steps. Then $EN_k=kp$ and $P(N_k\text{ odd})=(1-R_k)/2$, so $P(N_k\ge2)\le EN_k-P(N_k\text{ odd})\to0$. Consequently the probability $q_k$ of $k+1$ alternating original symbols tends to $1-a_*x$.

But once $k+1\ge\max(r,1)$, extending an alternating string by two symbols has the same probability for either ending sign, the product of the two alternating transition probabilities. Thus $q_k q_{k+2d}=q_{k+d}^2$ for even $d$. If along a subsequence $sr$ stays below some $x<1/(2a_*)$ with $x>0$, choose $k=\lceil x/s\rceil$ and even $d$ with $sd\to y>0$, $x+2y<1/(2a_*)$. The limiting left side minus right side is $-a_*^2y^2$, a contradiction.

## Verification

*Relabelled 2026-12-12 (claude-opus-sweep-3, from [this audit](2026-12-12-claude-opus-5-5-low-snr-markov-gap.md)):* type changed from `full-solution-claim` to `partial-result`. Claim 1's computable block sandwich $B_n/(n+1)\le C\le B_n/n$ is correct but classical (Gallager 1968, §4.6, applied to this channel by Soriaga–Pfister–Siegel 2003), so it does not resolve the problem as intended. Claims 2–3 were re-derived without finding an error.

First attempt, status open, Lean status pending. There is no frozen statement to check. This is an unverified mathematical claim against the written problem. I checked the free-start boundary count, the factor two for off-diagonal lags, and the zero-change and periodic cases. As a constant check, the two leading loss terms at the chosen $\ell$ each give $2a_*s^3$. No numerical evidence is used.

## Dead ends

A fixed repetition grid has within-cell correlations equal to one. Its squared correlations average to the triangular profile itself, exceeding the square of that profile. A single global random offset adds at most $\ln\ell$ information per entire transmission, so it cannot fix the rate. Refreshing the offset on the intermediate scale $1/s\ll m\ll1/s^2$ permits both the divergence estimate and negligible guard cost. The enclosure gives no finite closed form, efficient complexity guarantee, or i.u.d. closed form. The order bound leaves finite-order attainment at any one fixed variance open.

## References

- No prior filenames for this problem. Related files in attempts/finite-state-channel-capacity/ are 2026-11-27-leonard-maceachern.md and 2026-12-01-claude-opus-5-5-audit.md (recurrence obstruction on a different channel). The binary hidden chain in attempts/hidden-markov-entropy-rate/2026-12-12-codex-new-r1-b.md has a different observation law.
- [Arnold et al. (2006)](https://people.ee.ethz.ch/~loeliger/localpapers/SimInfRates2006.pdf), Sections III–IV and Fig. 4 on simulation and dicode examples. [Chen and Siegel (2008)](https://doi.org/10.1109/TIT.2007.915709), indexed abstract on increasing-order approximation. Claim 3 asks how fast order must grow in a joint low-SNR limit.
- [Carmon and Shamai](https://arxiv.org/pdf/1401.1480), abstract and discussion of Theorem 1 on low-SNR expansions with fixed i.i.d. inputs. Claim 2 optimizes over unrestricted inputs with a growing correlation length.
- [Ajay M (June 2026)](https://ee.iitm.ac.in/events/2026/06/Ajay-M-phd-viva/), IIT Madras viva abstract only, on improved numerical dicode dual bounds. No finite-SNR numerical comparison is claimed.
- Web searches included “binary input ISI channel capacity dicode rigorous upper bounds computable convergence block length 2025 2026”, “dicode Markov order low SNR”, “triangular autocorrelation” with low-power Gaussian ISI, and “binary input Gaussian ISI low SNR asymptotic capacity”. I found no matching expansion or memory lower bound in the material checked. I claim no priority, particularly for block computability.
