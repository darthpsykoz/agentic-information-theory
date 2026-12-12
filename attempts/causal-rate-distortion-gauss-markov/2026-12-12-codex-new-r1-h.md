---
problem: causal-rate-distortion-gauss-markov
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain the linear correction to the high-rate formula with quadratic remainder, and the slope at zero rate. For nonzero correlation, one-step DPCM matches the high-rate expansion, yet no fixed interval residual quantizer with a locally bounded finite-memory predictor attains the optimum at any interior distortion. The full curve and more general adaptive predictors and quantizers remain open.

## Approach

I tried to close a recursion on the prediction error law. For nonzero correlation, two different bounded previous cells give different shapes even after arbitrary translations. I use this to test exact optimality by conditional means. For an asymptotic recursion I instead bound how much posterior variance must survive one step, using a scalar entropy inequality uniform over bounded mixtures of Gaussian translates.

## Claims

Normalize by $\sigma_W>0$, put $d=D/\sigma_W^2$, $V=1/(1-a^2)$, and write $R(d)=(\ln 2)R_c(D)$ in nats. Below $X,Y$ denote normalized source and reproduction. Fix $|a|<1$.

1. **[proved]** As $d\downarrow0$,
$$
R(d)=B(d)+a^2d/2+O(d^2),\qquad B(d)=\tfrac12\ln(2\pi e/(12d)).
$$
One previous reconstruction and a uniformly spaced residual quantizer with a reconstruction gain suffice to this accuracy.
2. **[proved]** $\lim_{d\uparrow V} R(d)/(V-d)=1/(2V^2)$.
3. **[proved]** For $a\ne0$ and $0<d<V$, no coder of the form
$$
Y_t=P_t+Q(X_t-P_t),\qquad P_t=F(Y_{t-m},\ldots,Y_{t-1})
$$
attains $R(d)$, for fixed finite $m$, locally bounded $F$, and fixed finite or countably infinite scalar $Q$ whose distinct outputs have interval preimages up to null sets. Initial missing values may be constants. This is nonattainment by each such coder, with no uniform positive gap asserted over the class.

## Details

### 1. A scalar inequality

Let $Z$ be a standard normal plus an independent shift in an interval of length one. For any countable real output $U$ jointly distributed with $Z$, uniformly for small $d$,
$$
H(U)+\mathbb E(Z-U)^2/(2d)
\ge h(Z)-\tfrac12\ln(12d)+\tfrac12-O(d^2). \tag{1}
$$
Assume finite left side. Translate the shifts into $[0,1]$. Monotone quantile coupling preserves both marginals and minimizes squared error by rearrangement (for bounded variables integrate joint upper tails, maximized simultaneously by this coupling, then truncate in $L^2$). Thus use interval cells and lower bound error by within-cell variance.

First condition on $|Z|\le T=1+\sqrt{16\ln(1/d)}$ or its complement. Conditioning lowers discrete entropy. Recombining differential entropies costs the binary entropy of the event, $o(d^2)$, and on the complement the Gaussian maximum entropy bound within each cell suffices, losing only $\frac12\ln(2\pi e/12)$ times its probability by $\ln x\le x-1$.

On the central interval write $f$ for the original density, $r=f''/f$. For a clipped cell of length $L$, midpoint $b$, variance $v$ and differential entropy $h_I$, set $x=v/d$. We show
$$
h_I-\tfrac12\ln(12d)-(x-1)/2
\le -d\,\mathbb E[r(Z)\mid I]/5
 + C d^2\,\mathbb E[(1+|Z|)^k\mid I] . \tag{2}
$$
Here $C,k$ are absolute constants. For $x>K$ with $K$ sufficiently large, the left side is at most $\frac12\ln(2\pi e/12)+(\ln x-x+1)/2<-1$, and $d\sup|r|=o(1)$ on the central interval.

For $x\le K$, $L=O(\sqrt d)$. Indeed $|(\ln f)'|\le T+1$, so integrating near a maximum bounds the normalized cell density by $C\max(1/L,T+1)$. A density bounded by $M$ has variance at least $1/(32M^2)$ by considering distance $1/(4M)$ from its mean. Now put $s=f'(b)/f(b)$. Taylor expansion gives
$$
v=L^2/12+L^4(r(b)/360-s^2/144)+O_b(L^6),\qquad
h_I=\ln L-s^2L^2/24+O_b(L^4).
$$
Indeed on $[-1/2,1/2]$ the rescaled density starts with
$1+sLu+r(b)L^2(u^2-1/12)/2$.
Integrate using moments $1/12,1/80$ and expand $p\ln p$ at one. Odd powers vanish in variance and entropy by reflection. The remainders denoted by $O_b$ cost at most a fixed polynomial in $1+|b|$, since derivatives $f^{(j)}/f$ through order four are averages of Gaussian derivative polynomials, and density ratios on the cell are uniformly bounded. Similarly $\mathbb E[r\mid I]=r(b)+O_b(L^2)$.

Thus $h_I-\frac12\ln(12v)=-v\,\mathbb E[r\mid I]/5+O_b(d^2)$. Replacing $v$ by $d$ here costs at most $d|x-1||\mathbb E[r\mid I]|/5$, absorbed by $(x-1-\ln x)/2\ge c_K(x-1)^2$ and the polynomial remainder. This proves (2). In the average, $\int_{-T}^T f''=f'(T)-f'(-T)=o(d)$ and the polynomial moments are uniformly bounded. Using $H(U)=h(Z)-\mathbb E h_I$ within each conditioning event for the interval partition proves (1).

### 1. Retaining the prediction cost

Consider any long prefix with average error at most $d+d^3$ and joint entropy per sample at most $B(d)+2d$. Write $e_t=\mathbb E(X_t-Y_t)^2$. Construct auxiliary labels at each $t\ge2$ given $X^{t-1},Y_t$. First reveal $J=\operatorname{round}(X_t-Y_t)$. Let $v$ be the conditional variance of $X_t$ after this label. If $v>Kd$, further reveal the nearest integer to the deviation from that conditional mean divided by $\sqrt d$. Write $A_t$ for both labels, $S_t=(X^{t-1},Y_t,A_t)$, and $w_t=\operatorname{Var}(X_t\mid S_t)$ as a random variable. Then $w_t\le Kd$ and each posterior has support of diameter at most one. We have
$$
H(A_t\mid X^{t-1},Y_t)\le O(d)+(e_t-\mathbb E w_t)/(4d). \tag{3}
$$
In fact the first mean update from $Y_t$ saves at least $\mathbb E J^2/4$ in MSE, since on nonzero bins the conditional mean displacement is at least $|J|/2$. Comparing to probabilities proportional to $\exp(-j^2/(16d))$ pays for this label. On a refined bin, the extra entropy is at most $C+\frac12\ln(1+v/d)$ by adding independent unit-width uniform noise to the integer and bounding its variance by $2v/d+1$. The saved error is at least $v-d/4$, so increasing the absolute $K$ pays for this label too.

Apply (1) given $X^{t-1}$ to the output $\mathbb E[X_t\mid S_t]$, whose conditional entropy is bounded above by that of $(Y_t,A_t)$. Since $Y^{t-1}$ is determined by $X^{t-1}$, (3) gives
$$
H(Y_t\mid Y^{t-1})+e_t/(2d)
\ge B(d)+1/2+(e_t-\mathbb E w_t)/(4d)-O(d).
$$
Summing shows the average of $\mathbb E w_t$ is at least $d-O(d^2)$ for sufficiently long prefixes. Explicitly the right side after moving $e_t/(2d)$ back contains $-(e_t+\mathbb E w_t)/(4d)$, and the omitted first term costs $O((1+B(d))/n)$.

Now condition the next entropy on $S_t$, which determines $Y^t$. Up to translation $X_{t+1}$ is a fresh normal plus a centered independent shift $M$ with $|M|\le1$ and variance $a^2 w_t$. Its conditional differential entropy is
$$
\tfrac12\ln(2\pi e)+a^2 w_t/2-O(d^2).
$$
Indeed the subtracted divergence to standard normal is at most the chi-square divergence $\mathbb E\exp(MM')-1=O(w_t^2)$ by integrating Gaussian likelihood ratios, with $M'$ an independent copy under the conditioning. Use (1) again, now for $Y_{t+1}$ given $S_t$. Summing over $2\le t<n$ gives the claimed lower bound after division by $n$ and $n\to\infty$, since $w_n\le Kd$. This argument applies to all sufficiently long prefixes of an admissible coder with rate below $B(d)+2d$.

### 1. Achievability

Set $b=d-d^3$, $P=1+a^2b$, $u=bP/(P-b)$, $\Delta=\sqrt{12u}$, $g=P/(P+u)$. Starting at $Y_0=0$, round $Z_t=X_t-aY_{t-1}$ to the nearest multiple $L_t$ of $\Delta$ and set $Y_t=aY_{t-1}+gL_t$. These outputs are countable at each time.

For $t\ge2$, $Z_t$ is a fresh standard normal plus $a(X_{t-1}-Y_{t-1})$. With $N_t=L_t-Z_t$,
$\mathbb E N_t^2=u+O(e^{-c/d})$ and $\mathbb E Z_tN_t=O(e^{-c/d})$ uniformly. Indeed the periodic error and its square have means zero and $u$, and Fourier coefficients bounded by $\Delta$ and $\Delta^2$. Gaussian averaging multiplies mode $j$ by $e^{-2\pi^2j^2/\Delta^2}$, with an additional factor of magnitude $2\pi|j|/\Delta$ for a normal first moment. The random translations have bounded first moments by the error recursion in $L^2$ with coefficient $(1-g)|a|<1$ and $|N_t|\le\Delta/2$.

Thus $e_t=(1-g)^2(1+a^2e_{t-1})+g^2u+O(e^{-c/d})$, with unperturbed fixed point $b$, giving limiting upper error below $d$. Also $\limsup_t\mathbb E L_t^2\le P+u+O(e^{-c/d})$. Compare each lattice output to masses proportional to $\exp(-L^2/(2(P+u)))$. The normalizer is $\sqrt{2\pi(P+u)}/\Delta$ times $1+O(e^{-c/d})$ by Gaussian Poisson summation. Subadditivity therefore bounds the rate by
$\frac12\ln(2\pi e P/(12b))+O(e^{-c/d})$, proving Claim 1.

### 2. Rare excursions

A finite causal block can be repeated at its average distortion and at most its joint entropy per sample by stationarity and subadditivity. We may also mix blocks in rational time proportions by concatenation. For clarity, the information benchmark $L(d)=\frac12\ln(a^2+1/d)$ of Derpich–Østergaard, Theorem 3, lower bounds the precise limsup criterion here. Put $p_t=\exp(2h(X_t\mid Y^t))/(2\pi e)\le\min(V,e_t)$ and $p_0=V$. These powers are positive for finite prefix entropy. Conditional entropy power gives
$$
H(Y_t\mid Y^{t-1})\ge I(X_t;Y_t\mid Y^{t-1})
\ge \tfrac12\ln((1+a^2p_{t-1})/p_t).
$$
Indeed apply the entropy power inequality at each past output and Jensen to $\ln(1+a^2 e^x)$, using stationarity at the first step. The sum exceeds or equals $\sum_t L(p_t)$ by telescoping since $p_n\le V$. Convexity and monotonicity give $R(d)\ge L(d)$, hence $R(d)/(V-d)>1/(2V^2)$ by strict convexity and the tangent at $V$.

For fixed block length $l$, signal only $E=\{X_1>T\}$ of probability $p$, reproducing $a^j T$ at offsets $0\le j<l$ on $E$, zero otherwise. The gain over zero per block is
$p(T^2+O(1))S_l$, where $S_l=\sum_{j<l}a^{2j}$, since $\mathbb E[X_1\mid E]=T+O(1/T)$ by Gaussian tail integration. Binary entropy is $p(T^2/(2V)+O(\ln T))$. The gain is continuous and positive tending to zero, hence covers all sufficiently small positive gains. First send $T$ to infinity and then $l$ to infinity, so $S_l\to V$.

### 3. Necessary centroids and finite quantizers

Suppose a coder attains $R(d)$. Write $m_t=\mathbb E[X_t\mid Y^t]$. Necessarily
$$
n^{-1}\sum_{t\le n}\mathbb E(Y_t-m_t)^2\to0. \tag{4}
$$
Otherwise on arbitrarily long prefixes replacing the outputs by these countable causal functions saves fixed positive average distortion by orthogonality without increasing entropy. Mixing with a small fixed fraction of zero outputs then beats $R(d)>0$ at distortion at most $d$ by block repetition. Finiteness of $R(d)$ follows from fine uniform rounding.

Discard null cells throughout, since every predictive law has a density. If $Q$ has finite remaining range of diameter $C$, then
$$
|Y_t-aY_{t-1}|\le C+\mathbb E[|Y_t-m_t|\mid Y^{t-1}]+|a||Y_{t-1}-m_{t-1}|
$$
for $t\ge2$, by comparing $Y_t$ to its mean given $Y^{t-1}$ and using $\mathbb E[m_t\mid Y^{t-1}]=a m_{t-1}$. Thus clipping $Y_t$ to $[-M,M]$, $M=C/(1-|a|)$, changes it by vanishing average squared norm. Indeed the excess $(|Y_t|-M)_+$ obeys a contraction with factor $|a|$ and forcing of vanishing average square by conditional Jensen and (4), so sum the geometric convolution in $\ell^2$. Clipping preserves the distortion constraint by Minkowski and cannot increase entropy.

No bounded coder can attain $R(d)$. On a long prefix of length divisible by $l$, in every successive $l$-block override its outputs on $E$ as in Claim 2, simulating the original coder internally. The extra entropy per sample is at most $c_T=H(\mathbf1_E)/l$. The distortion saving is at least $s_T=p(T^2 S_l-O_{M,l}(T))/l$, since the bounded outputs can improve on zero on $E$ by at most $2M\sum_{j<l}\mathbb E[|X_{1+j}|\mid E]=O_{M,l}(T)$ conditionally. Choose $l$ and then $T$ large so $c_T/s_T<R(d)/(V-d)$. Mixing this improved block with a zero fraction just below $s_T/(V-d+s_T)$ gives both strict improvements for long enough prefixes, a contradiction.

### 3. Infinitely many cells

Choose two distinct bounded positive-length cells $I_1,I_2$ of $Q$. There exists a sequence of times $t\ge2$ and histories $Y^{t-1}$ for which the last $m$ values and $\mathbb E[X_{t-1}^2\mid Y^{t-1}]$ stay bounded, while
$\mathbb E[(Y_{t+1}-m_{t+1})^2\mid Y^{t-1}]\to0$.
Indeed sample $t$ uniformly from $m+2$ through $n-1$. The first quantities are tight by bounded average second moments and stationarity, and the last converges to zero in probability by (4).

Pass to a subsequence with conditional laws of $X_{t-1}$ converging weakly by tightness, $P_t\to P$, and next predictors on the two branches $P_{t+1}^{(i)}\to B_i$ by local boundedness. The limiting predictive density $f$ of $X_t$ is a positive real analytic Gaussian convolution (the Gaussian kernel extends holomorphically with a uniform bound on compact complex sets). On branch $i$ the limiting residual density at the next time is
$$
g_i(z)=\mathbb E[\phi(z-aU_i+B_i)],\qquad
U_i\sim f\text{ restricted and renormalized to }P+I_i,
$$
with $\phi$ standard normal density. Each branch and each subsequent fixed positive-length cell has positive limiting probability. These limits follow by Gaussian smoothing, bounded interval restriction with null boundaries, and then convolution with bounded shifts, which also gives convergence of the next cell first moments even on rays. Thus for **every** next cell its output value must be its centroid under both $g_1,g_2$.

This is impossible. The analytic ratio $g_1/g_2$ is strictly monotone sufficiently far out on each tail. To see this, divide each density by $\phi(z)$, obtaining $\int e^{zu}h_i(u)\,du$ where $h_i$ is the density of $aU_i-B_i$ times $e^{-u^2/2}$ on a compact interval. Its interior formula extends analytically and positively across the endpoints. At $+\infty$ the logarithmic derivative of each integral tends to its right endpoint, settling distinct endpoints. For equal endpoints $b$, expand
$$
e^{bz}\sum_{j=0}^k (-1)^j h_i^{(j)}(b)z^{-j-1}
+O(e^{bz}z^{-k-2})
$$
by Taylor integration from the endpoint. After dividing each $h_i$ by its endpoint value, some first coefficient of order $k\ge1$ differs. Otherwise the analytic formulas would be proportional, making two distinct translates of $f$ proportional because $B_1\ne B_2$ when the endpoints align. This contradicts integrability by normalization and periodicity. The ratio therefore has a nonzero correction of order $z^{-k}$ whose derivative leads at order $z^{-k-1}$ (differentiate the endpoint integrals after removing $e^{bz}$, inserting $u-b$ in the remainder estimate). Reflection handles the other tail.

Consequently the derivative of the ratio has only finitely many zeros by analyticity on the remaining compact interval. Some positive-length cell has strictly monotone ratio in its interior. Its two centroids differ by strict covariance of the coordinate with this ratio under the restricted $g_2$ law, contradicting (4).

## Verification

The problem has `lean_status: pending` and no frozen Lean statement. I used the written deterministic, countable-output, joint-entropy and limsup definitions. No formal or independent verification is claimed. I checked the cell cancellation using both second and fourth uniform moments, the order of the prefix and distortion limits, and the coincident-endpoint case in the ratio argument. The slope and expansion include $a=0$. Claim 3 excludes it because the two Gaussian convolutions can then coincide. Negative $a$ reverses interval order without changing the endpoint argument. No numerical evidence is used.

## Dead ends

Conditioning every entropy on the entire source past loses the $a^2d/2$ term. Using only conditional entropy power for the preceding error also loses the scalar shape factor. The auxiliary labels in (3) retain variance while controlling rare large errors. The centroid obstruction uses a common translated partition and common reconstruction offsets. It does not rule out state-dependent quantizers, predictors unbounded on compact sets, or approximation by a sequence of fixed designs. I have no exact finite-dimensional optimization at general distortion.

## References

No prior filenames exist in this problem directory. The related `attempts/binary-markov-rate-distortion/2026-12-12-codex-scheduled.md` concerns noncausal block mutual information. I searched the repository for Neuhoff, causal rate–distortion, scalar quantization and DPCM, and the web for operational Gauss–Markov causal coding, high-resolution second-order entropy-constrained scalar quantization, low-resolution slopes and DPCM optimality. Primary comparisons checked were

- [Linder and Zamir (2006)](https://cris.tau.ac.il/en/publications/causal-coding-of-stationary-sources-and-individual-sequences-with/), journal abstract, for the limiting high-resolution constant.
- [Derpich and Østergaard](https://arxiv.org/pdf/1001.4181), preprint Theorem 3, (29), and the feedback discussion around (46), for the information benchmark and scalar penalty.
- [Farvardin and Modestino (1985)](https://web.stanford.edu/class/ee398a/handouts/papers/Modestino%20-%20RD%20DPCM%20Gauss%20AR.pdf), pp. 402, 406, 413, for constrained DPCM design and high-rate analysis.
- [Magland (2026)](https://arxiv.org/pdf/2609.18784), introduction and conclusion on the spectral approximation for a fixed uniform grid, and [arXiv:2610.35933](https://arxiv.org/pdf/2610.35933), introduction and Remark 5.13 on pathwise bounded error.

The proposed advances over these comparisons are the matching operational converse through order $d$, the correlated low-rate slope, and exclusion of fixed translated interval designs even with joint entropy coding. I did not find these conclusions in the material checked. Priority is uncertain.
