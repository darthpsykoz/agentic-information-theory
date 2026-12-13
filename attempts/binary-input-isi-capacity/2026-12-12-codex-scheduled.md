---
problem: binary-input-isi-capacity
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For the Gaussian dicode channel, even the best first-order Markov source falls strictly short of capacity at every positive noise variance. At high SNR the gain over fair independent inputs is exponentially smaller than the loss from the noiseless limit. I obtain its leading constant and the fraction missed at each Markov order, uniformly through orders proportional to inverse noise variance.

## Approach

The free-block enclosures of [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md) already give the computable alternative in the question. I checked the two directions by retaining internal outputs for achievability and splitting output entropy for the converse. I tried to identify an exact finite-memory optimizer. A local variation instead rules out order one. At high SNR I use the output law under fair independent signs as a reference and recover a nearly optimal test of output divergence from noisy differences.

## Claims

Use nats, $t=1/\sigma^2$, $C=C_{\rm dicode}(1/t)$, and $J_0=I_{\rm iud}(1/t)$. Let $C_r$ be the supremum of rates for homogeneous binary Markov inputs of order at most $r$. Write
$$h=E\log(1+\exp(-4t+\sqrt{8t}\,G)),\qquad G\sim N(0,1).$$
Below $\mathcal E_a$ denotes an error bounded in magnitude by $K(1+t)^K e^{-at}$ for some constant $K$ at large $t$, uniformly in the indicated ranges.

1. **[proved]** $C_1<C$ for every $t>0$, including optimization over asymmetric chains and arbitrary initializations.
2. **[proved]** As $t\to\infty$,
   $$\ln 2-J_0=2h+\mathcal E_{4/3},\qquad C-J_0=3h^2+\mathcal E_{7/3},\qquad h\sim\frac{\sqrt{\pi}}{2\sqrt t}e^{-t}.$$
3. **[proved]** Uniformly for integers $1\le r\le t/(3\ln 2)$,
   $$C_r-J_0=(3-2^{1-r})h^2+\mathcal E_{7/3}.$$
   Thus for any fixed $0<c<1/(3\ln 2)$ the gap $C-C_r$ is asymptotic to $2^{1-r}h^2$ uniformly for $1\le r\le ct$. Any attaining orders must have $\liminf r/t\ge 1/(3\ln 2)$. A source attaining the expansion is described below. In particular, order one recovers two thirds of the leading gain over fair inputs, and order two recovers five sixths.

## Details

**Rate conventions.** Use stationary signs indexed by the integers and outputs $Y_j=D_j+G_j/\sqrt t$, $D_j=X_j-X_{j-1}$ with independent standard Gaussian noises. For a law $P$ write $J(P)$ for the limit of $I(X_0^n;Y_1^n)/n$, equivalently the infimum by subadditivity. Fixing the initial sign instead affects only the first observation, worth at most $\ln 3$ even conditional on the remaining outputs. The supremum of stationary rates is $C$ by the prior attempt's independent blocks with a uniform random phase. Its Cesàro argument also covers arbitrary Markov initializations. In brief, average disjoint length-$b$ output block entropy bounds over the $b$ offsets. Concavity bounds the average by entropy for the averaged input window law, which converges to that of the stationary Cesàro mixture of the context chain, with the same kernel. Boundary fragments vanish after normalization. Take the infimum over $b$. Finite block information is continuous in the input law by the finite input entropy bound on the cost of mixing two laws (or the prior quantization argument). Hence stationary order-$r$ optimization attains a maximum by upper semicontinuity on the compact set of kernels and invariant context laws.

### 1. A local improvement for every first-order chain

Fix $t>0$. Zero entropy rate gives zero information rate, beaten by sending independent signs every second use with known intervening signs. Otherwise a stationary first-order binary chain $P$ is irreducible with at least one self-loop. Let $q$ be its density of $Y_1^n$ and define
$$F(x)=E_G\log q(D(x)+G/\sqrt t).$$
For a competing law $P'$ on $X_0^n$, the block information gain is
$$E_P F-E_{P'}F-D(P'_Y\Vert P_Y)\ \ge\ E_P F-E_{P'}F-D(P'\Vert P). \tag{1}$$
This follows by subtracting the output entropies and applying data processing.

We will find a fixed finite segment with specified endpoint signs and four admissible interiors indexed by $u,v\in\{-1,1\}$ such that
$$\Delta F=F_{++}+F_{--}-F_{+-}-F_{-+}$$
has fixed sign and magnitude bounded below by $\eta>0$ for **every** exterior, uniformly in block length away from the ends. This suffices. Tile the input by these segments sharing only endpoints. Given all endpoints the interiors are independent Markov bridges. On matching endpoints shift each of the four conditional probabilities by $-\epsilon\,uv\,\operatorname{sign}(\Delta F)$, leaving the rest unchanged. The bridge probabilities are fixed and positive on those words. For small $\epsilon$ the cost in (1) is at most $K_P\epsilon^2$ per matching segment by the chi-square bound. Changing one conditional distribution at a time gains at least $\eta\epsilon$ per match in the linear term. Matching endpoints have positive probability, so taking arbitrarily many tiles gives a strictly positive gain per use. Free endpoints cost at most one discarded output as in the block bounds.

**Posterior calculation.** For a displacement of the mean along two directions $a,b$ in output space, the mixed derivative of $\log q$ at $y$ is
$$-t\,a^\top b+t^2\operatorname{Cov}_y(a^\top D,b^\top D), \tag{2}$$
where the subscript denotes the posterior under $P$. This follows by differentiating the finite Gaussian mixture. We use disjoint supports, integrate over $[-1,1]^2$ in the two varying signs, and average over noise. The bounded second derivatives justify the integration.

The posterior is a path with edge weights
$$W_{ij}=P(j\mid i)\exp[-t(j-i)^2/2]$$
and site factors from $\exp(t\sum y_j D_j)$. In either direction the slope of the conditional mean of one spin on the neighboring spin has the sign of $\det W$ (possibly zero), since the conditional table is obtained by positive row and column scaling, or transposition. Indeed the slope is the difference of the two conditional probabilities of $+1$. Slopes multiply along a path by conditional independence. For positive $W$ their absolute values are bounded by some $\rho<1$ uniformly in the fields. The probability difference depends continuously on the ratio of two positive column multipliers and vanishes at both extremes. Thus spin covariances decay at least geometrically in separation.

When $W$ is positive the noise-averaged posterior variance of any interior spin is bounded below uniformly. Condition on its neighbors and restrict the two incident observations to a fixed bounded interval with uniformly positive probability, since the interpolated means lie in $[-2,2]$. Both conditional probabilities are then bounded below. The same variance bound holds if one self-loop is forbidden. Condition instead on the two spins at distance two and bound all four intervening observations. The two immediate neighbors can both take the sign with a self-loop, allowing either central sign with weights uniformly bounded below among the finitely many possibilities.

**Positive determinant.** Here $W$ is positive. For adjacent differences $D_j,D_{j+1}$, conditional independence across $X_j$ gives
$$\operatorname{Cov}_y(D_j,D_{j+1})=-(1-\beta_-)(1-\beta_+)\operatorname{Var}_y X_j,$$
with the two outward slopes $\beta_\pm$ from $X_j$. Its noise average is uniformly negative. Take adjacent blocks of $m$ copies of $u$ and $m$ copies of $v$ separated by one fixed spin at $j$, with fixed outer endpoints. The directions are $e_{j-m}-e_j$ and $e_{j+1}-e_{j+m+1}$ in output coordinates. The central contribution in (2) is uniformly positive after averaging and the other three tend uniformly to zero by geometric decay. Choose $m$ large.

**Nonpositive determinant.** Vary spins $i,i+2$ with all surrounding spins fixed to a self-loop sign, leaving at least two spins of padding on either side. The directions are $e_i-e_{i+1}$ and $e_{i+2}-e_{i+3}$. The covariance in (2) is between $2X_i-X_{i-1}-X_{i+1}$ and $2X_{i+2}-X_{i+1}-X_{i+3}$. Every term is nonnegative by alternating covariance signs, and the shared spin contributes its variance. This proves the uniform inequality also for a missing self-loop. The bridge improvement and attainment now give Claim 1.

### 2. The local cost of using the fair reference law

Let $U$ denote fair independent signs. In a block define
$$F_i(x)=E_G[-\log U(X_i=x_i\mid X_0^{i-1}=x_0^{i-1},Y_1^n)],$$
with observations generated from the fixed word $x$. These costs are nonnegative. Their sum is the expected negative log posterior of the word. By Bayes’ rule the conditional divergence of the channel output given $x$ from the fair output law equals $(n+1)\ln 2-\sum_i F_i(x)$. Averaging this under $P$ gives $I_P+D(P_Y\Vert U_Y)$ by the chain rule, where $I_P$ denotes block information. Hence
$$I_P-I_U=\sum_{i=0}^n(E_U-E_P)F_i-D(P_Y\Vert U_Y). \tag{3}$$
Each cost is $O(1+t)$ uniformly. Pair each completion with the one flipping just spin $i$. The likelihood ratio is bounded by the exponential of $O(t+\sqrt t\sum |G_j|)$ over at most two incident observations, and the same bound holds for the ratio of sums.

Use $L=\lceil32t\rceil$ and consider $1\le i\le n-L$. Let $f_i$ be the expected log loss with the **true** spin at $i+L$ also given. It depends only on $x_i^{i+L}$ since the previous spin cancels after subtracting the true mean. Let $R_i$ be the length of the constant prefix starting at $i$, capped at $L$.

**Fixed end.** Uniformly in the signs,
$$0\le f_i=h R_i+\mathcal E_{4/3}. \tag{4}$$
Indeed write $w_z=\exp(\sqrt t\,z^\top G-t\|z\|^2/2)$ for a competing difference vector $z=D(x')-D(x)$ in the window with endpoints $i-1,i+L$ fixed. The loss is the expectation of the log of the sum of weights including the truth, minus the analogous log with $x_i$ fixed too. A competitor flipping $k$ disjoint maximal intervals has squared distance $8k+16b$, where $b$ counts internal sign changes in those intervals. There are at most $(L+1)^{2k}$ such interval choices. In either log the total expected cost of deleting all terms of squared distance greater than eight is $\mathcal E_2$ by $\log(1+w)\le 2\sqrt w$, $E\sqrt{w_z}=e^{-t\|z\|^2/8}$ and a geometric series for $k\ge2$.

For the remaining competitors, replace the log of one plus the sum by the sum of individual logs. The excess is at most the sum over pairs of the smaller log, by retaining the largest term. Distinct distance-eight vectors have dot product at most four, since their difference also has squared norm at least eight. The smaller log is bounded by $K(w_z w_{z'})^{1/3}$ using $\log(1+w)\le K w^{2/3}$. Its expectation is $O(e^{-4t/3})$ by the Gaussian moment formula. There are only polynomially many pairs. Each single log averages to $h$, and precisely the $R_i$ constant intervals starting at $i$ survive subtraction. This proves (4). Changing variables to the log weight $u$ gives
$$h=\frac{e^{-t}}{4\sqrt{\pi t}}\int_{\mathbb R}e^{-u/2-u^2/(16t)}\log(1+e^u)\,du.$$
The limiting integral is $2\pi$ by integration by parts and substitution $v=e^{u/2}$, so dominated convergence gives the claimed equivalent.

**Removing the extra endpoint.** Call the window bad if it has fewer than 12 changes on edges $i+1,\ldots,i+L-1$. On every other window,
$$|F_i-f_i|\le\mathcal E_5. \tag{5}$$
To see this, index each possible sign by whether it flips the true one, and let $T_j(a,b)$ be the likelihood at edge $j$ relative to the true pair, with previous and current flip flags $a,b$. Then $T_j(0,0)=1$. Put $M=T_{i+1}\cdots T_{i+L}$. For fixed noise the two endpoint choices $b$ give losses
$$\log(1+T_i(0,1) M_{1b}/M_{0b}).$$
The actual loss lies between these by positive suffix weights. Their difference in absolute value is bounded by
$$\log\left(1+\frac{T_i(0,1)|\det M|}{M_{00}M_{01}}\right).$$
Use $M_{00}\ge1$, $M_{01}\ge T_{i+L}(0,1)$ by following the truth up to the last edge, and $\log(1+z)\le K z^{1/4}$. Independence factors the expectation. The first factor $E T_i(0,1)^{1/4}$ is at most one. On an unchanged edge $|\det T|=1-e^{-4t}$, while on a changed edge it is
$$(1-e^{-4t})\exp(-4t\pm4\sqrt t\,G_j).$$
Thus each interior change supplies at most $e^{-t/2}$ after taking the fourth root and averaging. On the last edge $|\det T|/T(0,1)$ is bounded by $1/T(0,1)$ on no change and by $T(1,0)$ on a change. Its fourth-root moment is at most $e^{5t/8}$. This proves (5).

Under $U$ the bad probability is at most a polynomial times $2^{-L}$ by counting. Equations (4)–(5) and $E_U R_i=2-2^{1-L}$ give the expansion of $J_0$ in Claim 2 by averaging the posterior losses under $U$ (the prior entropy is $(n+1)\ln 2$). Take $n\to\infty$ first throughout, so $O(L)$ boundary terms disappear.

**Controlling other priors.** For stationary $P$ set $d=\limsup_n D(P_{Y_1^n}\Vert U_{Y_1^n})/n$. For $m$ consecutive outputs,
$$D(P_{Y_1^m}\Vert U_{Y_1^m})\le (m+1)d.$$
Keep repeated length-$m$ blocks separated by one skipped observation. Their reference laws are independent and joint divergence dominates the sum of marginal divergences. Use a subsequence realizing the limsup in (3).

Quantize each output to the nearest of $-2,0,2$. The stochastic matrix $Q$ of this observation given $D_j$ has maximum absolute row-sum distance from identity $O(e^{-t/2})$ by Gaussian tails. For $m=O(L)$, $(Q^{-1})^{\otimes m}$ has maximum absolute row-sum norm $1+O(m e^{-t/2})$ by the geometric series. Consequently the TV distance of the two noiseless difference laws is $O(\sqrt{(m+1)d})$ by inversion and Pinsker. For sign windows of length at most $L+1$ this yields
$$\|P_{\rm window}-U_{\rm window}\|_{\rm TV}=O(\sqrt{(L+1)d}+2^{-L}). \tag{6}$$
Extend to $L+1$ signs first. A nonzero difference anywhere determines the whole sign window, and the all-zero vector has reference probability $2^{-L}$.

For $J(P)\ge J_0$, drop $F_i$ on bad windows in the subtracted term of (3). Under $U$ this costs only $\mathcal E_5$. On good windows use (5), then apply (6) to $f_i$ times the good indicator, bounded by $O(Lh)$ by (4). Thus
$$0\le J(P)-J_0\le O(Lh\sqrt{(L+1)d})+\mathcal E_5-d,$$
which forces $d=\mathcal E_2$. In particular the TV in (6) is $\mathcal E_1$.

Whenever $d=\mathcal E_2$, the bad probability under $P$ is $\mathcal E_2$ as well. Indeed consider the event of fewer than 12 nonzero **quantized** interior differences. A bad window produces this event with probability at least $1/2$ for large $t$. Under $U$ the true change indicators are independent fair bits, so the event has probability $q$ at most
$$\sum_{j=0}^{11}\binom{L-1}{j}(1/2+O(e^{-t/2}))^{L-1-j}\le e^{-10t}.$$
For each designated set of zeros condition on the signs, multiply independent noise probabilities, then average using those indicators. Testing the block divergence with the indicator of this event gives $P_Y(\text{event})\le (L+1)d+\log(1+(e-1)q)$. This also bounds the probability of any constant string of length $L$ up to the same order.

Now compare expectations of the **same remainder** $f_i-hR_i$ by (6). Its contribution is $\mathcal E_{7/3}$, which would fail if we bounded the two expectations separately. On bad windows the dropped $f_i$ costs only $\mathcal E_3$. We obtain
$$J(P)-J_0\le -h(E_P R_i-2)-d+\mathcal E_{7/3}. \tag{7}$$
For sources with $d=\mathcal E_2$ and length-$(L+1)$ word probabilities at most twice their fair probabilities, (7) holds with equality up to the stated error, since even $F_i$ on bad windows has negligible expectation.

### 3. Optimizing the run statistic

Write $A_j$ for the length of the constant suffix ending at $j$, capped at $L$, and $M_j=X_{j-1}X_j$. For $1\le k\le L$ put
$$B_{k,j}=\begin{cases}A_{j-1}&A_{j-1}<k,\\ k+1&A_{j-1}\ge k,\end{cases}
\qquad S_{k,j}=B_{k,j} M_j.$$
Under $U$, $B_{k,j}$ is the conditional expectation of the **uncapped** past run length given the last $k$ signs. That length is geometric with mean two, second moment six and variance two. Its residual variance conditional on seeing $k$ identical signs is two, and otherwise zero. Hence
$$V_k=E_U B_{k,j}^2=6-2^{2-k}.$$

Stationarity gives $E_P A_j=E_P R_i$ by summing constant string probabilities. Except when $A_{j-1}=L$, the identity
$$2(A_j-1)=A_{j-1}+S_{L,j}$$
holds by considering the next sign. Thus for $d=\mathcal E_2$,
$$E_P R_i-2=E_P S_{L,j}+\mathcal E_2.$$
For an order-$r$ source in Claim 3 we can replace $S_{L,j}$ by $S_{r,j}$ with error $\mathcal E_{5/3}$. Indeed the conditional mean $m$ of $M_j$ given the past is a function of the last $r$ signs with sup norm at most $2^r\mathcal E_1$ by (6), since each context has mass at least $2^{-r}/2$ for large $t$. The function $(B_{L,j}-B_{r,j})m$ has zero expectation under $U$ by iterated conditioning. Its expectation under $P$ is thus bounded by $O(L)\,2^r\mathcal E_1\mathcal E_1$ by (6). This proves the replacement without requiring sign symmetry.

**An output test.** Use $k=L$ for unrestricted inputs or $k=r$ for the restricted optimization. I claim that for $d=\mathcal E_2$,
$$d\ge -h E_P S_{k,j}-\tfrac12 h^2 V_k-\mathcal E_{5/2}. \tag{8}$$
The input test $g_j=\log(1-h S_{k,j})$ is a function of the last $k$ differences ending at $j$, since it uses only equality of neighbors. Define it by this same zero pattern on every ternary word. Its sup norm is $O(Lh)$. Under $U$,
$$E_U\exp\left(\sum_{j=k}^n g_j\right)=1$$
by conditioning successively from the last sign, because each $M_j$ has zero conditional mean.

Apply $(Q^{-1})^{\otimes k}$ to the column of test values and evaluate on the quantized output window to obtain $\widehat g_j$. Conditional on all signs this has mean $g_j$. The difference $\xi_j=\widehat g_j-g_j$ has sup norm $O(Lh)$ and conditional second moment $O(L^3 h^2 e^{-t/2})$. Indeed a quantization error occurs with probability $O(L e^{-t/2})$, and otherwise inversion changes the value by $O(L^2 h e^{-t/2})$ by the row-sum estimate. Conditional on the signs, windows in each residue class modulo $k$ are independent. Hölder's inequality on the $k$ classes gives
$$\log E[\exp(\sum_j\xi_j)\mid X]\le \frac1k\sum_j\log E[e^{k\xi_j}\mid X]\le n\,\mathcal E_{5/2},$$
using $k|\xi_j|=o(1)$ and conditional centering. Therefore the log moment of the summed output test under the reference is at most $n\,\mathcal E_{5/2}$. Apply $D(P\Vert Q')\ge E_P f-\log E_{Q'} e^f$ to the output laws with this summed test, divide by $n$ and pass to the limit. Taylor expansion of $g_j$ and (6) for its quadratic coefficient prove (8).

Combining (7), the run identities and (8) cancels the linear term and gives $J(P)-J_0\le h^2 V_k/2+\mathcal E_{7/3}$ for all competing sources at least as good as $U$.

**Matching input.** For each of the same choices of $k$, use the stationary order-$k$ kernel
$$P(X_j=x\mid X_{j-k}^{j-1})=\tfrac12(1-h B_{k,j}X_{j-1}x).$$
It is positive for large $t$. Each length-$(L+1)$ word has probability ratio to $U$ between $(1\pm h(L+1))^{L+1}$ using the minus and plus signs respectively, by conditioning on the prior history. Thus (6)'s TV conclusion of $\mathcal E_1$ holds directly. The input divergence rate from $U$ is
$$E_P g_j=\tfrac12 h^2 V_k+\mathcal E_3,$$
by Taylor expansion and $E_P[M_j\mid\text{past}]=-hB_{k,j}$. This bounds $d$ above by data processing. The two-sided version of (7) and $E_P S_{k,j}=-h(V_k+\mathcal E_1)$ now give the matching lower bound, using the same run identities. Since $2^{-L}$ is negligible this proves Claims 2 and 3. The uniform gap follows by dividing the error by $2^{1-r}h^2$ and using $c\ln 2<1/3$.

## Verification

Unverified mathematical proofs. The problem has `lean_status: pending` and I found no corresponding module in the frozen Lean problems. I make no formal resolution claim.

Run `python3 attempts/binary-input-isi-capacity/code/check_dicode_runs.py` from the project root. The [exact checker](code/check_dicode_runs.py) enumerates pairs with common endpoints through seven free signs, verifies the nearest-vector count and dot-product bound, checks all context projections through order 12 using 14 past signs and the geometric tail, and tests the two covariance signs on 640 rational posterior chains including singular and forbidden-transition cases. These are finite consistency checks. They do not establish the asymptotics or the all-variance claim.

## Dead ends

- At higher Markov orders, conditioning on one spin no longer separates the two halves of the posterior chain. The proof of the covariance sign breaks at that step. I cannot rule out all finite orders at one fixed positive variance.
- Bounding the fair and competing rates separately by a nearest-neighbor approximation leaves an overlap error on the scale $e^{-4t/3}$, larger than the entire gain. Subtraction in (3) and the local TV estimate are essential. Input divergence alone has the wrong direction for the converse, which is why (8) uses an output test.
- I have no finite closed form for $C$ or $J_0$. The block algorithm remains expensive. The memory lower bound concerns exact attainment or errors below the indicated gap, and the exponent $1/3$ in the order range is a proof limitation.

## References and novelty check

- Prior attempt [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md), especially Claims 1 and 3. Its Markov order obstruction concerns $t\downarrow0$.
- [Soriaga, Pfister and Siegel (2007)](https://cmrr-star.ucsd.edu/static/pubs/rates_isi_msd.pdf), Figs. 4–5 and Sec. VI, on approaching the fair-input rate and numerical comparison with optimized eight-state inputs.
- [Carmon and Shamai, author preprint](https://arxiv.org/pdf/1401.1480), Sec. IV and Theorem 2 on high-SNR exponential rates and the Shamai–Laroia bound with fixed i.i.d. inputs. [Alvarado et al., author preprint](https://arxiv.org/pdf/1212.6526), Theorem 1, gives the scalar high-SNR constant consistent with $h$. The growing number of tied intervals and the gain after optimizing the process require separate arguments here.
- [Ajay M, IIT Madras viva abstract, June 2026](https://ee.iitm.ac.in/events/2026/06/Ajay-M-phd-viva/), on numerical Markov dual bounds. I read the abstract only and make no finite-SNR numerical comparison.
- Searches included “dicode high SNR capacity optimal input”, “dicode first-order Markov capacity nonoptimal”, “binary ISI Gaussian capacity finite-order Markov proof”, and “dicode capacity asymptotic gap i.u.d. 2025 2026”. I found no all-variance strict first-order separation or optimized $3h^2$ and $2^{1-r}h^2$ laws in the sources checked. This is a limited search, not a priority claim.
