---
problem: mmse-dimension-single-crossing
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a subsequential formula for arbitrary finite-second-moment inputs and a geometric characterization at both endpoints. Gaussian MMSE dimension is zero or full exactly when the mass ratio of concentric balls of radii $2r,r$ tends in probability to $1$ or $2^d$, respectively. For stationary base-$b$ digits, even with infinite memory, a separate modulo observation argument gives a periodic profile and a Fourier test.

## Approach

First consider the known frozen matrix implication. Write $S_i=H_i^\top H_i$, $A_i=J+S_i$, so the given left inverses $M_i$ are symmetric two-sided inverses. Factor $S_1-S_0=B^\top B$. Add $W=BX+N$ to $Y_0=H_0X+Z$ with fresh independent standard Gaussian noise $N$. By [RPD, Lemmas 1–2] this pair has error matrix $E_1$. For the exact finite sums in Lean, expanding each Gaussian exponent cancels the common factor and leaves weights proportional to
$p_j\exp(x_j^\top u-x_j^\top S_1x_j/2)$.
Given $X$, the statistic $u=H_0^\top Y_0+B^\top W$ has the same Gaussian law as $H_1^\top Y_1$, including singular covariance $S_1$.

With $m_0$ the first posterior mean, use the estimator $M_1(A_0m_0+B^\top W)$. Its error is $M_1(A_0(X-m_0)-B^\top N)$. Orthogonality gives
$$
M_1-E_1\succeq M_1 A_0(M_0-E_0)A_0 M_1.
$$
Indeed the difference of the two sides is $\mathbb E[(\hat X-m_{01})(\hat X-m_{01})^\top]$ for this estimator $\hat X$ and the joint posterior mean $m_{01}$. This suffices even for deterministic support. A Lean route is to complete the weighted square pointwise in each test direction, integrate the independent noise using just its first two moments, and use equality of characteristic functions for the two statistics above. This avoids the derivatives in the November proof.

For the remaining dimension problem I retain the distribution of the rescaled input around a random point at each fixed scale. Averaging over scales would erase the oscillations of interest.

## Claims

Let $X\sim\mu$ on $\mathbb R^d$ have finite second moment, $Z$ be independent standard Gaussian, $Y=X/r+Z$ and
$M(r)=\mathbb E\operatorname{Cov}(X/r\mid Y)$.
Thus $F(r)=\operatorname{tr}M(r)$ uses SNR $r^{-2}$. Put $w(u)=(1+|u|)^{-d-1}$, $\mu_{x,r}=\mathcal L((X'-x)/r)$ for a fresh copy $X'$, and
$$
\nu_{x,r}=\frac{w\,\mu_{x,r}}{\int w\,d\mu_{x,r}}.
$$
Let $\mathcal T$ consist of weak subsequential limits of the **laws** of $\nu_{X,r}$ as $r\downarrow0$, using the weak topology on probability measures.

1. **[proved]** These laws are relatively compact. For $\nu\sim Q\in\mathcal T$ independent of $Z$, put $\rho=w^{-1}\nu$ and
   $$
   a(\nu,z)=\nabla_z\log\int e^{z\cdot u-|u|^2/2}\,d\rho(u).
   $$
   The cluster set of $M(r)$ is exactly $\{\mathbb E_{Q,Z}[aa^\top]:Q\in\mathcal T\}$. Thus $D=d_R$ exists exactly when the traces agree across this set. Along any scale sequence, $M(r)\to P$ for an orthogonal projection $P$ iff $\nu_{X,r}$ converges in probability to normalized $w$ times Lebesgue measure on $\operatorname{ran}P$ (unit atom for rank zero).
2. **[proved]** For $s\in\{0,d\}$, using open balls,
   $$
   D(X)=s\quad\Longleftrightarrow\quad
   \frac{\mu(B(X,2r))}{\mu(B(X,r))}\xrightarrow[r\downarrow0]{\Pr}2^s.
   $$
3. **[proved]** Suppose $X\in[0,1)^d$ satisfies $\{bX\}\stackrel{\rm law}=X$ as vectors (fractional parts taken coordinatewise) for an integer $b\ge2$. Use natural logarithms and write $D_0$ for the entropy rate of its canonical digit vectors divided by $\log b$. Then $d_R=D_0$ and $F(b^{-n}\sigma)$ converges uniformly on $1\le\sigma\le b$ to a continuous multiplicatively $b$-periodic profile. The MMSE dimension $D$ exists iff for **every** $n\ge0$, $\sigma\in[1,b]$ and real vector trigonometric polynomial $p$ of coordinate periods $b^n$,
   $$
   2\mathbb E[Z\cdot p(U_n)]-\mathbb E|p(U_n)|^2\le d-D_0,
   \qquad U_n=b^n X+\sigma Z .
   $$

## Details

**1. Compactness and passage to the limit.** For every Borel set $E$ and $R\ge1$,
$$
\int\frac{\mu(E\cap B(x,Rr))}{\mu(B(x,r))}\,d\mu(x)\le C_d R^d\mu(E).
$$
Partition into cubes of diameter $r/2$. The denominator dominates the mass of the cube containing $x$. After integration over each positive-mass cube, each point of $E$ is counted in at most $C_dR^d$ enlarged cubes. Summing on dyadic annuli and using $w\ge2^{-d-1}$ on the unit ball gives $\mathbb E\nu_{X,r}(|u|>R)\le C'_d/R$. For any $\epsilon>0$ choose increasing $R_j$ so the expected tails are at most $\epsilon 2^{-2j}$, $j\ge1$. With probability at least $1-\epsilon$ all tails are bounded by $2^{-j}$, a closed tight family, hence compact by Prokhorov. Apply Prokhorov again to the laws.

The integral defining $a$ and its first derivatives use bounded continuous kernels against $\nu$, vanishing uniformly at infinity for $z$ in compact sets. The denominator is positive, so $a$ is jointly continuous. Bayes' formula gives
$$
a(\nu_{X,r},Z)=\mathbb E[X/r\mid Y]-X/r=Z-\mathbb E[Z\mid Y].
$$
Consequently $\mathbb E aa^\top=M(r)$ and $\mathbb E[(Z-a)(Z-a)^\top]=I-M(r)$. Both pass to each weak limit by uniform fourth moment bounds from conditional Jensen. This proves the cluster formula. If $M(r)\to P$, the two identities force $(I-P)a=P(Z-a)=0$ in every limit. Hence $a=Pz$ for almost every $\nu$ and **all** $z$ by continuity and Gaussian full support. Integration in $z$ makes the probability proportional to $e^{-|u|^2/2}\rho(du)$ have moment generating function $e^{z^\top Pz/2}$. Uniqueness gives the stated flat measure after undoing both weights. The converse follows by substitution. Compactness and uniqueness of a deterministic limit give convergence in probability.

For the dimension identification, vector I-MMSE [GSV, Theorem 2] gives $dI(X;e^tX+Z)/dt=F(e^{-t})$. This mutual information differs from $H(\lfloor e^tX\rfloor)$ by a bounded amount uniformly for $t\ge0$. Given the floor, the fractional part contributes at most $d/2$ nats by comparison with standard Gaussian noise. The floor given the output has entropy bounded by that of the difference of the two floors, with coordinate magnitudes bounded by $1+|Z_i|$. Comparison to a mass proportional to $e^{-\|k\|_1}$ gives a uniform bound and also finiteness of the input floor entropy for each $t$. Integration gives $d_R$ whenever the log average converges.

**2. Recovering flatness from one ratio.** Necessity follows from Claim 1 since $0\preceq M\preceq I$ and both limiting measures give the two spheres zero mass. For sufficiency put $c=2^s$. In any limit $Q$ we show that almost surely
$$
\rho(B(y,2t))=c\,\rho(B(y,t))\qquad(t>0)
$$
at $y=0$ and at $\rho$-almost every $y$.

Indeed, integrate the absolute difference of the two sides over any compact positive interval of $t$. This gives a continuous function of $(\nu,y)$. Under joint convergence the ball masses converge for all but countably many $t$, since the limiting measure charges at most countably many concentric spheres. Sandwich moving balls between fixed balls and use vague convergence of $w^{-1}\nu$. The local bound below permits dominated convergence even with the absolute value. For the original rescalings and bounded $y,t$, both masses are uniformly bounded by the maximum of $1/w$ on a fixed ball. At $y=0$ the difference therefore tends to zero in expectation for each fixed $t$ by the assumed ratio at radius $rt$. For other centers integrate also against $\nu_{X,r}(dy)$ with a nonnegative continuous compact cutoff. The expected weight given to centers $X+ry$ where the ratio differs from $c$ by more than $\delta$ is at most a constant times their $\mu$-probability by the cube bound with $E$ that bad set. Elsewhere the difference is $O(\delta)$. Dominated convergence in $t$, then weak convergence of the laws (the cutoff integral is bounded continuous), proves the assertion using countably many intervals and cutoffs and left continuity in $t$.

For $c=1$, iteration at zero gives concentration at zero. For $c=2^d$, iteration at almost every center gives $\rho(B(y,t))\le C_K t^d$ for $y$ in a compact set $K$ and $0<t<1$, by scaling up to $[1,2)$. Thus $\rho\ll dx$ by covering null sets with small balls and recentering at good points with doubled radius. Write $\rho=f\,dx$. At $\rho$-almost every $y$, dyadic iteration downwards and Lebesgue differentiation now give $\rho(B(y,t))=f(y)|B(0,t)|$ for every $t>0$. Comparing balls at two such points by inclusion as $t\to\infty$ shows their densities coincide. Thus $f$ equals a single positive constant wherever positive up to null sets. The ball equality at one good point forces the zero set to be null. Claim 1 finishes both cases.

**3. Stationary digits.** Let $R_n(\sigma)$ be the minimum squared risk for estimating $Z$ from $U_n\bmod b^n$ coordinatewise. Reducing the next observation modulo $b^n$ gives the present joint law with $Z$ by invariance. Hence $R_n$ decreases in $n$. Without wrapping the risk is $F(b^{-n}\sigma)$ by the noise identity in Claim 1. Their difference tends uniformly to zero. Indeed take representatives in
$[-b^{n/2},b^n-b^{n/2})^d$.
They agree with $U_n$ with probability tending uniformly to one since $X_i<1$ almost surely and $\sigma\le b$. Clip the unwrapped conditional noise mean to norm $L$ and apply it to these representatives. Clipping costs at most $\mathbb E|Z|^4/L^2$ by orthogonality and Jensen. On disagreement the modified loss is at most $(|Z|+L)^2$, with vanishing contribution for fixed $L$. Then let $L$ increase.

The unwrapped risks converge uniformly to a continuous profile on $[1,b]$. Indeed for $\sigma_j\to\sigma$ the rescalings at $b^{-n_j}\sigma_j$ and $b^{-n_j}\sigma$ have identical subsequential weak limits along any convergent subsequence of the latter laws with $n_j\to\infty$. The former rescales $u$ by $\sigma/\sigma_j$ and reweights by $w(u\sigma/\sigma_j)/w(u)\to1$ uniformly before normalization. Tightness and Claim 1 therefore give equicontinuity (each fixed scale is continuous by the same argument). Reindexing gives periodicity. Its log mean is $D_0$ by the information comparison in Claim 1 along $t=n\log b$, since the floor records the first $n$ stationary digit vectors whose entropy rate exists by subadditivity.

Finally $d-R_n$ is the supremum of the displayed gain over trigonometric polynomials by density in $L^2$ of any torus probability law. The inequalities therefore say the limiting profile is everywhere at least its mean, equivalent by continuity to constancy. This is a Fourier test on $\mu$ alone. For frequency $q=2\pi k/b^n$,
$\mathbb E e^{i q\cdot U_n}=\mathbb E e^{2\pi i k\cdot X}e^{-\sigma^2|q|^2/2}$,
and inserting $Z$ multiplies this by $i\sigma q$.

## Verification

The analytic checks cover the singular Gram case, both endpoint projections, the change of center in the ratio argument, and wrapping at atoms on the lower faces. The shifted representative interval covers those atoms. The modulo inequality has the upper-bound direction for risk because wrapping loses information.

Sol High (`gpt-6.2-sol`) formalized the pointwise finite-support posterior step of the matrix argument in [`Posterior.lean`](../../lean/InfoTheory/Solutions/MmseDimensionSingleCrossingSupport/Posterior.lean). `stdGaussPdf_shift_eq_canonical` factors the frozen density, `postMean_eq_canonical` identifies the frozen posterior mean, and `joint_postMean_eq_canonical` does the same for the normalized product of two Gaussian likelihoods. These identities allow singular channel matrices and zero prior weights. `weighted_sq_loss_decomposition` gives the pointwise excess squared loss for any scalar projection with nonzero total weight.

In [`GaussianStatistic.lean`](../../lean/InfoTheory/Solutions/MmseDimensionSingleCrossingSupport/GaussianStatistic.lean), `map_stdGaussian_transpose_add` proves the noise-law step behind [RPD, Lemma 2]. For independent Mathlib standard Gaussian vectors $Z,N$, if $H^\top H+B^\top B=K^\top K$, then $H^\top Z+B^\top N$ and $K^\top Z$ have the same law. This uses characteristic functions and holds for singular channels. Each new module passed a targeted `lake build` and a separate `lake env leanchecker` invocation with its explicit module name. Both axiom guards accept only `propext`, `Classical.choice`, and `Quot.sound`.

The complete matrix single-crossing implication remains unverified in Lean. Claims 1–3 on high-SNR MMSE dimension are analytic and remain unverified in Lean.

## Dead ends

Information dimension alone gives only a log average. Ball growth at the original center alone does not justify isotropy, which is why the proof transfers the ratio to nearby centers. For intermediate dimensions the general criterion still requires evaluating an observable on limiting laws. I have no corresponding single ball-ratio classification. Claim 3 forces convergence at zero entropy by nonnegativity, but leaves the Fourier inequalities to be decided for individual positive-entropy singular laws.

For the matrix formalization, the remaining bridge is from the Lebesgue-density integrals in `mmseMatrix` to Gaussian expectations of directional posterior losses. It requires identifying `stdGaussPdf` times product Lebesgue measure with Mathlib's standard Gaussian under the coordinate equivalence, justifying the integrations and their interchange, and applying the independent-noise first and second moments to the update estimator. The resulting directional risk bound must then be converted to the frozen `IsPSDMat` conclusion.

## References

- [RPD, Reeves–Pfister–Dytso, ISIT 2018](https://par.nsf.gov/servlets/purl/10064522#page=1). Checked Lemmas 1–2 and Theorem 2, (21), avoiding the direction issue in Lemma 5.
- [GSV, Guo–Shamai–Verdú, author version](https://arxiv.org/pdf/cs/0412108). Checked vector Theorem 2, Appendix IV and the Fisher relation (57).
- [Wu–Verdú, IEEE reprint](https://www.stat.yale.edu/~yw562/reprints/mmse_dim.pdf#page=4). Checked the Fisher comparison and Theorem 16, (129). Their periodicity covers i.i.d. digits with more general noise. Claim 3 permits arbitrary stationary dependence in the Gaussian case, beyond the finite-state recursion of December 7.
- Searches for “MMSE dimension” with tangent measures, scenery, doubling, stationary digits and modulo, and for recent Gaussian smoothing of singular laws led to [Hochman](https://arxiv.org/abs/1008.3731) and [Brosse–Dalalyan, July 2026](https://arxiv.org/abs/2607.04514) (abstracts checked). These discuss zoom dynamics and manifold boundary expansions respectively. I found no endpoint equivalence or stationary Fourier test in the results checked. No priority claim.
- Earlier attempts read in this directory include `2026-11-27-gemini-4-neon.md`, `2026-11-28-claude-opus-5-5-midpoint-review.md`, `2026-12-01-claude-statement-fix.md`, `2026-12-02-claude-opus-5-5-lean-blueprint.md`, `2026-12-02-claude-opus-5-5-paper-lean-coverage.md`, `2026-12-05-sol-lit-audit.md`, `2026-12-06-codex-scheduled.md`, `2026-12-07-codex-scheduled.md` and `2026-12-08-codex-scheduled.md`.
