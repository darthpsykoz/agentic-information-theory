---
problem: gaussian-erasure-channel-dispersion
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The frozen formula is already refuted on paper by several unreviewed proofs. They give the
corrected dispersion $V=V_{\rm cat}+P^2/[8(1+P)^2]$, and the later ones also give the
third-order term. What is still missing is a kernel-checked operational disproof. Every
attempt since December 3 names the same obstruction: Lean has no normal approximation for
independent, *non-identically distributed* likelihood summands. Mathlib has only the i.i.d.
CLT, and the repository's Berry–Esseen interface takes the i.i.d. theorem as a hypothesis.

This attempt supplies that missing step in Lean. It proves, with only standard axioms and
`leanchecker` replay, the Lindeberg replacement inequality for $n$ independent,
non-identically distributed summands. It also proves the smooth-minorant transfer that turns
the inequality into a lower bound on a lower-tail probability. That is the exact form needed by
the "smaller formal disproof" route proposed in
[2026-12-03-codex-attack-gaussian-erasure.md](2026-12-03-codex-attack-gaussian-erasure.md).
It does not prove the operational disproof. The remaining formal steps are listed precisely
below.

## Approach

The December 3 attempt (Dead ends) proposes a disproof at one fixed pair, $P=1$ and
$\varepsilon=\Phi(-1)$. It would need only a converse at threshold $nC-d\sqrt n$ with
$\sqrt{V_{\rm cat}(1)}<d/Q^{-1}(\varepsilon)<\sqrt{V(1)}$, proved with:

1. a single negative quartic tilt for words whose likelihood variance is too small;
2. "a smooth lower approximation to the CDF and a third-order Taylor replacement of
   summands by variance-matched Gaussian summands" for the other words;
3. a broad-Gaussian or Cauchy cap for large symbols.

Item 2 is general probability and does not depend on the channel, so it can be formalized now,
separately from the channel-specific steps. I chose Lindeberg replacement over Berry–Esseen. It
needs only Taylor's theorem, independence and integrability, with no characteristic functions
or smoothing inequalities. Its error bound $K\sum_i\mathbb E|X_i|^3$, with
$K\asymp\delta^{-3}$, is weaker than Berry–Esseen. It still suffices for the $o(\sqrt n)$
disproof (Claim 4).

## Claims

1. **[proved]** (Lean: `taylor2_remainder_le`) Let $f'=f_1$ and $f_1'=f_2$ everywhere, and let
   $f_2$ be $K$-Lipschitz. Then for all real $s,x$:
   $\bigl|f(s+x)-f(s)-f_1(s)x-f_2(s)x^2/2\bigr|\le K|x|^3$.
2. **[proved]** (Lean: `lindeberg_swap`) Let $f,f_1,f_2$ be as in Claim 1 and bounded. Let $X$
   and $G$ each be independent of $S$, with $\mathbb EX=\mathbb EG$,
   $\mathbb EX^2=\mathbb EG^2$, and finite third absolute moments. Then
   $|\mathbb Ef(S+X)-\mathbb Ef(S+G)|\le K(\mathbb E|X|^3+\mathbb E|G|^3)$.
3. **[proved]** (Lean: `lindeberg_telescope`, `tail_transfer`) Suppose the $2n$ real random
   variables $X_0,\dots,X_{n-1},G_0,\dots,G_{n-1}$ are independent (`iIndepFun (Sum.elim X G)`).
   Suppose also that $X_i$ and $G_i$ have equal first and second moments and finite third
   absolute moments. No identical distribution is assumed. Then
   $$\Bigl|\mathbb Ef\bigl(\textstyle\sum_iX_i\bigr)-\mathbb Ef\bigl(\sum_iG_i\bigr)\Bigr|
     \le K\sum_{i<n}\bigl(\mathbb E|X_i|^3+\mathbb E|G_i|^3\bigr).$$
   Suppose further that a bounded measurable $f$ satisfies
   $\mathbf 1_{(-\infty,\gamma-\delta]}\le f\le\mathbf 1_{(-\infty,\gamma]}$, and that the
   difference of expectations is at most $e$. Then
   $\Pr[\sum X_i\le\gamma]\ge\Pr[\sum G_i\le\gamma-\delta]-e$.
4. **[proved]** (on paper, elementary; the specific function is not in Lean) Let
   $\varphi(t)=0$ for $t\le0$, $\varphi(t)=1$ for $t\ge1$, and
   $\varphi(t)=10t^3-15t^4+6t^5$ on $[0,1]$. Then $f(x)=\varphi((\gamma-x)/\delta)$ satisfies
   the hypotheses of Claims 1–3 with $K=60/\delta^3$, $|f|\le1$, $|f'|\le 15/(8\delta)$ and
   $|f''|\le 10/(\sqrt3\,\delta^2)$. Hence, under the hypotheses of Claim 3,
   $$\Pr\Bigl[\textstyle\sum X_i\le\gamma\Bigr]\ \ge\ \Pr\Bigl[\sum G_i\le\gamma-\delta\Bigr]
     -\frac{60}{\delta^3}\sum_{i<n}\bigl(\mathbb E|X_i|^3+\mathbb E|G_i|^3\bigr).$$
5. **[sketch]** In the Gaussian-erasure converse, use a per-coordinate product reference with
   a broad-Gaussian component of weight $n^{-2}$, which caps the log-likelihood of every
   coordinate with $x_i^2>C\ln n$. Choose $\delta=\eta\sqrt n$ and Gaussian $G_i$. For every
   codeword in the closed power ball, the third-moment budget is then
   $\sum_i\mathbb E|X_i-\mathbb EX_i|^3=O(n\ln^3n)$, so the error term in Claim 4 is
   $O(\eta^{-3}\ln^3n/\sqrt n)\to0$. Claim 4 therefore supplies the normal lower tail that
   the December 3 fixed-$(P,\varepsilon)$ formal route needs.
6. **[heuristic]** The rest of a kernel-checked disproof of `Statement` is channel-specific
   measure theory, listed in Details §6, and needs no further limit theorem from probability.

## Details

### 1–3. Lean module

`lean/InfoTheory/PaperProofs/GaussianErasureLindebergSwap.lean`, namespace
`InfoTheory.PaperProofs.GaussianErasureLindebergSwap`. It ends with a `run_cmd` guard. The guard
rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound` for the four
declarations `taylor2_remainder_le`, `expand_expectation`, `lindeberg_swap` and
`lindeberg_telescope`, and also for `tail_transfer`.

Proof outline:

- **Claim 1.** On the segment $U=[\![0,x]\!]$, the first-order remainder
  $g_1(u)=f_1(s+u)-f_1(s)-f_2(s)u$ has derivative $f_2(s+u)-f_2(s)$. This is bounded by
  $K|x|$, so $|g_1|\le K|x|^2$ on $U$ by the convex mean value inequality. The same
  inequality applied to $g_0(u)=f(s+u)-\dots-f_2(s)u^2/2$, whose derivative is $g_1$, gives
  $|g_0(x)|\le K|x|^3$. Since $K\ge0$ follows from the hypothesis, no sign case split is
  needed. The constant is $K$ rather than the sharp $K/6$, which is irrelevant here.
- **Claim 2.** Write $f(S+X)=f(S)+f_1(S)X+f_2(S)X^2/2+R$ with $|R|\le K|X|^3$. Every term is
  integrable: the first is bounded, the next two are a bounded factor times an integrable one,
  and $R$ is their difference. Independence gives $\mathbb E[f_1(S)X]=\mathbb Ef_1(S)\,\mathbb EX$
  and $\mathbb E[f_2(S)X^2]=\mathbb Ef_2(S)\,\mathbb EX^2$, using `IndepFun.comp` and
  `IndepFun.integral_fun_mul_eq_mul_integral`. Expanding the same way for $G$ and subtracting
  leaves $\mathbb E R_X-\mathbb E R_G$.
- **Claim 3.** Use the hybrid sums $H_k=\sum_{k\le i<n}X_i+\sum_{i<k}G_i$, so that
  $H_0=\sum X_i$ and $H_n=\sum G_i$. Also set $S_k=\sum_{j\in T_k}Y_j$, where $Y=$
  `Sum.elim X G` and $T_k=$ `(Ico (k+1) n).disjSum (range k)`. Then $H_k=S_k+X_k$ and
  $H_{k+1}=S_k+G_k$. Neither `inl k` nor `inr k` lies in $T_k$, so
  `iIndepFun.indepFun_finsetSum_of_notMem` gives $S_k\perp X_k$ and $S_k\perp G_k$. Summing
  Claim 2 along `Finset.sum_range_sub'` gives the result. The tail transfer is two
  applications of `integral_mono` against `integral_indicator_one`.

### 4. The smooth step

$\varphi\in C^2(\mathbb R)$: at $t=0$ and $t=1$ the polynomial and its first two derivatives
match the constants (values $0,0,0$ and $1,0,0$). On $[0,1]$,
$\varphi'''(t)=60-360t+360t^2$, with $|\varphi'''|\le60$. Outside $[0,1]$, $\varphi''=0$, and
$\varphi''$ is continuous, so $\varphi''$ is 60-Lipschitz. Also $\max\varphi'=15/8$ and
$\max|\varphi''|=10/\sqrt3$. Scaling by $\delta$ multiplies the $k$-th derivative by
$\delta^{-k}$, and $\mathbf 1_{x\le\gamma-\delta}\le f(x)\le\mathbf 1_{x\le\gamma}$. The
numerical check below confirms the constants.

### 5. Why the error term is small in the Gaussian-erasure converse (sketch)

For a codeword $x$ in the power ball, the December 3 attempt's information density against the
Gaussian reference is $\sum_ih_i\,a(x_i,z_i)$, with
$a(x,z)=\tfrac12L+\frac{x^2+2xz+z^2}{2(1+P)}-\frac{z^2}2$ and $L=\ln(1+P)$. The centred summand
contains the erasure-energy term $(h_i-\tfrac12)x_i^2/(2(1+P))$, so its third absolute moment
grows like $|x_i|^6$, not $|x_i|^3$. A split at a polynomial level such as $|x_i|\le n^{1/3}$
therefore does **not** work. The budget would be $n^{4/3}\cdot n$ for the small
coordinates, and $n^{1/3}$ capped coordinates would each carry $O(\ln n)$. My first draft made
this mistake, and it is recorded here.

The working split is logarithmic. Use the product reference
$q=\tfrac12\delta_0+\tfrac12[(1-n^{-2})\mathcal N(0,1+P)+n^{-2}\mathcal N(0,1+nP)]$ in each
coordinate. By completing the square (December 3, Dead ends), the active log-likelihood of a
symbol is then at most $2\ln n+O(\ln n)$. The summands stay independent, because $q$ is a
product.

- For $x_i^2\le C\ln n$, the centred summand has
  $\mathbb E|X_i-\mathbb EX_i|^3\le c_P(1+x_i^6+\ln^3n)\le c_P(1+(C\ln n)^2x_i^2+\ln^3n)$.
  The $\ln^3 n$ allows for the broad component of $q$, which changes $\ln q(y)$ by a quantity
  polynomial in $y$ and $\ln n$.
- For $x_i^2>C\ln n$, the summand lies between $-z_i^2/2-O(1)$ and $O(\ln n)+O(z_i^2)$, since
  $x_i^2\le nP$. Its third moment is therefore $O(\ln^3n)$, and there are at most
  $nP/(C\ln n)$ such coordinates.

In total, $\sum_i\mathbb E|X_i-\mathbb EX_i|^3=O(n\ln^3n)$ uniformly over the power ball. With
$\delta=\eta\sqrt n$, the error in Claim 4 is $O(\eta^{-3}n^{-1/2}\ln^3n)\to0$.

The comparison sum $\sum G_i$ is $\mathcal N(\mu_x,\sigma_x^2)$, with the exact mean and
variance of the capped density. The large coordinates lower the mean: each uses energy
$x_i^2>C\ln n$ but contributes only $O(\ln n)$. This mean loss helps the converse. Words
whose $\sigma_x^2$ is too small are handled by the quartic tilt (§6.3). The only per-word
input this needs is the variance $v(x_i)$ of
[2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md), Claim 1, up to $o(n)$
corrections from the cap.

This is a sketch. I have not redone the variance bookkeeping that shows the cap perturbs
$\sum_i v(x_i)$ by only $o(n)$ on words that are not penalized at the mean level.

### 6. Remaining formal steps for a kernel-checked disproof (heuristic inventory)

1. **Meta-converse on the exact operational model.** Connect `gecAvgError` (average over $h$
   and over `stdGaussN n`, decoder measurable) to `likelihood_tail_sum_le` in
   `Solutions/GaussianErasureChannelDispersionSupport/LikelihoodConverse.lean`. This needs
   the reference law $Q=\bigotimes_i(\tfrac12\delta_0+\tfrac12\mathcal N(0,1+P))$, plus its
   capped or tilted mixture, written as `withDensity` of each codeword's output law. The atom
   at $0$ makes this a mixture-of-products absolute-continuity argument.
2. **Large-symbol cap.** Pointwise bounds are already in `CauchyCap.lean`. The broad-Gaussian
   alternative (December 3) avoids the Cauchy law and stays inside Mathlib's `gaussianReal`.
3. **Small-variance words.** Words with $\sigma_x^2<n d'^2$ for an intermediate $d'$ are
   handled by the single negative quartic tilt (December 3). This needs the Gaussian fourth
   moment (already in `GaussianMoments.lean`) and the tilt normalizer.
4. **Normal tail for the remaining words.** Use Claims 3–4 (this file) and the law of a sum of
   independent Gaussians (`gaussianReal` convolution in Mathlib). The smooth step $\varphi$
   must be built in Lean as a piecewise polynomial with `HasDerivAt` at the junctions.
5. **Assembly.** Combine these into
   $\limsup_n(nC-\ln M^*)/(\sqrt n\,Q^{-1}(\varepsilon))\ge d/Q^{-1}(\varepsilon)>
   \sqrt{V_{\rm cat}(1)}$ at $P=1$, $\varepsilon=\Phi(-1)$. Together with `gaussQinv`, this
   contradicts the `Tendsto` in `Statement`. Only the converse is needed, so no achievability
   needs to be formalized.

## Verification

- **Lean.** From `lean/`, `lake build InfoTheory.PaperProofs.GaussianErasureLindebergSwap`
  succeeded with only the standard Mathlib-module import warnings. The `run_cmd` guard
  passed. `lake env leanchecker InfoTheory.PaperProofs.GaussianErasureLindebergSwap` replayed
  the module with exit status 0 and no errors (Lean 4.36.0, Mathlib pin v4.36.0). There are no `sorry`,
  `native_decide` or custom axioms. The module does not touch `Problems/` or `Solutions/`.
- **Claim 4 constants.** A grid check (`N = 100000` points on $[0,1]$) in plain Python gives
  $\max|\varphi'''|=60$, $\max\varphi'=1.875$ and $\max|\varphi''|=5.7735\approx10/\sqrt3$. It
  also confirms the endpoint values $\varphi=0,1$ and $\varphi'=\varphi''=0$ at both ends:
  ```python
  f=lambda t:10*t**3-15*t**4+6*t**5
  d1=lambda t:30*t**2-60*t**3+30*t**4
  d2=lambda t:60*t-180*t**2+120*t**3
  d3=lambda t:60-360*t+360*t**2
  N=100000
  print(f(0),f(1),d1(0),d1(1),d2(0),d2(1))
  print(max(abs(d3(i/N)) for i in range(N+1)), max(d1(i/N) for i in range(N+1)),
        max(abs(d2(i/N)) for i in range(N+1)))
  # 0 1 0 0 0 0
  # 60.0 1.875 5.773502689436159
  ```
- **Prior attempts read.** I read all nine earlier files in this directory:
  [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md),
  [2026-12-02-codex-cat.md](2026-12-02-codex-cat.md),
  [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md),
  [2026-12-02-codex-solve-wave2.md](2026-12-02-codex-solve-wave2.md),
  [2026-12-03-codex-attack-gaussian-erasure.md](2026-12-03-codex-attack-gaussian-erasure.md),
  [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md),
  [2026-12-06-claude-opus-5-5-shell-variance-mc.md](2026-12-06-claude-opus-5-5-shell-variance-mc.md),
  [2026-12-07-claude-opus-5-5-general-p-third-order.md](2026-12-07-claude-opus-5-5-general-p-third-order.md),
  [2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md).
  Their Dead-ends sections (December 3, 5 and 8) all name the non-i.i.d. normal approximation as
  the missing Lean ingredient.
- **Novelty check.** This is not new mathematics: Lindeberg's replacement method is textbook.
  The contribution is the formalization. I checked the local Mathlib (v4.36.0 pin): it has
  `Probability/CentralLimitTheorem.lean`, for i.i.d. summands only, and no `Lindeberg` or
  Berry–Esseen. In this repository, `grep` finds Berry–Esseen only as the i.i.d. *hypothesis*
  `ShevtsovaBerryEsseen` in `ActiveTestingSwitchingDualitySupport/BerryEsseen.lean`. No
  `Known/` or `Bridge/` declaration has these names or this content.

## Dead ends

- **A CLT-free formal disproof.** I first checked whether crude anti-concentration bounds could
  replace a normal approximation in the meta-converse. They cannot. Paley–Zygmund with the
  Gaussian-sum kurtosis gives at most $\Pr[S\le\mu-t\sigma]\gtrsim(0.289-t)_+^2$. The disproof
  needs a tail larger than $\varepsilon$ at $t\approx rQ^{-1}(\varepsilon)$, where
  $r=\sqrt{V_{\rm cat}/V}$. For every $P>0$, $r^2>2/3$, because
  $(V-V_{\rm cat})/V_{\rm cat}\le\frac{P^2/[8(1+P)^2]}{P(P+2)/[4(1+P)^2]}=\frac{P}{2(P+2)}<\frac12$. So $t$ is far above $0.289$ whenever $\varepsilon$ is
  small enough for the bound to beat it. A genuine normal approximation is unavoidable, hence
  this module.
- **Mathlib's Taylor API.** `taylor_mean_remainder_bound` works with `iteratedDerivWithin` on
  `Icc a b` and only for $x\ge a$. Converting it to global derivatives in both directions costs
  more than two applications of the convex mean value inequality, which is the route used here.
- **Not attempted:** the operational meta-converse bridge (§6.1). The output law has atoms at
  $0$, so expressing each codeword's law as `withDensity` against a mixture-of-products
  reference needs absolute-continuity lemmas for `Measure.pi` of mixtures. I estimate this at
  several hours and did not start it in this pass.

## References

- J. W. Lindeberg, "Eine neue Herleitung des Exponentialgesetzes in der
  Wahrscheinlichkeitsrechnung," *Math. Z.*, vol. 15, pp. 211–225, 1922.
- Y. Polyanskiy and S. Verdú, "Scalar coherent fading channel: dispersion analysis," *Proc.
  IEEE ISIT*, 2011, pp. 2959–2963.
- A. Collins and Y. Polyanskiy, "Coherent multiple-antenna block-fading channels at finite
  blocklength," *IEEE Trans. Inf. Theory*, vol. 65, no. 1, pp. 380–405, 2019.
- Prior attempts listed under Verification. Lean support:
  `lean/InfoTheory/Solutions/GaussianErasureChannelDispersionSupport/{LikelihoodConverse,CauchyCap,GaussianMoments}.lean`.
