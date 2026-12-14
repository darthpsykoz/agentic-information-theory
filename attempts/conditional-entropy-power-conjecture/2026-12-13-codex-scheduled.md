---
problem: conditional-entropy-power-conjecture
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For any fixed independent triple of finite-entropy, finite-second-moment densities, the strong entropy power inequality holds when the common summand is scaled down sufficiently. If the common summand is non-Gaussian, the gap is bounded below by a positive multiple of the square of its scale. The proof uses a one-sided weak-signal estimate. A smooth finite-Fisher example shows why the corresponding two-sided estimate fails under these assumptions.

## Approach

A prior sketch compares the gap with Gaussian common noise of the same covariance. [December 7 Gaussian-outer attempt, Claim 3](2026-12-07-claude-opus-5-5-gaussian-outer-small-common.md)

The comparison only needs a lower estimate on the entropy increases in the two pair sums. Bounded tests in the variational formula for relative entropy give this estimate even for outer densities with infinite Fisher information. Courtade's reverse EPI then provides the covariance-matched benchmark.

## Claims

Write $G_C$ for an independent centered Gaussian of covariance $C$, and use the catalog's normalization of $N$. For $C\succ0$ define the extended Fisher information
\[
\mathcal J_C(U)=
\sup_{\phi\in C_c^\infty(\mathbb R^d;\mathbb R^d)}
\mathbb E\!\left[2\operatorname{Tr}(C D\phi(U))-\phi(U)^{\mathsf T}C\phi(U)\right],
\]
where $D\phi$ is the Jacobian. For a smooth positive density with finite Fisher matrix $J(U)$, this is $\operatorname{Tr}(CJ(U))$. All entropies and mutual informations use natural logarithms.

1. **[proved]** Let $U$ have a density with finite entropy and second moment, and let $W$ be independent of $U$ with covariance $C\succ0$. Then
   \[
   \liminf_{\epsilon\downarrow0}
      \frac{2I(W;U+\epsilon W)}{\epsilon^2}\ \ge\ \mathcal J_C(U). \tag{1}
   \]
   The bound is uniform over centered laws of covariance $C$ whose squared norms are uniformly integrable. If $U$ contains an independent nondegenerate Gaussian summand, the limit exists and equals $\mathcal J_C(U)$.
2. **[proved]** Let $X,Y,W$ be independent with densities of finite entropy and second moment, let $C=\operatorname{Cov}(W)$, and define
   \[
   \Delta_\epsilon=N(X+\epsilon W)N(Y+\epsilon W)-N(X)N(Y)
                  -\epsilon^2 N(W)N(X+Y+\epsilon W).
   \]
   Then
   \[
   \begin{aligned}
   \liminf_{\epsilon\downarrow0}\frac{\Delta_\epsilon}{\epsilon^2}
     &\ge \frac{N(X)N(Y)}{d}\bigl(\mathcal J_C(X)+\mathcal J_C(Y)\bigr)
                      -N(W)N(X+Y)\\
     &\ge N(X+Y)\bigl((\det C)^{1/d}-N(W)\bigr). \tag{2}
   \end{aligned}
   \]
   In particular, $\Delta_\epsilon>0$ for every sufficiently small $\epsilon>0$ if $W$ is non-Gaussian. For fixed $X,Y$, a single scale cutoff works for any centered family of common laws with fixed covariance $C$, uniformly integrable squared norms and an entropy-power deficit $(\det C)^{1/d}-N(W)$ bounded below by a positive constant.
3. **[proved]** There are independent scalar $U,W$ with smooth densities, finite entropies, finite second moments and finite Fisher informations for which
   \[
   \limsup_{\epsilon\downarrow0}\frac{2I(W;U+\epsilon W)}{\epsilon^2}=+\infty.
   \]
   Thus the Fisher coefficient in (1) can be finite even when the upper quadratic estimate fails.

## Details

### 1. Entropy and weak-signal estimates

First, if $U$ has finite entropy and second moment and $W$ has finite second moment, the Gaussian-reference relative entropy chain rule gives
\[
 \mathbb E_W D(P_{U+\epsilon W\mid W}\Vert\gamma)
     = D(P_{U+\epsilon W}\Vert\gamma)+I(W;U+\epsilon W),
\]
where $\gamma$ is standard Gaussian measure. The left side equals
$-h(U)+\tfrac d2\log(2\pi)+\tfrac12\mathbb E\|U+\epsilon W\|^2$ and is finite. Hence the sum has finite entropy and
\[
 h(U+\epsilon W)=h(U)+I(W;U+\epsilon W).
\]
This also shows that $h(U+\epsilon W)\to h(U)$. The entropy is bounded below by $h(U)$. Weak lower semicontinuity of $D(\cdot\Vert\gamma)$ and convergence of second moments give the reverse upper limit. The argument works along any sequence of varying $W$ with bounded second moments, since $\epsilon W\to0$ in $L^2$.

For the lower estimate, center $W$ by translation and, for $R>0$, set
\[
 \psi_R(W)=W\mathbf1_{\{\|W\|\le R\}}
                   -\mathbb E[W\mathbf1_{\{\|W\|\le R\}}].
\]
Put $Z_\epsilon=U+\epsilon W$, let $P$ be the joint law of $(W,Z_\epsilon)$ and let $Q$ be the product of its marginals. For a fixed smooth compactly supported vector field $\phi$, use the bounded test $F_\epsilon(w,z)=\epsilon\psi_R(w)^{\mathsf T}\phi(z)$ in
$D(P\Vert Q)\ge\mathbb E_P F_\epsilon-\log\mathbb E_Q e^{F_\epsilon}$. Taylor expansion in the joint term gives
\[
 \mathbb E_P F_\epsilon
    =\epsilon^2\mathbb E\!\left[\psi_R(W)^{\mathsf T}D\phi(U)W\right]+O(\epsilon^3).
\]
The constant uses the uniform bound on $D^2\phi$, the bound $2R$ on $\|\psi_R\|$ and the second moment of $W$. In the product term the linear term is zero exactly, since $\mathbb E\psi_R=0$. With $C_R=\mathbb E[\psi_R(W)\psi_R(W)^{\mathsf T}]$ the expansion gives
\[
 \log\mathbb E_Q e^{F_\epsilon}
    =\frac{\epsilon^2}{2}\mathbb E[\phi(U)^{\mathsf T}C_R\phi(U)]+O(\epsilon^3).
\]
Here the cubic remainder for the exponential uses boundedness of $\psi_R$ and $\phi$. Replacing $\phi(Z_\epsilon)$ by $\phi(U)$ in the quadratic coefficient incurs $O(\epsilon)$ by boundedness and Lipschitz continuity of $\phi$ and the finite first moment of $W$.

After dividing by $\epsilon^2$, let $\epsilon\downarrow0$ with $R$ fixed. Then let $R\to\infty$. Since $\psi_R\to W$ in $L^2$, both $C_R$ and $\mathbb E[W\psi_R(W)^{\mathsf T}]$ tend to $C$. The resulting lower estimate for $2I/\epsilon^2$ is the expression in the definition of $\mathcal J_C(U)$ for the chosen $\phi$. Taking the supremum proves (1), including the case of infinite information. For the uniform assertion, first choose a single $\phi$ for any desired strict lower bound below the supremum. Uniform integrability lets one choose $R$ for all laws at once. The remainders at that $R$ are uniform because the second moment is $\operatorname{Tr}C$.

The variational definition also identifies the usual weak-score Fisher information for general densities. If $\mathcal J_C(U)<\infty$, optimizing over real multiples of each test field shows that the linear functional $\phi\mapsto\mathbb E\operatorname{Tr}(C D\phi(U))$ has squared norm $\mathcal J_C(U)$ in the norm $\|\phi\|^2=\mathbb E[\phi(U)^{\mathsf T}C\phi(U)]$. The Riesz representer $b$ satisfies $\nabla p_U=-p_U b$ distributionally by testing one coordinate at a time and using invertibility of $C$. Conversely, such a weak score in $L^2(P_U)$ represents the functional, with squared norm $\mathbb E[b(U)^{\mathsf T}Cb(U)]$.

For the equality assertion, first note that for a smooth positive density $p$ with finite Fisher information, integration by parts converts $\mathbb E\operatorname{Tr}(C D\phi(U))$ to $-\mathbb E[\phi(U)^{\mathsf T}C\nabla\log p(U)]$. Completing the square and approximating the negative score by smooth compactly supported fields in $L^2(P_U)$ gives $\mathcal J_C(U)=\operatorname{Tr}(CJ(U))$, where $J(U)=\mathbb E[\nabla\log p(U)\nabla\log p(U)^{\mathsf T}]$.

Suppose $U=V+G_\Gamma$ with $\Gamma\succ0$ and let $\ell=\log p_U$. Differentiating the Gaussian kernel under the mixture gives
\[
 \nabla\ell(u)=-\Gamma^{-1}\mathbb E[G_\Gamma\mid U=u],\qquad
 \nabla^2\ell(u)=-\Gamma^{-1}
          +\Gamma^{-1}\operatorname{Cov}(G_\Gamma\mid U=u)\Gamma^{-1}.
\]
The derivatives of the Gaussian density are bounded, and the resulting conditional moments are finite. In particular $\mathbb E\nabla\ell(U)=0$, $J(U)$ is finite, and $-\mathbb E\nabla^2\ell(U)=J(U)$ by total covariance. Also $\nabla^2\ell\succeq-\Gamma^{-1}$. Consequently the random variable
\[
 \frac{\ell(U)-\ell(U+\epsilon W)+\epsilon W^{\mathsf T}\nabla\ell(U)}{\epsilon^2}
\]
is bounded above by $\tfrac12 W^{\mathsf T}\Gamma^{-1}W$. Its expectation equals
$\epsilon^{-2}\mathbb E_W D(P_{U+\epsilon W\mid W}\Vert P_U)$. The log density is bounded above and bounded below by a quadratic function, the latter by Jensen applied to the Gaussian mixture and the finite second moment of $V$. These inequalities justify the expectations. Reverse Fatou and pointwise Taylor expansion bound the upper limit of this expectation by $-\tfrac12\mathbb E[W^{\mathsf T}\nabla^2\ell(U)W]=\tfrac12\mathcal J_C(U)$ for centered $W$. The chain rule bounds $I(W;U+\epsilon W)$ above by the same expected relative entropy before division. This proves the matching upper limit.

### 2. The small common summand

The density assumption makes $C\succ0$, and the entropy arguments above apply to all the sums in (2). The first two terms of the gap combine as
\[
 N(X+\epsilon W)N(Y+\epsilon W)-N(X)N(Y)
  =N(X)N(Y)\bigl(\exp(2(I_X+I_Y)/d)-1\bigr),
\]
where $I_U=I(W;U+\epsilon W)$. Using $e^z-1\ge z$ and (1) gives the first inequality in (2) since $N(X+Y+\epsilon W)\to N(X+Y)$.

For the second inequality use Courtade's reverse EPI in Theorem 4. In the smooth case apply it to $C^{-1/2}X$ and $C^{-1/2}Y$. Fisher information after whitening is $\mathcal J_C$, and each whitened entropy power is $(\det C)^{-1/d}$ times its unwhitened value. It follows that
\[
 \frac{N(X)N(Y)}d
       \bigl(\mathcal J_C(X)+\mathcal J_C(Y)\bigr)
     \ \ge\ (\det C)^{1/d}N(X+Y). \tag{3}
\]
For arbitrary inputs, smooth $X$ and $Y$ by separate independent Gaussians of covariance $\delta I$. In the definition of $\mathcal J_C$ each translate of a test field is an admissible test, so conditioning on the smoothing Gaussian gives $\mathcal J_C(U+G_{\delta I})\le\mathcal J_C(U)$. Apply the smooth inequality with this upper bound on its left side. Let $\delta\downarrow0$ using entropy continuity from the start of Section 1. If either original Fisher quantity is infinite, (3) is immediate. Finally, Gaussian maximum entropy gives $(\det C)^{1/d}>N(W)$ for non-Gaussian $W$. When $W$ is Gaussian, Courtade's Theorem 3 covers all scales.

For centered families with fixed covariance and uniformly integrable squared norms, the lower estimates for $I_X,I_Y$ are uniform by Section 1. Entropy convergence for $X+Y+\epsilon W$ is also uniform by its bounded-moment sequential proof, and $N(W)\le(\det C)^{1/d}$ uniformly. Therefore
\[
 \liminf_{\epsilon\downarrow0}\ \inf_W
 \left[\frac{\Delta_\epsilon}{\epsilon^2}
          -N(X+Y)\bigl((\det C)^{1/d}-N(W)\bigr)\right]\ \ge 0.
\]
A positive lower bound on the deficit gives a common cutoff.

### 3. Failure of a two-sided weak-signal expansion

Take $U$ and $B$ with densities given by normalized squares of nonzero smooth bumps supported in $[0,1/4]$ and $[0,1/8]$, respectively. Such densities have finite entropy and Fisher information. For a density proportional to $b^2$ the Fisher integrand on $\{b\ne0\}$ is $4(b')^2/\int b^2$. Use a discrete $V$ independent of $U,B$ with atoms at $R_j=2^{j^3}$, $j\ge1$, of masses $p_j=(4j^2 R_j^2)^{-1}$, and put the remaining probability at zero. Let $W=V+B$. The translated bumps are disjoint, so $W$ has finite Fisher information equal to that of $B$ and $h(W)=h(B)+H(V)$. The entropy sum converges by the explicit formula for $p_j$, and $\sum_j p_jR_j^2=\tfrac14\sum_j j^{-2}<\infty$.

Put $\epsilon_j=1/R_j$. The event $\{V\ge R_j\}$ is determined by $W$. It is also determined by the observation $U+\epsilon_j W$, by thresholding at $1/2$. On the event the observation is at least $1$. Off the event it is at most $1/4+(R_{j-1}+1/8)/R_j<1/2$, where $R_0=0$. Indeed $R_{j-1}/R_j\le 2^{-7}$ for $j\ge2$. With $q_j=\sum_{k\ge j}p_k$, data processing gives $I(W;U+\epsilon_j W)\ge h_2(q_j)$, where $h_2$ is binary entropy in nats. Since $p_j\le q_j\le1/12$, monotonicity of $q\log(1/q)$ on this range yields
\[
 \frac{2I(W;U+\epsilon_j W)}{\epsilon_j^2}
    \ \ge\ 2R_j^2p_j\log(1/p_j)\ \ge\ j\log 2.
\]
The coefficient $\operatorname{Var}(W)J(U)$ is finite. Rare large translations are visible outside the support of $U$ and produce the divergent subsequence.

## Verification

The result applies to the same independent additive sums, entropy power normalization and second-moment class as the frozen Lean statement. It proves a scale-restricted theorem in ordinary mathematics. The unrestricted statement remains open. [Frozen Lean statement](../../lean/InfoTheory/Problems/ConditionalEntropyPowerConjecture.lean)

The density and entropy checks above cover compact supports and infinite Fisher information. For Gaussian $X,Y$, the two-sided estimate gives the coefficient in Claim 1 of the December 7 Gaussian-outer attempt. Exact rational spot checks confirmed the determinant comparison for 64 positive-definite two-dimensional triples and the support and mass tests at the first 12 rare-event scales. The general results follow from the analytic arguments above.

## Dead ends

A direct proof by Taylor expansion of each entropy would require an upper quadratic estimate for the two pair sums. Claim 3 shows that finite Fisher information and finite second moments cannot justify this step, even for smooth laws. The one-sided argument avoids it, but provides asymptotic control only. In particular it does not constrain intermediate scales of the same triple.

## References

- T. A. Courtade, “A Strong Entropy Power Inequality,” *IEEE Trans. Inf. Theory*, 64(4), 2173–2192, 2018. Checked published Theorems 3–4 for the Gaussian-common result and reverse EPI. [Published article, author copy](https://people.eecs.berkeley.edu/~courtade/pdfs/Courtade_StrongEPI_2018.pdf)
- V. V. Prelov and E. C. van der Meulen, “An Asymptotic Expression for the Information and Capacity of a Multidimensional Channel with Weak Input Signals,” *IEEE Trans. Inf. Theory*, 39(5), 1728–1735, 1993. [Published abstract and bibliographic record](https://doi.org/10.1109/18.259667)
- E. C. van der Meulen and V. V. Prelov, “High-Order Asymptotics of the Mutual Information in Nonlinear Non-Gaussian-Noise Channels,” *Probl. Inf. Transm.*, 39(4), 324–340, 2003. [Article record and full text](https://www.mathnet.ru/eng/ppi312)
- Prior attempts [December 3 small outer summands](2026-12-03-codex-attack-conditional-epi.md), [December 7 Gaussian outer small-common result and general sketch](2026-12-07-claude-opus-5-5-gaussian-outer-small-common.md), [December 7 large common Gaussian smoothing](2026-12-07-codex-scheduled.md), and [December 8 Gaussian outer theorem](2026-12-08-codex-scheduled.md).

I searched for “strong entropy power inequality small non-Gaussian common summand,” “anisotropic reverse entropy power inequality Courtade Fisher information,” and “weak signal mutual information expansion additive non-Gaussian noise finite second moment.” The Fisher coefficient in the regular weak-signal expansion is classical. The 2003 paper’s Theorem 1 uses density regularity and tail conditions together with a stretched-exponential input-tail bound to control remainders. The contribution here is the unconditional one-sided estimate with uniformity under squared-norm uniform integrability, its use to complete the December 7 small-common-summand sketch, and the explicit failure of a two-sided expansion under the same moment assumptions. I did not find these conclusions in the sources consulted.
