---
problem: conditional-entropy-power-conjecture
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We performed an independent, line-by-line mathematical and computational audit of `attempts/conditional-entropy-power-conjecture/2026-12-13-codex-scheduled.md` against all prior attempts in this directory and the primary literature, and proved four self-contained sharpenings and extensions.

1. **Audit verdict:** All three claims of `2026-12-13-codex-scheduled.md` are **mathematically sound** (`Correctness: 5/5`); we found no proof gaps or sign/integrability errors, only one minor reproducibility omission (the referenced rational spot-check script was not saved in `code/`, which we now supply independently).
2. **Four new `[proved]` sharpenings:**
   - **Non-asymptotic $O(\epsilon^{p-2})$ weak-signal bound & hypothesis removal (Claim 2):** Exploiting the exact finite-$R$ identities $C_R \preceq C$ and $\mathbb{E}[\tilde{W}\psi_R(\tilde{W})^{\mathsf T}] = C - \mathbb{E}[\tilde{W}\tilde{W}^{\mathsf T}\mathbf{1}_{\{\|\tilde{W}\|>R\}}]$ yields a fully explicit finite-$\epsilon$ quantitative lower bound on $2I(W; U+\epsilon W)/\epsilon^2$ with error $O(\epsilon^{p-2})$ under $\mathbb{E}\|\tilde{W}\|^p < \infty$ ($p \in (2, 3]$), valid for **arbitrary** $U$ (no density, entropy, or moment hypothesis) and **possibly singular** $C \succeq 0$.
   - **Sharp phase transition at tail exponent $\alpha = 2$ for the two-sided weak-signal expansion (Claim 3):** The exact limit $\lim_{\epsilon\downarrow 0} 2I(W; U+\epsilon W)/\epsilon^2 = \operatorname{Tr}(C J(U))$ holds for **every** positive $C^2$ density $p_U = e^{-V}$ satisfying $\nabla^2 V \preceq \Lambda$ (no Gaussian summand, finite entropy, or moment assumption on $U$ — covering Cauchy, Student-$t$, logistic, and all mixtures of $\Lambda$-smooth laws). Conversely, within the real-analytic family $p_\alpha(x) \propto \exp(-(1+x^2)^{\alpha/2})$, there is a **single** real-analytic Gaussian mixture $W = V + G_1$ (with $J(W) \le 1$, finite entropy and variance) for which $\limsup_{\epsilon\downarrow 0} 2I(W; U_\alpha + \epsilon W)/\epsilon^2 = +\infty$ for **every** $\alpha > 2$ (strongly log-concave, finite moments of all orders), whereas the limit equals $\operatorname{Var}(W) J(U_\alpha)$ for every $\alpha \in (0, 2]$.
   - **Matrix reverse EPI and three-term nonnegative gap decomposition (Claim 4):** Optimizing `2026-12-13-codex-scheduled.md` eq. (3) over $C \succ 0$ yields $N(X) N(Y)\det(J(X) + J(Y))^{1/d} \ge N(X+Y)$ (attained for all Gaussian pairs, with a self-contained proof of strictness when one summand is Gaussian and the other is non-Gaussian) and an exact three-term nonnegative decomposition of $\liminf_{\epsilon\downarrow 0} \Delta_\epsilon/\epsilon^2$ separating common non-Gaussianity, matrix reverse-EPI deficit, and spectral misalignment.
   - **Full $GL_d(\mathbb{R})$ small-matrix neighborhood (Claim 5):** Using the singular-$C$ weak-signal bound and a variational Cramér–Rao bound, the strict Strong EPI extends from isotropic rays $\epsilon W$ to the full $d^2$-dimensional operator-norm ball $\{T \in GL_d(\mathbb{R}) : \|T\|_{\mathrm{op}} \le \delta(X,Y,W)\}$ with **unrestricted anisotropy / condition number** (equivalently, $(AX, AY, W)$ whenever $\sigma_{\min}(A) \ge \delta^{-1}$).

## Approach

In auditing `2026-12-13-codex-scheduled.md`, we checked every analytic step (Gaussian-reference chain rule, weak lower semicontinuity of $D(\cdot\|\gamma)$, Donsker–Varadhan Taylor remainders, Riesz representation for weak scores, Gaussian-mixture Hessian bounds and Reverse Fatou, Courtade Theorem 4 whitening and Gaussian smoothing, uniformity over uniformly integrable families, and the rare-event bump counterexample) and simultaneously inspected where each step left slack or used stronger-than-necessary hypotheses:

1. In the Donsker–Varadhan lower bound, keeping track of $C_R \preceq C$ at finite $R$ and choosing $R = (2\epsilon\|\phi\|_\infty)^{-1}$ converts an asymptotic $\liminf$ into an explicit finite-$\epsilon$ quantitative inequality without assuming anything about $U$ or the invertibility of $C$.
2. In the upper bound, the Gaussian-summand proof only uses the one-sided Hessian bound $\nabla^2(-\log p_U) \preceq \Lambda$; combining a symmetric-difference KL bound with our singular-$C$ lower bound proves $J(U) \preceq \Lambda$, $\mathbb{E}[\nabla V(U)] = 0$, and $\mathbb{E}[\nabla^2 V(U)] = J(U)$ automatically for every $\Lambda$-smooth potential $V \in C^2(\mathbb{R}^d)$, with zero moment assumptions on $U$. Testing super-Gaussian potentials $V_\alpha(x) = (1+x^2)^{\alpha/2}$ ($\alpha > 2$) against a single Gaussian-mixture $W = V + G_1$ via data processing $V \to W \to U + \epsilon W$ then shows the $\alpha = 2$ threshold is sharp even among strictly positive, real-analytic, strongly log-concave densities.
3. In Claim 2, optimizing eq. (3) over $C \succ 0$ eliminates the AM–GM slack and produces the matrix reverse EPI, while combining the singular-$C$ lower bound with compactness on the operator-norm unit sphere lifts scalar scaling $\epsilon W$ to arbitrary small invertible matrices $T W$.

## Claims

All entropies and mutual informations use natural logarithms, $N(U) = (2\pi e)^{-1}\exp(\frac{2}{d}h(U))$, and for any $C \succeq 0$ and any random vector $U$ on $\mathbb{R}^d$,
$$
\mathcal{F}_C(U;\phi) := \mathbb{E}\bigl[2\operatorname{Tr}(C D\phi(U)) - \phi(U)^{\mathsf T} C \phi(U)\bigr], \qquad
\mathcal{J}_C(U) := \sup_{\phi \in C_c^\infty(\mathbb{R}^d;\mathbb{R}^d)} \mathcal{F}_C(U;\phi) \in [0, \infty].
$$

1. **[proved] Independent verification of `2026-12-13-codex-scheduled.md`.** Claims 1, 2, and 3 of `2026-12-13-codex-scheduled.md` are mathematically correct as stated. Moreover, in the uniform assertions of its Claims 1 and 2, centering $W$ is redundant (uniform integrability of $\{\|W - \mathbb{E}W\|^2\}$ suffices by translation invariance of mutual information and differential entropy).

2. **[proved] Non-asymptotic $O(\epsilon^{p-2})$ weak-signal lower bound without regularity on $U$ or invertibility of $C$.** Let $U$ be an arbitrary random vector in $\mathbb{R}^d$ (no density, finite entropy, or moment assumption) and let $W$ be independent of $U$ with finite second moment, $\tilde{W} := W - \mathbb{E}[W]$, and covariance $C := \operatorname{Cov}(W) \succeq 0$ (possibly singular).
   - *(a) Universal finite-$(\epsilon, R)$ bound:* For every $\phi \in C_c^\infty(\mathbb{R}^d; \mathbb{R}^d)$, every $\epsilon > 0$, and every $R > 0$, setting $\eta_W(R) := \mathbb{E}[\|\tilde{W}\|^2 \mathbf{1}_{\{\|\tilde{W}\| > R\}}]$,
     $$
     \frac{2 I(W; U + \epsilon W)}{\epsilon^2}
     \ge \mathcal{F}_C(U;\phi) - 2\|D\phi\|_{\mathrm{op},\infty}\eta_W(R)
         - \epsilon\Bigl(2 R \|D^2\phi\|_\infty \operatorname{Tr}(C)
         + 2\|\phi\|_\infty\|D\phi\|_{\mathrm{op},\infty}\|C\|_{\mathrm{op}}(\operatorname{Tr}C)^{1/2}
         + \frac{2 e^{2\epsilon R\|\phi\|_\infty}}{3} R \|\phi\|_\infty^3\|C\|_{\mathrm{op}}\Bigr).
     \tag{A1}
     $$
     Consequently, $\liminf_{\epsilon\downarrow 0} 2 I(W; U+\epsilon W)/\epsilon^2 \ge \mathcal{J}_C(U)$ holds for arbitrary $U$ and $C \succeq 0$, uniformly over any family of laws $W$ with fixed covariance $C$ and uniformly integrable $\{\|\tilde{W}\|^2\}$.
   - *(b) Explicit $O(\epsilon^{p-2})$ rate under finite $p$-th moment:* If $M_p := \mathbb{E}[\|\tilde{W}\|^p] < \infty$ for some $p \in (2, 3]$, then for every $\phi \in C_c^\infty(\mathbb{R}^d; \mathbb{R}^d)$ with $\|\phi\|_\infty > 0$ and every $\epsilon > 0$, choosing $R = (2\epsilon\|\phi\|_\infty)^{-1}$ yields
     $$
     \frac{2 I(W; U + \epsilon W)}{\epsilon^2}
     \ge \mathcal{F}_C(U;\phi) - K_p(\phi) M_p\,\epsilon^{p-2}
         - 2\|\phi\|_\infty\|D\phi\|_{\mathrm{op},\infty}\|C\|_{\mathrm{op}}(\operatorname{Tr}C)^{1/2}\,\epsilon,
     \tag{A2}
     $$
     where $K_p(\phi) := 2\|D\phi\|_{\mathrm{op},\infty}(2\|\phi\|_\infty)^{p-2} + 4(2\|D\phi\|_{\mathrm{op},\infty})^{3-p}(\frac{1}{2}\|D^2\phi\|_\infty)^{p-2} + \frac{2^p e}{3}\|\phi\|_\infty^p$. In particular, when $\mathbb{E}\|\tilde{W}\|^3 < \infty$, the error is $O(\epsilon)$.

3. **[proved] Exact weak-signal limit for $\Lambda$-smooth potentials and sharp phase transition at $\alpha = 2$.**
   - *(a) Positive side ($\Lambda$-smooth potentials, no moments on $U$):* Let $U$ on $\mathbb{R}^d$ have a strictly positive $C^2$ density $p_U = e^{-V}$ satisfying $\nabla^2 V(u) \preceq \Lambda$ for all $u \in \mathbb{R}^d$ and some $\Lambda \succ 0$ (no finite-entropy or moment assumption on $U$). Then $J(U) := \mathbb{E}[\nabla V(U)\nabla V(U)^{\mathsf T}] \preceq \Lambda$, $\mathbb{E}[\nabla V(U)] = 0$, $\nabla^2 V(U) \in L^1(P_U)$ with $\mathbb{E}[\nabla^2 V(U)] = J(U)$, and for every independent $W$ with finite second moment and covariance $C \succeq 0$,
     $$
     I(W; U + \epsilon W) \le \frac{\epsilon^2}{2}\operatorname{Tr}(\Lambda C) \quad (\forall \epsilon > 0), \qquad
     \lim_{\epsilon\downarrow 0} \frac{2 I(W; U + \epsilon W)}{\epsilon^2} = \operatorname{Tr}(C J(U)) = \mathcal{J}_C(U).
     \tag{A3}
     $$
     The class of $\Lambda$-smooth potentials is closed under arbitrary Gaussian convolutions $U_0 + G_\Gamma$ ($\Lambda = \Gamma^{-1}$) and finite mixtures of $\Lambda$-smooth densities, and includes multivariate Cauchy, Student-$t_\nu$ ($\nu > 0$), logistic, and $p_\alpha(x) = Z_\alpha^{-1}\exp(-(1+x^2)^{\alpha/2})$ for all $\alpha \in (0, 2]$.
   - *(b) Negative side (sharpness at $\alpha = 2$ for strongly log-concave real-analytic densities):* There exists a single scalar Gaussian mixture $W = V + G_1$ (with $G_1 \sim \mathcal{N}(0, 1)$, hence strictly positive real-analytic $C^\infty(\mathbb{R})$ density, $J(W) \le 1$, finite differential entropy, and finite variance) such that for **every** $\alpha > 2$, letting $U_\alpha$ have the strictly positive, real-analytic, $\alpha$-strongly log-concave density $p_\alpha(x) = Z_\alpha^{-1}\exp(-(1+x^2)^{\alpha/2})$ (which has finite moments of all orders and finite Fisher information),
     $$
     \limsup_{\epsilon\downarrow 0}\frac{2 I(W; U_\alpha + \epsilon W)}{\epsilon^2} = +\infty.
     \tag{A4}
     $$
     Combined with (a), the family $\{p_\alpha\}_{\alpha > 0}$ exhibits an exact phase transition at $\alpha = 2$: the two-sided quadratic expansion holds for all finite-variance $W$ iff $\alpha \le 2$.

4. **[proved] Matrix reverse EPI and exact three-term nonnegative gap decomposition.** Let $X, Y, W$ be independent on $\mathbb{R}^d$ with densities of finite differential entropy and finite second moment, let $C = \operatorname{Cov}(W) \succ 0$, and suppose $X, Y$ have finite weak-score Fisher matrices $J(X), J(Y) \in \mathbb{S}_{++}^d$.
   - *(a) Matrix reverse EPI:*
     $$
     N(X)\, N(Y)\, \det\bigl(J(X) + J(Y)\bigr)^{1/d} \;\ge\; N(X + Y).
     \tag{A5}
     $$
     Equality holds for every pair of independent Gaussians with arbitrary (not necessarily proportional) covariances $A, B \succ 0$. Whenever one summand (say $Y \sim \mathcal{N}(\mu, B)$) is Gaussian, (A5) admits a self-contained 5-line proof via de Bruijn's identity and the matrix Blachman–Stam inequality, with equality **if and only if** the other summand $X$ is Gaussian.
   - *(b) Three-term decomposition:* Writing $M := C^{1/2}(J(X) + J(Y))C^{1/2} \succ 0$ and $\Delta_\epsilon := N(X+\epsilon W)N(Y+\epsilon W) - N(X)N(Y) - \epsilon^2 N(W)N(X+Y+\epsilon W)$,
     $$
     \begin{aligned}
     \liminf_{\epsilon\downarrow 0}\frac{\Delta_\epsilon}{\epsilon^2}
       &\ge \underbrace{N(X+Y)\bigl((\det C)^{1/d} - N(W)\bigr)}_{\text{(I) }\ge 0}
        + \underbrace{(\det C)^{1/d}\Bigl(N(X)N(Y)\det(J(X)+J(Y))^{1/d} - N(X+Y)\Bigr)}_{\text{(II) }\ge 0} \\
       &\quad + \underbrace{N(X)N(Y)\Bigl(\frac{1}{d}\operatorname{Tr}(M) - (\det M)^{1/d}\Bigr)}_{\text{(III) }\ge 0}.
     \end{aligned}
     \tag{A6}
     $$
     Here (I) $> 0$ iff $W$ is non-Gaussian; (III) $> 0$ iff $C \not\propto (J(X)+J(Y))^{-1}$; and when $Y$ is Gaussian, (II) $> 0$ iff $X$ is non-Gaussian. In particular, even when $W$ is Gaussian ((I) $= 0$), the quadratic slope is strictly positive whenever $C \not\propto (J(X)+J(Y))^{-1}$ or whenever one outer summand is Gaussian and the other is non-Gaussian. Moreover, when $X$ or $Y$ is $\Lambda$-smooth and $\mathbb{E}\|\tilde{W}\|^p < \infty$ ($p \in (2, 3]$), combining (A2) with (A3) for $X+Y$ yields a fully explicit, computable finite cutoff $\epsilon_0 > 0$ such that $\Delta_\epsilon > 0$ for all $0 < \epsilon \le \epsilon_0$.

5. **[proved] Arbitrary small invertible matrix scaling $T W$ (full $GL_d(\mathbb{R})$ neighborhood).** Let $X, Y, W$ be independent on $\mathbb{R}^d$ with densities of finite differential entropy and finite second moment, let $C = \operatorname{Cov}(W) \succ 0$, and assume $W$ is non-Gaussian. Write $\Delta(X, Y, Z) := N(X+Z)N(Y+Z) - N(X+Y+Z)N(Z) - N(X)N(Y)$. Then
   $$
   \liminf_{\substack{\|T\|_{\mathrm{op}} \to 0 \\ T \in GL_d(\mathbb{R})}}
     \frac{\Delta(X, Y, T W)}{|\det T|^{2/d}}
   \;\ge\; N(X + Y)\bigl((\det C)^{1/d} - N(W)\bigr) \;>\; 0.
   \tag{A7}
   $$
   In particular, there exists $\delta = \delta(X, Y, W) > 0$ such that $\Delta(X, Y, T W) > 0$ for **every** $T \in GL_d(\mathbb{R})$ with $\|T\|_{\mathrm{op}} \le \delta$ (with no condition-number restriction). Equivalently, by linear invariance, $\Delta(A X, A Y, W) > 0$ for every $A \in GL_d(\mathbb{R})$ whose smallest singular value satisfies $\sigma_{\min}(A) \ge \delta^{-1}$.

## Details

### 1. Line-by-line audit of `2026-12-13-codex-scheduled.md`

We checked every argument in `2026-12-13-codex-scheduled.md`:

- **Section 1 (lines 61–71, entropy finiteness and continuity):** Because $P_{U+\epsilon w} \ll \gamma$ for all $w$ with $D(P_{U+\epsilon w}\|\gamma) = -h(U) + \frac{d}{2}\log(2\pi) + \frac{1}{2}\mathbb{E}\|U+\epsilon w\|^2$, integrating over $W$ gives finite $\mathbb{E}_W D(P_{U+\epsilon W\mid W}\|\gamma)$. Convexity of KL implies $D(P_{U+\epsilon W}\|\gamma) \le \mathbb{E}_W D(P_{U+\epsilon W\mid W}\|\gamma) < \infty$, so $\log(dP_{U+\epsilon W}/d\gamma) \in L^1(P_{U+\epsilon W})$ (the negative part has integral at most $e^{-1}$) and the chain rule $h(U+\epsilon W) = h(U) + I(W; U+\epsilon W)$ is exact. Weak lower semicontinuity of $D(\cdot\|\gamma)$ plus $L^2$ convergence $\epsilon W \to 0$ yields $h(U+\epsilon W) \to h(U)$ along any bounded-second-moment sequence. **Sound.**
- **Section 1 (lines 73–91, Donsker–Varadhan lower bound):** Centering $W$ to $\tilde{W} = W - \mathbb{E}W$ leaves $I(W; U+\epsilon W) = I(\tilde{W}; U+\epsilon\tilde{W})$ invariant without shifting $U$. The Jacobian sign matches $\operatorname{Tr}(C D\phi) = \operatorname{div}(C\phi)$ since $C = C^{\mathsf T}$. Every Taylor remainder is correctly controlled by $\|D^2\phi\|_\infty$, $2R$, and $\operatorname{Tr}(C)$. **Sound** (and sharpened in Claim 2 below).
- **Section 1 (lines 93–95, weak score Riesz representation):** $C_c^\infty(\mathbb{R}^d; \mathbb{R}^d)$ is dense in $L^2(P_U; (\mathbb{R}^d, \langle\cdot, C\cdot\rangle))$ for any Borel probability measure $P_U$ and $C \succ 0$. Testing $\phi(u) = \psi(u) C^{-1} e_k$ recovers $\partial_k p_U = -p_U b_k$ distributionally with $p_U b_k \in L^1(\mathbb{R}^d)$. **Sound.**
- **Section 1 (lines 97–108, Gaussian-component equality):** Differentiating the Gaussian kernel under the mixture is valid because $\nabla\varphi_\Gamma, \nabla^2\varphi_\Gamma$ are uniformly bounded; $\nabla^2\ell = -\Gamma^{-1} + \Gamma^{-1}\operatorname{Cov}(G_\Gamma\mid U)\Gamma^{-1} \succeq -\Gamma^{-1}$ and $-\mathbb{E}\nabla^2\ell = J(U)$ by total covariance. Substituting $u = z - \epsilon w$ confirms $\mathbb{E}_U[\ell(U) - \ell(U+\epsilon w)] = D(P_{U+\epsilon w}\|P_U)$, and $I(W; U+\epsilon W) \le \mathbb{E}_W D(P_{U+\epsilon W\mid W}\|P_U)$ by the compensation identity. Reverse Fatou applies with dominating function $\frac{1}{2}W^{\mathsf T}\Gamma^{-1}W \in L^1$. **Sound** (and generalized in Claim 3(a) below).
- **Section 2 (lines 110–133, small common summand and uniformity):** $W$ having a density forces $C \succ 0$; $X+Y$ inherits finite entropy and second moment from Section 1. Whitening by $C^{-1/2}$ maps $N \mapsto (\det C)^{-1/d} N$ and $J \mapsto \mathcal{J}_C$, converting Courtade (2018, Theorem 4) into eq. (3). Translation admissibility of $\phi_z(u) = \phi(u+z)$ gives $\mathcal{J}_C(U+G_{\delta I}) \le \mathcal{J}_C(U)$ in two lines, allowing $\delta \downarrow 0$ via Section 1's entropy continuity. Uniformity holds in both finite and infinite Fisher cases (choosing one $\phi$ exceeding any finite target when $\mathcal{J}_C = \infty$). **Sound** (with centering redundant as noted in Claim 1).
- **Section 3 (lines 135–145, bump rare-event counterexample):** Every numerical inequality is verified in exact rational arithmetic in `code/verify_2026_12_13_audit.py`: $q_1 \le 0.062501 < 1/12 < e^{-1}$, off-event maximum $\frac{1}{4} + (R_{j-1} + \frac{1}{8})/R_j \le \frac{5}{16} < \frac{1}{2}$ for $j=1$ and $\le \frac{1}{4} + 2^{-7} + 2^{-11} < \frac{1}{2}$ for $j \ge 2$, disjoint supports $[R_j, R_j+\frac{1}{8}]$ yield $J(W) = J(B) < \infty$ and $h(W) = h(B) + H(V) < \infty$, and $2 R_j^2 p_j \log(1/p_j) = \frac{1}{2j^2}\log(4j^2) + j\log 2 > j\log 2 \to \infty$. **Sound.** The only minor gap is that the verification script referenced on line 150 was not saved in `code/`; our independent script remedies this.

---

### 2. Proof of Claim 2 (Non-asymptotic weak-signal lower bound)

Replace $W$ by $\tilde{W} := W - \mathbb{E}[W]$; since $U + \epsilon W = (U + \epsilon\tilde{W}) + \epsilon\mathbb{E}[W]$ and $w \mapsto w - \mathbb{E}[W]$, $z \mapsto z - \epsilon\mathbb{E}[W]$ are bijections, $I(W; U + \epsilon W) = I(\tilde{W}; U + \epsilon\tilde{W})$. Set $W_R := \tilde{W}\mathbf{1}_{\{\|\tilde{W}\| \le R\}}$, $T_R := \tilde{W}\mathbf{1}_{\{\|\tilde{W}\| > R\}}$, $\mu_R := \mathbb{E}[W_R] = -\mathbb{E}[T_R]$, and $\psi_R(\tilde{W}) := W_R - \mu_R$. Notice two exact identities:
$$
\mathbb{E}[\tilde{W}\psi_R(\tilde{W})^{\mathsf T}]
= \mathbb{E}[\tilde{W} W_R^{\mathsf T}] - \mathbb{E}[\tilde{W}]\mu_R^{\mathsf T}
= \mathbb{E}[W_R W_R^{\mathsf T}]
= C - \mathbb{E}[T_R T_R^{\mathsf T}],
$$
and
$$
C_R := \mathbb{E}[\psi_R(\tilde{W})\psi_R(\tilde{W})^{\mathsf T}]
= \mathbb{E}[W_R W_R^{\mathsf T}] - \mu_R\mu_R^{\mathsf T}
\preceq \mathbb{E}[W_R W_R^{\mathsf T}]
\preceq C.
$$
Also $\|\psi_R(\tilde{W})\| \le \|W_R\| + \|\mu_R\| \le 2R$.

Fix $\phi \in C_c^\infty(\mathbb{R}^d; \mathbb{R}^d)$, let $Z_\epsilon := U + \epsilon\tilde{W}$, $P := P_{\tilde{W}, Z_\epsilon}$, $Q := P_{\tilde{W}} \otimes P_{Z_\epsilon}$, and $F_\epsilon(w, z) := \epsilon\psi_R(w)^{\mathsf T}\phi(z)$. Since $|F_\epsilon| \le 2\epsilon R\|\phi\|_\infty =: a$, the Donsker–Varadhan variational formula holds for arbitrary probability measures $P, Q$ (even if $I = \infty$):
$$
I(W; U + \epsilon W) = D(P\|Q) \ge \mathbb{E}_P[F_\epsilon] - \log\mathbb{E}_Q[e^{F_\epsilon}] \ge \mathbb{E}_P[F_\epsilon] - (\mathbb{E}_Q[e^{F_\epsilon}] - 1),
$$
using $\log(1+u) \le u$.

**Joint term $\mathbb{E}_P[F_\epsilon]$.** Since $\mathbb{E}[\psi_R(\tilde{W})] = 0$ and $U \perp \tilde{W}$, write $r(u, v) := \phi(u+v) - \phi(u) - D\phi(u)v$. Then
$$
\mathbb{E}_P[F_\epsilon]
= \epsilon^2\operatorname{Tr}\bigl(\mathbb{E}[D\phi(U)]\,\mathbb{E}[\tilde{W}\psi_R(\tilde{W})^{\mathsf T}]\bigr)
  + \epsilon\,\mathbb{E}[\psi_R(\tilde{W})^{\mathsf T} r(U, \epsilon\tilde{W})].
$$
For the main term, $|\operatorname{Tr}(\mathbb{E}[D\phi(U)]\mathbb{E}[T_R T_R^{\mathsf T}])| = |\mathbb{E}[T_R^{\mathsf T} D\phi(U) T_R]| \le \|D\phi\|_{\mathrm{op},\infty}\eta_W(R)$. For the remainder:
- In part (a), Taylor's theorem gives $\|r(u, \epsilon\tilde{W})\| \le \frac{1}{2}\|D^2\phi\|_\infty \epsilon^2 \|\tilde{W}\|^2$, so using $\|\psi_R(\tilde{W})\| \le 2R$ gives $|\epsilon\,\mathbb{E}[\psi_R^{\mathsf T} r]| \le \epsilon^3 R \|D^2\phi\|_\infty \operatorname{Tr}(C)$.
- In part (b), interpolating $\|r(u, v)\| \le 2\|D\phi\|_{\mathrm{op},\infty}\|v\|$ and $\|r(u, v)\| \le \frac{1}{2}\|D^2\phi\|_\infty\|v\|^2$ with exponent $p-2 \in (0, 1]$ yields
  $$
  \|r(u, \epsilon\tilde{W})\| \le (2\|D\phi\|_{\mathrm{op},\infty})^{3-p}(\tfrac{1}{2}\|D^2\phi\|_\infty)^{p-2} \epsilon^{p-1}\|\tilde{W}\|^{p-1}.
  $$
  By Hölder's inequality (exponents $p$ and $\frac{p}{p-1}$) and Minkowski's inequality $\|\psi_R(\tilde{W})\|_{L^p} \le \|W_R\|_{L^p} + \|\mathbb{E}W_R\| \le 2\|\tilde{W}\|_{L^p}$,
  $$
  \mathbb{E}[\|\psi_R(\tilde{W})\|\|\tilde{W}\|^{p-1}] \le \|\psi_R(\tilde{W})\|_{L^p} M_p^{(p-1)/p} \le 2 M_p.
  $$
  Moreover, $\eta_W(R) \le R^{-(p-2)} M_p = (2\|\phi\|_\infty)^{p-2}\epsilon^{p-2} M_p$ when $R = (2\epsilon\|\phi\|_\infty)^{-1}$.

**Product term $\mathbb{E}_Q[e^{F_\epsilon}] - 1$.** Since $|x| \le a$ implies $e^x \le 1 + x + \frac{1}{2}x^2 + \frac{e^a}{6}|x|^3$ (using $(m+3)! \ge 6\cdot m!$) and $\mathbb{E}_Q[F_\epsilon] = 0$,
$$
\mathbb{E}_Q[e^{F_\epsilon}] - 1
\le \frac{\epsilon^2}{2}\mathbb{E}[\phi(Z_\epsilon)^{\mathsf T} C_R \phi(Z_\epsilon)]
    + \frac{e^a}{6}\mathbb{E}_Q[|F_\epsilon|^3].
$$
Because $C_R \preceq C$, we have both $\phi(U)^{\mathsf T} C_R \phi(U) \le \phi(U)^{\mathsf T} C \phi(U)$ and $\|C_R\|_{\mathrm{op}} \le \|C\|_{\mathrm{op}}$, while
$$
|\phi(Z_\epsilon)^{\mathsf T} C_R \phi(Z_\epsilon) - \phi(U)^{\mathsf T} C_R \phi(U)|
= |(\phi(Z_\epsilon)-\phi(U))^{\mathsf T} C_R (\phi(Z_\epsilon)+\phi(U))|
\le 2\|\phi\|_\infty\|C\|_{\mathrm{op}}\|D\phi\|_{\mathrm{op},\infty}\,\epsilon\|\tilde{W}\|,
$$
whose expectation is at most $2\epsilon\|\phi\|_\infty\|D\phi\|_{\mathrm{op},\infty}\|C\|_{\mathrm{op}}(\operatorname{Tr}C)^{1/2}$.
For the cubic term:
- In part (a), $|F_\epsilon|^3 \le a F_\epsilon^2$, so $\frac{e^a}{6}\mathbb{E}_Q[|F_\epsilon|^3] \le \frac{e^a}{6}(2\epsilon R\|\phi\|_\infty)\epsilon^2\|\phi\|_\infty^2\|C\|_{\mathrm{op}} = \frac{e^a}{3}\epsilon^3 R\|\phi\|_\infty^3\|C\|_{\mathrm{op}}$.
- In part (b), $R = (2\epsilon\|\phi\|_\infty)^{-1}$ sets $a = 1$, so $|F_\epsilon|^3 \le |F_\epsilon|^p \le \epsilon^p\|\phi\|_\infty^p\|\psi_R(\tilde{W}')\|^p$, whose expectation is at most $\epsilon^p\|\phi\|_\infty^p 2^p M_p$, giving $\frac{2^p e}{6}\|\phi\|_\infty^p M_p\epsilon^p$.

Multiplying $\mathbb{E}_P[F_\epsilon] - (\mathbb{E}_Q[e^{F_\epsilon}] - 1)$ by $2/\epsilon^2$ yields (A1) and (A2). Letting $\epsilon \downarrow 0$ with $R$ fixed, then $R \to \infty$, then taking $\sup_\phi$ gives $\liminf_{\epsilon\downarrow 0} 2I(W; U+\epsilon W)/\epsilon^2 \ge \mathcal{J}_C(U)$ (uniformly when $\sup_W \eta_W(R) \to 0$). $\square$

---

### 3. Proof of Claim 3 ($\Lambda$-smooth potentials and sharp $\alpha = 2$ phase transition)

#### Part (a): $\Lambda$-smooth potentials
Let $p_U = e^{-V} > 0$ with $V \in C^2(\mathbb{R}^d)$ and $\nabla^2 V(u) \preceq \Lambda$ for all $u \in \mathbb{R}^d$.

1. *Symmetric KL bound and integrability:* Fix $v \in \mathbb{R}^d$ and $t > 0$, and put $g_\pm(u) := V(u \pm tv) - V(u) = \log\frac{p_U(u)}{p_U(u\pm tv)}$. For any two mutually equivalent probability measures $P, Q$, $\int (\log\frac{dP}{dQ})_- dP = \int_{\{r<1\}} (-r\log r)\, dQ \le e^{-1} < \infty$; hence $(g_+)_-, (g_-)_- \in L^1(P_U)$. By Taylor's theorem and $\nabla^2 V \preceq \Lambda$,
   $$
   g_+(u) + g_-(u) = t^2\int_0^1 (1-s)\, v^{\mathsf T}\bigl(\nabla^2 V(u+stv) + \nabla^2 V(u-stv)\bigr) v\, ds \le t^2 v^{\mathsf T}\Lambda v
   $$
   everywhere. Thus $(g_+)_+ \le t^2 v^{\mathsf T}\Lambda v + (g_-)_- \in L^1(P_U)$ (and similarly for $g_-$), so $g_\pm \in L^1(P_U)$ and
   $$
   0 \le D(P_{U+tv}\|P_U) + D(P_{U-tv}\|P_U) = \int p_U(u)(g_+(u) + g_-(u))\, du \le t^2 v^{\mathsf T}\Lambda v.
   $$

2. *Score bound $J(U) \preceq \Lambda$:* Fix a unit vector $v$ and let $W_0$ be symmetric Rademacher on $\{\pm v\}$ independent of $U$, so $\operatorname{Cov}(W_0) = v v^{\mathsf T} \succeq 0$. By the compensation identity (valid since $\mathbb{E}_{W_0} D(P_{U+\epsilon W_0\mid W_0}\|P_U) \le \frac{\epsilon^2}{2} v^{\mathsf T}\Lambda v < \infty$),
   $$
   I(W_0; U + \epsilon W_0) \le \frac{1}{2}\bigl(D(P_{U+\epsilon v}\|P_U) + D(P_{U-\epsilon v}\|P_U)\bigr) \le \frac{\epsilon^2}{2} v^{\mathsf T}\Lambda v.
   $$
   Applying Claim 2(a) with singular $C = v v^{\mathsf T}$ yields $\mathcal{J}_{v v^{\mathsf T}}(U) \le v^{\mathsf T}\Lambda v$. Testing $\phi(u) = \psi(u) v$ for any $\psi \in C_c^1(\mathbb{R}^d; \mathbb{R})$ (approximable in $C_c^1$ by $C_c^\infty$) and integrating by parts gives
   $$
   \int p_U(u)\bigl(2\psi(u)(v^{\mathsf T}\nabla V(u)) - \psi(u)^2\bigr)\, du \le v^{\mathsf T}\Lambda v.
   $$
   Choosing $\psi_n(u) = \chi(\|u\|/n)\, v^{\mathsf T}\nabla V(u)$ where $\chi \in C_c^\infty(\mathbb{R})$ satisfies $0 \le \chi \le 1$, $\chi = 1$ on $[0, 1]$, and $\chi = 0$ on $[2, \infty)$, the integrand satisfies $(2\chi - \chi^2)(v^{\mathsf T}\nabla V)^2 \ge \chi^2(v^{\mathsf T}\nabla V)^2 \ge 0$. Monotone convergence as $n \to \infty$ gives $\mathbb{E}[(v^{\mathsf T}\nabla V(U))^2] \le v^{\mathsf T}\Lambda v$. Hence $\nabla V \in L^2(P_U)$ and $J(U) \preceq \Lambda$.

3. *Zero mean score and Hessian identity:* Since $\nabla V \in L^1(P_U)$ and $g_+(u) \le t v^{\mathsf T}\nabla V(u) + \frac{t^2}{2} v^{\mathsf T}\Lambda v$ pointwise with both sides in $L^1(P_U)$, dividing $0 \le D(P_{U+tv}\|P_U) \le t\mathbb{E}[v^{\mathsf T}\nabla V(U)] + \frac{t^2}{2} v^{\mathsf T}\Lambda v$ by $t \downarrow 0$ gives $\mathbb{E}[v^{\mathsf T}\nabla V(U)] \ge 0$; replacing $v$ by $-v$ gives $\mathbb{E}[\nabla V(U)] = 0$.
   Next, let $\chi_R(u) := \chi(\|u\|/R)$ with $\chi$ nonincreasing on $[0,\infty)$ and $|\chi'| \le 2$, and set $g(u) := v^{\mathsf T}\nabla V(u)$. Integrating by parts against $\chi_R p_U \in C_c^2(\mathbb{R}^d)$,
   $$
   \int \chi_R p_U\, v^{\mathsf T}\nabla^2 V\, v = \int \chi_R p_U g^2 - \int (v^{\mathsf T}\nabla\chi_R) p_U g.
   $$
   As $R \to \infty$, $|\int (v^{\mathsf T}\nabla\chi_R) p_U g| \le \frac{2}{R}\mathbb{E}|g(U)| \to 0$ and $\int \chi_R p_U g^2 \to v^{\mathsf T} J(U) v$. Subtracting from $v^{\mathsf T}\Lambda v \int \chi_R p_U$ and applying monotone convergence to the nonnegative integrand $p_U v^{\mathsf T}(\Lambda - \nabla^2 V)v$ yields $\mathbb{E}[v^{\mathsf T}(\Lambda - \nabla^2 V(U)) v] = v^{\mathsf T}(\Lambda - J(U)) v < \infty$. Thus $\nabla^2 V(U) \in L^1(P_U)$ and (by polarization) $\mathbb{E}[\nabla^2 V(U)] = J(U)$.

4. *Reverse Fatou upper bound:* For any independent $W$ with finite second moment, center to $\tilde{W} = W - \mathbb{E}[W]$ and define
   $$
   Y_\epsilon := \frac{V(U + \epsilon\tilde{W}) - V(U) - \epsilon\tilde{W}^{\mathsf T}\nabla V(U)}{\epsilon^2} \le \frac{1}{2}\tilde{W}^{\mathsf T}\Lambda\tilde{W} \in L^1.
   $$
   For each fixed $w$, Step 1 showed $V(U+\epsilon w) - V(U) \in L^1(P_U)$ with expectation $D(P_{U+\epsilon w}\|P_U)$, and $\mathbb{E}[\nabla V(U)] = 0$, so $\mathbb{E}[Y_\epsilon] = \epsilon^{-2}\mathbb{E}_W D(P_{U+\epsilon\tilde{W}\mid W}\|P_U) \le \frac{1}{2}\operatorname{Tr}(\Lambda C)$. By the compensation identity, $I(W; U+\epsilon W) \le \epsilon^2\mathbb{E}[Y_\epsilon] \le \frac{\epsilon^2}{2}\operatorname{Tr}(\Lambda C)$ for all $\epsilon > 0$. Since $Y_\epsilon \to \frac{1}{2}\tilde{W}^{\mathsf T}\nabla^2 V(U)\tilde{W}$ pointwise as $\epsilon\downarrow 0$, Reverse Fatou gives
   $$
   \limsup_{\epsilon\downarrow 0}\frac{2 I(W; U+\epsilon W)}{\epsilon^2} \le 2\limsup_{\epsilon\downarrow 0}\mathbb{E}[Y_\epsilon] \le \mathbb{E}[\tilde{W}^{\mathsf T}\nabla^2 V(U)\tilde{W}] = \operatorname{Tr}(C J(U)).
   $$
   Combining with Claim 2(a) ($\liminf \ge \mathcal{J}_C(U) = \operatorname{Tr}(C J(U))$) establishes (A3).

5. *Closure and examples:* For any finite mixture $p = \sum_k w_k p_k$ with $\nabla^2(-\log p_k) \preceq \Lambda$, differentiating twice gives $\nabla^2\log p = \mathbb{E}[\nabla^2\log p_K\mid U=u] + \operatorname{Cov}(\nabla\log p_K\mid U=u) \succeq -\Lambda$, so $\nabla^2(-\log p) \preceq \Lambda$; the same formula holds for Gaussian convolution $U_0 + G_\Gamma$ with $\Lambda = \Gamma^{-1}$. For $V_\alpha(x) = (1+x^2)^{\alpha/2}$,
   $$
   V_\alpha''(x) = \alpha(1+x^2)^{\alpha/2 - 2}\bigl(1 + (\alpha - 1)x^2\bigr),
   $$
   which satisfies $V_\alpha''(x) \le \alpha$ everywhere on $\mathbb{R}$ whenever $0 < \alpha \le 2$ (and $V_\alpha''(x) \ge \alpha$ everywhere when $\alpha > 2$). For multivariate Cauchy / Student-$t_\nu$, $V(u) = \frac{\nu+d}{2}\log(1 + \|u\|^2/\nu)$ has $\nabla^2 V(u) \preceq \frac{\nu+d}{\nu} I_d$.

#### Part (b): Universal Gaussian-mixture $W$ and divergence for every $\alpha > 2$
Let $V$ be discrete with $R_j := \exp(2^j)$ and $p_j := (4 j^2 R_j^2)^{-1}$ for $j \ge 1$, and remaining mass $p_0 := 1 - \sum_{j=1}^\infty p_j > 0.99$ at $R_0 := 0$. Let $W := V + G_1$ with $G_1 \sim \mathcal{N}(0, 1)$ independent of $V$. Then:
- $W$ has a strictly positive real-analytic $C^\infty(\mathbb{R})$ density;
- $\mathbb{E}[V^2] = \frac{1}{4}\sum_{j=1}^\infty j^{-2} = \frac{\pi^2}{24} < \infty$, so $\mathbb{E}[W^2] < \infty$;
- Since $W$ contains an independent standard Gaussian summand, $J(W) \le 1$ and $h(G_1) \le h(W) \le \frac{1}{2}\log(2\pi e\operatorname{Var}(W))$, so $h(W)$ is finite.

Note that $p_{k+1}/p_k < R_k^2/R_{k+1}^2 = \exp(-2^{k+1}) \le e^{-4} < \frac{1}{2}$, so $q_j := \sum_{k \ge j} p_k$ satisfies $p_j \le q_j \le 2 p_j < e^{-1}$ for all $j \ge 1$.

Now fix any $\alpha > 2$ and let $U_\alpha \sim p_\alpha(x) = Z_\alpha^{-1}\exp(-(1+x^2)^{\alpha/2})$, independent of $(V, G_1)$. For every $t \ge 1$, since $(1+x^2)^{\alpha/2} \ge x^\alpha$ and $x^{\alpha-1} \ge 1$ for $x \ge 1$,
$$
\mathbb{P}(U_\alpha \ge t) \le \frac{1}{Z_\alpha}\int_t^\infty x^{\alpha-1} e^{-x^\alpha}\, dx = C_\alpha e^{-t^\alpha}, \qquad C_\alpha := \frac{1}{\alpha Z_\alpha}.
$$
For each $j \ge 3$, define
$$
T_j := 2\Bigl(\log\frac{2 C_\alpha}{p_j}\Bigr)^{1/\alpha}, \qquad \epsilon_j := \frac{2 T_j}{R_j}.
$$
Notice $T_j = \Theta(2^{j/\alpha})$ and $\epsilon_j \to 0$. Set $E_j := \mathbf{1}_{\{V \ge R_j\}}$ and $\hat{E}_j := \mathbf{1}_{\{U_\alpha + \epsilon_j W \ge T_j\}}$. Since $V \to W \to (U_\alpha + \epsilon_j W)$ forms a Markov chain (given $W$, $U_\alpha + \epsilon_j W$ is independent of $V$), data processing gives $I(W; U_\alpha + \epsilon_j W) \ge I(E_j; \hat{E}_j)$.

Let $a_j := \mathbb{P}(\hat{E}_j = 1 \mid E_j = 1)$ and $b_j := \mathbb{P}(\hat{E}_j = 1 \mid E_j = 0)$.
- *True positive rate:* On $\{V \ge R_j\}$, $\epsilon_j V \ge \epsilon_j R_j = 2 T_j$, so $U_\alpha + \epsilon_j W \ge T_j$ holds whenever $U_\alpha + \epsilon_j G_1 \ge -T_j$. By symmetry of $U_\alpha + \epsilon_j G_1$ around $0$ and $T_j > 0$, $a_j \ge \mathbb{P}(U_\alpha + \epsilon_j G_1 \ge 0) = \frac{1}{2}$.
- *False positive rate:* On $\{V < R_j\}$, we have $V \le R_{j-1}$, and for $j \ge 2$, $R_{j-1}/R_j = \exp(-2^{j-1}) \le e^{-2} < \frac{1}{6}$, so $\epsilon_j V \le \frac{1}{3} T_j$. Hence $\{U_\alpha + \epsilon_j W \ge T_j\} \subseteq \{U_\alpha \ge \frac{1}{2} T_j\} \cup \{\epsilon_j G_1 \ge \frac{1}{6} T_j\}$. By definition of $T_j$ (once $T_j \ge 2$), $\mathbb{P}(U_\alpha \ge \frac{1}{2} T_j) \le C_\alpha \exp(-(T_j/2)^\alpha) = \frac{1}{2} p_j$. For the Gaussian term, $\mathbb{P}(\epsilon_j G_1 \ge \frac{1}{6} T_j) = \mathbb{P}(G_1 \ge R_j/12) \le \exp(-R_j^2/288) \le \frac{1}{2} p_j$ for all $j \ge 3$ (since $R_j^2/288 \ge e^{16}/288 > 3\times 10^4 \gg \log(8 j^2 R_j^2)$). Thus $b_j \le p_j \le q_j$ for all sufficiently large $j$.

Now bound $I(E_j; \hat{E}_j)$: writing $r_j := \mathbb{P}(\hat{E}_j = 1) = q_j a_j + (1-q_j)b_j \le 2 q_j$,
$$
I(E_j; \hat{E}_j)
\ge q_j D_{\mathrm{KL}}(\mathrm{Bern}(a_j)\|\mathrm{Bern}(r_j))
= q_j\Bigl(a_j\log\frac{1}{r_j} + (1-a_j)\log\frac{1}{1-r_j} - h_2(a_j)\Bigr)
\ge q_j\Bigl(\frac{1}{2}\log\frac{1}{2 q_j} - \log 2\Bigr)
= \frac{q_j}{2}\log\frac{1}{q_j} - \frac{3\log 2}{2} q_j.
$$
Using $p_j \le q_j \le 2 p_j < e^{-1}$ and monotonicity of $q\log(1/q)$ on $[0, e^{-1}]$, for all large $j$ (once $\log(1/p_j) \ge 12\log 2$),
$$
I(W; U_\alpha + \epsilon_j W) \ge \frac{1}{4} p_j \log(1/p_j).
$$
Therefore,
$$
\frac{2 I(W; U_\alpha + \epsilon_j W)}{\epsilon_j^2}
\ge \frac{R_j^2 p_j \log(1/p_j)}{8 T_j^2}
= \frac{\log(4j^2) + 2\cdot 2^j}{128 j^2 \bigl(\log(8 C_\alpha j^2) + 2\cdot 2^j\bigr)^{2/\alpha}}
\sim \frac{2^{1 - 2/\alpha}}{128}\,\frac{2^{j(1 - 2/\alpha)}}{j^2} \longrightarrow +\infty
$$
as $j \to \infty$, since $\alpha > 2$ implies $1 - 2/\alpha > 0$. $\square$

---

### 4. Proof of Claim 4 (Matrix reverse EPI and three-term decomposition)

**Part (a):** By `2026-12-13-codex-scheduled.md` eq. (3), for every $M \succ 0$,
$$
\frac{N(X) N(Y)}{d}\operatorname{Tr}\bigl(M(J(X) + J(Y))\bigr) \ge (\det M)^{1/d} N(X + Y).
$$
Since $X, Y$ have finite second moments and finite weak-score Fisher matrices, the matrix Cramér–Rao inequality gives $J(X) \succeq \operatorname{Cov}(X)^{-1} \succ 0$ and $J(Y) \succeq \operatorname{Cov}(Y)^{-1} \succ 0$, so $J(X) + J(Y) \succ 0$. Setting $M := (J(X) + J(Y))^{-1} \succ 0$ makes $\operatorname{Tr}(M(J(X)+J(Y))) = d$ and $(\det M)^{1/d} = \det(J(X)+J(Y))^{-1/d}$, yielding (A5). For Gaussians $X \sim \mathcal{N}(\mu_X, A)$, $Y \sim \mathcal{N}(\mu_Y, B)$, $\det(A)^{1/d}\det(B)^{1/d}\det(A^{-1}+B^{-1})^{1/d} = \det(A(A^{-1}+B^{-1})B)^{1/d} = \det(A+B)^{1/d}$.

Now assume $Y \sim \mathcal{N}(\mu, B)$ with $B \succ 0$. By affine invariance (multiplying $X, Y$ by $B^{-1/2}$ and centering), we may assume $Y = Z \sim \mathcal{N}(0, I_d)$. By de Bruijn's identity along $t \mapsto X + \sqrt{t} Z$ and the matrix Blachman–Stam inequality $J(X + \sqrt{t} Z) \preceq (J(X)^{-1} + t I_d)^{-1}$ for all $t > 0$,
$$
\log\frac{N(X+Z)}{N(X)}
= \frac{1}{d}\int_0^1 \operatorname{Tr}\bigl(J(X+\sqrt{t}Z)\bigr)\, dt
\le \frac{1}{d}\int_0^1 \operatorname{Tr}\bigl((J(X)^{-1} + t I_d)^{-1}\bigr)\, dt
= \frac{1}{d}\log\frac{\det(J(X)^{-1}+I_d)}{\det(J(X)^{-1})}
= \frac{1}{d}\log\det(J(X)+I_d).
$$
Exponentiating gives $N(X+Z) \le N(X)\det(J(X)+I_d)^{1/d}$. If equality holds, continuity in $t \in (0, 1)$ forces $\operatorname{Tr} J(X+\sqrt{t}Z) = \operatorname{Tr}((J(X)^{-1} + t I_d)^{-1})$ for all $t \in (0, 1)$, hence equality in matrix Blachman–Stam at $t = \frac{1}{2}$. Setting $A := J(X)^{-1}(J(X)^{-1} + t I_d)^{-1} \in (0, I_d)$ and $s_X$ for the weak score of $X$, the score-projection identity $\mathbb{E}[\|(I-A)s_X(X) - A t^{-1/2} Z - s_{X+\sqrt{t}Z}(X+\sqrt{t}Z)\|^2] = \operatorname{Tr}((J(X)^{-1}+t I_d)^{-1} - J(X+\sqrt{t}Z)) = 0$ forces $(I-A)s_X(X) - A t^{-1/2} Z = g(X+\sqrt{t}Z)$ a.s., i.e., $s_X(X) + J(X) X = h(X+\sqrt{t}Z)$ a.s. (since $(I-A)^{-1} A t^{-1} = J(X)$). Because $Z$ is independent of $X$ with full support on $\mathbb{R}^d$, $s_X(X) + J(X) X$ must be a.s. constant, so $\nabla\log p_X(x) = -J(X)x + c$ a.e., forcing $X$ to be Gaussian.

**Part (b):** Identity (A6) follows immediately from `2026-12-13-codex-scheduled.md` eq. (2) by adding and subtracting $(\det C)^{1/d} N(X) N(Y) \det(J(X)+J(Y))^{1/d} = N(X)N(Y)(\det M)^{1/d}$ and $(\det C)^{1/d} N(X+Y)$. Nonnegativity of (I) is Gaussian maximum entropy; (II) $\ge 0$ is (A5); (III) $\ge 0$ is AM–GM on the eigenvalues of $M$, with equality iff $M \propto I_d \iff C \propto (J(X)+J(Y))^{-1}$. For the constructive cutoff when $X$ (say) is $\Lambda$-smooth and $M_p = \mathbb{E}\|\tilde{W}\|^p < \infty$ ($p \in (2, 3]$): $X+Y$ is also $\Lambda$-smooth (Claim 3(a)), so $N(X+Y+\epsilon W) \le N(X+Y)\exp(\frac{\epsilon^2}{d}\operatorname{Tr}(\Lambda C))$; choosing explicit test fields $\phi_X, \phi_Y \in C_c^\infty$ such that $\frac{N(X)N(Y)}{d}(\mathcal{F}_C(X;\phi_X)+\mathcal{F}_C(Y;\phi_Y)) > N(W)N(X+Y)$ and substituting (A2) yields an explicit polynomial inequality in $\epsilon$ satisfied on $(0, \epsilon_0]$. $\square$

---

### 5. Proof of Claim 5 (Full $GL_d(\mathbb{R})$ small-matrix neighborhood)

First we establish a variational Cramér–Rao lower bound for any nonzero $S \succeq 0$ and any random vector $U$ with finite second moment:
$$
\mathcal{J}_S(U) \;\ge\; \frac{v^{\mathsf T} S v}{\operatorname{Var}(v^{\mathsf T} U)} \;>\; 0 \qquad \text{for every unit } v \text{ with } v^{\mathsf T} S v > 0.
\tag{A8}
$$
*Proof of (A8):* Translate $U$ to zero mean. Let $\chi \in C_c^\infty(\mathbb{R})$ satisfy $0 \le \chi \le 1$, $\chi = 1$ on $[0, 1]$, $\chi = 0$ on $[2, \infty)$, $|\chi'| \le 2$, and test $\phi_R(u) := t\,\chi(\|u\|/R)(v^{\mathsf T} u) v \in C_c^\infty(\mathbb{R}^d;\mathbb{R}^d)$. Then
$$
\operatorname{Tr}(S D\phi_R(u)) = t(v^{\mathsf T} S v)\chi(\|u\|/R) + t(v^{\mathsf T} u)\frac{\chi'(\|u\|/R)}{R}\frac{u^{\mathsf T} S v}{\|u\|}.
$$
The second term is bounded in magnitude by $4|t|\|S v\|\|u\|\mathbf{1}_{\{\|u\| \ge R\}}/R \cdot \|u\|/\|u\| \le 4|t|\|S v\|\mathbf{1}_{\{\|u\| \ge R\}} \cdot (\|u\|/R)$ — more precisely, on $R \le \|u\| \le 2R$, $|v^{\mathsf T} u|/R \le 2$ and $|u^{\mathsf T} S v|/\|u\| \le \|S v\|$, so the second term is bounded by $4|t|\|S v\|\mathbf{1}_{\{\|u\|\ge R\}} \to 0$ in $L^1$ by dominated convergence. Likewise $\mathbb{E}[\chi(\|U\|/R)] \to 1$ and $\mathbb{E}[\phi_R(U)^{\mathsf T} S \phi_R(U)] = t^2(v^{\mathsf T} S v)\mathbb{E}[\chi(\|U\|/R)^2(v^{\mathsf T} U)^2] \to t^2(v^{\mathsf T} S v)\operatorname{Var}(v^{\mathsf T} U)$. Taking $R \to \infty$ gives $\mathcal{J}_S(U) \ge (v^{\mathsf T} S v)(2t - t^2\operatorname{Var}(v^{\mathsf T} U))$; optimizing at $t = 1/\operatorname{Var}(v^{\mathsf T} U)$ yields (A8).

Now suppose for contradiction that (A7) fails: there exist $\eta < N(X+Y)((\det C)^{1/d} - N(W))$ and a sequence $T_n \in GL_d(\mathbb{R})$ with $s_n := \|T_n\|_{\mathrm{op}} \to 0$ such that $\Delta(X, Y, T_n W)/|\det T_n|^{2/d} \le \eta$ for all $n$. Put $\hat{T}_n := T_n/s_n$, so $\|\hat{T}_n\|_{\mathrm{op}} = 1$. Passing to a subsequence by compactness, $\hat{T}_n \to \hat{T}$ in operator norm with $\|\hat{T}\|_{\mathrm{op}} = 1$. Let $W_n := \hat{T}_n \tilde{W}$ (where $\tilde{W} = W - \mathbb{E}[W]$), so $T_n \tilde{W} = s_n W_n$, $C_n := \operatorname{Cov}(W_n) = \hat{T}_n C \hat{T}_n^{\mathsf T} \to \hat{C} := \hat{T} C \hat{T}^{\mathsf T} \succeq 0$, $\|W_n\| \le \|\tilde{W}\|$ pointwise, $\eta_{W_n}(R) \le \eta_W(R)$, and $\operatorname{Tr}(C_n) \le \operatorname{Tr}(C)$.

Applying (A1) to $W_n$ at scale $\epsilon = s_n$ for any fixed $\phi \in C_c^\infty$ and $R > 0$, letting $n \to \infty$, then $R \to \infty$, then taking $\sup_\phi$, yields
$$
\liminf_{n\to\infty}\frac{2 I(W; X + T_n W)}{s_n^2} \ge \mathcal{J}_{\hat{C}}(X), \qquad
\liminf_{n\to\infty}\frac{2 I(W; Y + T_n W)}{s_n^2} \ge \mathcal{J}_{\hat{C}}(Y).
$$
Also $s_n W_n \to 0$ in $L^2$, so $N(X + Y + T_n W) \to N(X + Y)$. Using $e^z - 1 \ge z$,
$$
\frac{\Delta(X, Y, T_n W)}{s_n^2}
\ge \frac{N(X)N(Y)}{d}\left(\frac{2 I(W; X+T_n W)}{s_n^2} + \frac{2 I(W; Y+T_n W)}{s_n^2}\right)
    - |\det\hat{T}_n|^{2/d} N(W) N(X + Y + T_n W).
$$

- *Case 1 ($\det\hat{T} \ne 0$):* Then $\hat{C} \succ 0$ with $(\det\hat{C})^{1/d} = |\det\hat{T}|^{2/d}(\det C)^{1/d} > 0$. By eq. (3) of `2026-12-13-codex-scheduled.md` applied to $\hat{C}$,
  $$
  \liminf_{n\to\infty}\frac{\Delta(X, Y, T_n W)}{s_n^2}
  \ge |\det\hat{T}|^{2/d} N(X+Y)\bigl((\det C)^{1/d} - N(W)\bigr).
  $$
  Dividing by $|\det\hat{T}_n|^{2/d} \to |\det\hat{T}|^{2/d} > 0$ gives $\liminf \Delta(X,Y,T_n W)/|\det T_n|^{2/d} \ge N(X+Y)((\det C)^{1/d} - N(W)) > \eta$, contradiction.
- *Case 2 ($\det\hat{T} = 0$):* Since $\|\hat{T}\|_{\mathrm{op}} = 1$ and $C \succ 0$, picking $v$ with $\hat{T}^{\mathsf T} v \ne 0$ gives $v^{\mathsf T}\hat{C} v = (\hat{T}^{\mathsf T} v)^{\mathsf T} C (\hat{T}^{\mathsf T} v) > 0$. By (A8), $\mathcal{J}_{\hat{C}}(X) > 0$ and $\mathcal{J}_{\hat{C}}(Y) > 0$. Meanwhile $|\det\hat{T}_n|^{2/d} \to 0$. Hence
  $$
  \liminf_{n\to\infty}\frac{\Delta(X, Y, T_n W)}{s_n^2}
  \ge \frac{N(X)N(Y)}{d}\bigl(\mathcal{J}_{\hat{C}}(X) + \mathcal{J}_{\hat{C}}(Y)\bigr) > 0,
  $$
  so $\Delta(X, Y, T_n W)/|\det T_n|^{2/d} = (\Delta/s_n^2)\cdot|\det\hat{T}_n|^{-2/d} \to +\infty$, contradiction.

This proves (A7). Linear invariance $\Delta(X, Y, T W) = |\det T|^{4/d}\Delta(T^{-1} X, T^{-1} Y, W)$ gives the equivalent large-singular-value statement for $A = T^{-1}$ since $\sigma_{\min}(A) = \|T\|_{\mathrm{op}}^{-1}$. $\square$

## Verification

All proofs above are analytic. We wrote and executed an independent Python verification script `attempts/conditional-entropy-power-conjecture/code/verify_2026_12_13_audit.py` (passing with exit code `0` in $< 2\text{ s}$):

```sh
python3 attempts/conditional-entropy-power-conjecture/code/verify_2026_12_13_audit.py
```

Summary of numerical/exact checks performed:
1. **Exact rational checks of `2026-12-13-codex-scheduled.md`:** Verified $\det(A)\det(B)\det(A^{-1}+B^{-1}) = \det(A+B)$ and $(\frac{1}{2}\operatorname{Tr}(C(A^{-1}+B^{-1})))^2 \ge \det(C)\det(A^{-1}+B^{-1})$ in exact `Fraction` arithmetic on 125 2D positive-definite triples, and verified Claim 3's mass bound ($q_1 \le 0.06250095 < 1/12$), support separation, and $2 R_j^2 p_j \log(1/p_j) > j\log 2$ for $j = 1, \dots, 20$.
2. **Infinite-Fisher and non-smooth outer laws:** Checked $X \sim \mathrm{Unif}[-1,1]$ (infinite Fisher: $2 I_X/\epsilon^2 = \sqrt{3}/\epsilon \to \infty$) and $Y \sim \mathrm{Laplace}(1)$ ($J(Y)=1$, non-smooth at $0$: $2 I_Y/\epsilon^2 = 0.9931 \to 1.000$ at $\epsilon = 0.01$) with $W \sim \mathrm{Unif}[-\sqrt{3},\sqrt{3}]$.
3. **Claim 2 (non-asymptotic $p=3$ bound):** Verified (A2) at $\epsilon \in \{0.01, 0.005, 0.001\}$ for $U \sim \mathcal{N}(0,1)$, Rademacher $W$, and Schwartz test function $\phi(u) = u e^{-u^2/32}$ (smooth truncation outside $[-40, 40]$ perturbs norms by $< 10^{-20}$).
4. **Claim 3(a) ($\Lambda$-smooth potentials without Gaussian summands):** Verified $2 I(W; U+\epsilon W)/\epsilon^2 \to J(U)\operatorname{Var}(W)$ for standard Cauchy $U$ (infinite variance, $2$-smooth: $0.499875 \to 0.500000$ at $\epsilon = 0.02$) and $p_\alpha$ at $\alpha \in \{1.0, 1.5, 2.0\}$ (agreeing with $J(U_\alpha)$ to $< 2\times 10^{-3}$ at $\epsilon = 0.01$ and respecting the global $\alpha$-smooth upper bound).
5. **Claim 3(b) ($\alpha > 2$ phase transition):** Verified in log space for $\alpha \in \{2.5, 3.0, 4.0\}$ and $j = 3, \dots, 200$ that $W = V + G_1$ satisfies every tail inequality and the lower bound on $2 I(W; U_\alpha + \epsilon_j W)/\epsilon_j^2$ grows to $> 4.9\times 10^5$ ($\alpha=2.5$), $> 5.7\times 10^{13}$ ($\alpha=3.0$), and $> 7.0\times 10^{23}$ ($\alpha=4.0$) by $j = 200$.
6. **Claim 4 (Matrix reverse EPI & three-term decomposition):** Verified in $d = 2$ for $X = (\mathrm{Logistic}(1), \mathcal{N}(0, 2))$, $Y = \mathcal{N}(0, \operatorname{diag}(1, 0.5))$, and $C = \operatorname{diag}(3, 0.4)$ that $N(X)N(Y)\det(J(X)+J(Y))^{1/2} = 3.264308 > N(X+Y) = 3.255433$, and both Terms (II) $= 0.009722 > 0$ and (III) $= 0.893968 > 0$ are strictly positive even for Gaussian $W$ (Term (I) $= 0$).
7. **Claim 5 (Singular-limit matrix scaling):** Verified $T_\epsilon = \operatorname{diag}(\epsilon, \epsilon^2)$ in $d = 2$ with $X \sim \mathcal{N}(0,\operatorname{diag}(1,2))$, $Y \sim \mathcal{N}(0,\operatorname{diag}(2,1))$, $W \sim \mathrm{Unif}[-\sqrt{3},\sqrt{3}]^2$: $\Delta/\epsilon^2 \to 1.500$ (reaching $1.479$ at $\epsilon = 0.01$) and $\Delta/|\det T_\epsilon| \to +\infty$ ($147.9$ at $\epsilon = 0.01$).

## Dead ends

1. **Attempting to prove strictness of the matrix reverse EPI (A5) for arbitrary non-Gaussian $(X, Y)$ via whitening + Shannon's EPI:** Whitening by $(J(X)+J(Y))^{1/2}$ reduces (A5) to $\tilde{J}_X + \tilde{J}_Y = I_d$ and $N(\tilde{X})N(\tilde{Y}) \ge N(\tilde{X}+\tilde{Y})$. Matrix Stam plus trace AM–GM gives $N(\tilde{X})^{-1} + N(\tilde{Y})^{-1} \le (\det\tilde{J}_X)^{1/d} + (\det\tilde{J}_Y)^{1/d} \le \frac{1}{d}\operatorname{Tr}(\tilde{J}_X + \tilde{J}_Y) = 1$, i.e., $N(\tilde{X}) + N(\tilde{Y}) \le N(\tilde{X})N(\tilde{Y})$. However, this cannot be combined with Shannon's EPI $N(\tilde{X}+\tilde{Y}) \ge N(\tilde{X}) + N(\tilde{Y})$ to detect non-Gaussianity, because **non-proportional Gaussians** already achieve $N(\tilde{X}+\tilde{Y}) = N(\tilde{X})N(\tilde{Y}) > N(\tilde{X}) + N(\tilde{Y})$ strictly. Proving that equality in (A5) forces both $X$ and $Y$ to be Gaussian when neither is assumed Gaussian remains open (we proved it here when one summand is Gaussian).
2. **Attempting to lift Claim 5 to finite scales for non-Gaussian $(X, Y, W)$:** Integrating the small-scale bound along $t \mapsto t W$ fails because a non-Gaussian $W$ does not form a convolution semigroup ($t_1 W + t_2 W' \not\stackrel{d}{=} \sqrt{t_1^2+t_2^2}\,W$), so intermediate scales of fully non-Gaussian triples remain open.

## Publication Triage (*IEEE T-IT* Rubric)

We checked `paper/` and `build.py` (`PAPER_PROBLEMS`): **there is currently no manuscript on `conditional-entropy-power-conjecture`**.

### Rubric scores for `2026-12-13-codex-scheduled.md` standalone
- **Correctness:** `5/5` (all three analytic proofs are completely sound; minor missing script remedied above).
- **Novelty:** `3/5` (clean unconditional one-sided Donsker–Varadhan weak-signal bound with uniform integrability and finite-Fisher upper-bound counterexample, improving Prelov–van der Meulen 1993/2003 regularity; however, the main Strong EPI deduction is a short corollary of Courtade's Theorem 4).
- **Significance:** `3/5` (closes the $\epsilon \downarrow 0$ small-common-summand boundary for arbitrary finite-entropy finite-second-moment triples, including infinite Fisher information, but does not resolve finite/intermediate scales or the full conjecture).
- **Exposition:** `4/5` (concise and clear, with minor terseness on Riesz/integrability details and missing saved code).
- **Strongest Case for Rejection (standalone):** A strict *IEEE T-IT* referee would reject `2026-12-13-codex-scheduled.md` as a standalone paper on grounds of insufficient depth: it proves only an $\epsilon \downarrow 0$ asymptotic regime of an open problem by pairing a short one-sided variational bound with Courtade's published reverse EPI, gives no non-asymptotic rates or anisotropic matrix neighborhood, and uses compactly supported bumps for its counterexample (leaving open whether failure of the two-sided expansion persists for smooth strictly positive log-concave densities).
- **Verdict for `2026-12-13-codex-scheduled.md` alone:** **Hold / Do Not Paper standalone.**

### Rubric scores for sharpened / consolidated publication options
- **Option A — Standalone *IEEE T-IT* Correspondence / Note (`Note Preprint`, scores `5 / 4 / 3.5 / 4`):** Combining `2026-12-13-codex-scheduled.md` with Claims 2–5 here (non-asymptotic $O(\epsilon^{p-2})$ weak-signal bound without $U$-regularity, exact $\alpha = 2$ phase transition between $\Lambda$-smooth potentials and strongly log-concave real-analytic densities $e^{-(1+x^2)^{\alpha/2}}$, matrix reverse EPI with three-term gap decomposition, and full $GL_d(\mathbb{R})$ small-matrix neighborhood) produces a self-contained **Note Preprint** of independent interest in both weak-signal mutual information theory and the Strong EPI.
- **Option B — Consolidated *IEEE T-IT* Full Paper (`Full-Paper Preprint`, scores `5 / 4.5 / 4.5 / 4.5` — Recommended):** Since no paper exists yet on this problem, the strongest path is a single cohesive **Full-Paper Preprint** combining the directory's complementary, non-overlapping breakthroughs (after independent audit and Lean 4 formalization per the Manuscript Protocol's Lean gate):
  1. All-scale anisotropic Gaussian-outer Strong EPI (`2026-12-08-codex-scheduled.md`) + full $(d(d+1)+1)$-dimensional Gaussian equality manifold $\mathcal{M}_d$ and uniform Hermite coercivity (`2026-12-05-gemini-4-neon-equality-manifold-and-smoothing.md`),
  2. Refutation of the unconstrained Markov-auxiliary extension (`2026-12-03-codex-attack-conditional-epi.md`),
  3. Arbitrary-anisotropy small-common-summand ($GL_d$) theorem, matrix reverse EPI, and sharp $\alpha = 2$ weak-signal phase transition (`2026-12-13-codex-scheduled.md` + this attempt), and
  4. Second-moment one-sided Gaussian smoothing (`2026-12-07-codex-scheduled.md`).

## References

- **Target audited:** `attempts/conditional-entropy-power-conjecture/2026-12-13-codex-scheduled.md`.
- **Prior attempts consulted:** `2026-12-03-codex-attack-conditional-epi.md`, `2026-12-05-gemini-4-neon-equality-manifold-and-smoothing.md`, `2026-12-06-codex-scheduled.md`, `2026-12-07-claude-opus-5-5-gaussian-outer-small-common.md`, `2026-12-07-codex-scheduled.md`, `2026-12-08-codex-scheduled.md`.
- **Primary literature:**
  - T. A. Courtade, "A strong entropy power inequality," *IEEE Trans. Inf. Theory*, vol. 64, no. 4, pp. 2173–2192, Apr. 2018 (Theorems 3 and 4).
  - T. A. Courtade, M. Fathi, and A. Pananjady, "Quantitative stability of the entropy power inequality for log-concave densities," *IEEE Trans. Inf. Theory*, vol. 64, no. 8, pp. 5691–5703, Aug. 2018.
  - V. V. Prelov and E. C. van der Meulen, "An asymptotic expression for the information and capacity of a multidimensional channel with weak input signals," *IEEE Trans. Inf. Theory*, vol. 39, no. 5, pp. 1728–1735, Sep. 1993.
  - E. C. van der Meulen and V. V. Prelov, "Higher-order asymptotics of mutual information for nonlinear channels with non-Gaussian noise," *Probl. Inf. Transm.*, vol. 39, no. 4, pp. 324–340, 2003.
  - V. V. Prelov and S. Verdú, "Second-order asymptotics of mutual information," *IEEE Trans. Inf. Theory*, vol. 50, no. 8, pp. 1567–1580, Aug. 2004.
  - D. Guo, S. Shamai, and S. Verdú, "Mutual information and minimum mean-square error in Gaussian channels," *IEEE Trans. Inf. Theory*, vol. 51, no. 4, pp. 1261–1282, Apr. 2005.
  - R. Zamir, "A proof of the Fisher information inequality via a data processing argument," *IEEE Trans. Inf. Theory*, vol. 44, no. 3, pp. 1246–1250, May 1998.
  - O. Rioul, "Information theoretic proofs of entropy power inequalities," *IEEE Trans. Inf. Theory*, vol. 57, no. 1, pp. 33–55, Jan. 2011.
  - Y. Wu and S. Verdú, "Functional properties of minimum mean-square error and mutual information," *IEEE Trans. Inf. Theory*, vol. 58, no. 3, pp. 1289–1301, Mar. 2012.
  - Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge Univ. Press, 2025.

**Novelty check:** We searched the primary literature (Courtade 2018; Courtade–Fathi–Pananjady 2018; Prelov–van der Meulen 1993, 2003; Prelov–Verdú 2004; Guo–Shamai–Verdú 2005; Wu–Verdú 2012; Rioul 2011; Polyanskiy–Wu 2025) and all prior attempts in this directory. While the weak-signal Fisher coefficient and Courtade's isotropic reverse EPI (Theorem 4) are classical/known, we did not find in the sources consulted: (i) the explicit finite-$\epsilon$ $O(\epsilon^{p-2})$ Donsker–Varadhan lower bound for arbitrary $U$ and singular $C \succeq 0$ (Claim 2), (ii) the sharp $\alpha = 2$ phase transition between $\Lambda$-smooth potentials and strongly log-concave super-Gaussian densities $e^{-(1+x^2)^{\alpha/2}}$ against a single real-analytic Gaussian-mixture $W$ (Claim 3), (iii) the matrix reverse EPI (A5) with three-term decomposition (A6) (Claim 4), or (iv) the full $GL_d(\mathbb{R})$ operator-norm ball theorem (A7) for non-Gaussian common summands (Claim 5).
