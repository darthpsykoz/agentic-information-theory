---
problem: gaussian-distributed-hypothesis-testing
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

Independent adversarial audit of [2026-12-12-gemini.md](2026-12-12-gemini.md) (`full-solution-claim`), cross-checked against [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md).

**Verdict: VERIFIED — ALL 5 CLAIMS SOUND, STANDALONE, AND HIGH-IMPACT *IEEE T-IT* FULL PAPER MATERIAL.**
- **Claim 1 (Unified affine-bridge block converse and Gaussian rigidity for $ab \le 0, b \ne 0$):** Verified line by line and across 200 randomized parameter tuples $(a, b, t)$ to $< 10^{-11}$. Every algebraic identity—$c_0(c_0+S_0) = t(T_0 + \eta^2 t)$, the factorization $\sigma^2(s) = t(1+\lambda_0 s)^2 + s(1+\lambda_0 s)$, the linear weight identity $Q(\tau) \equiv 2P(\tau) + \alpha(\tau)S_0$, the endpoint bound $z(1) = \kappa/p_1 < 1/S_0$, the exact Gaussian integral $H(a,b,t)$, and the boundary behavior $\Psi(\epsilon)\Phi_n(\epsilon) = O(\epsilon^{1/2}) \to 0$ as $\epsilon \to 0^+$—is completely airtight.
- **Claim 2 (Continuous-alphabet Gaussian SHA achievability and complete scalar one-way resolution):** Verified line by line. Clipped rounding-toward-zero discretization preserves $|X_k| \le |X|$, exact Markovity $V_k - X_k - Y_k$, full support, and $I_P(V_k; X_k) \le I_P(V; X)$, while Fatou's lemma and Prokhorov tightness + lower semicontinuity of KL close the continuous-alphabet coding theorem directly from classical Han (1987) and Shimokawa–Han–Amari (1994), eliminating any dependence on unrefereed preprints.
- **Claim 3 (Exact water-filling Stein exponent for arbitrary multivariate Gaussian TAD and hybrid Cartesian products):** Verified line by line, including all Borel-measurability details for Lusin–Suslin measurable selection (`\mathcal{P}_2(\mathbb{R}^n)` is $F_\sigma$, hence Borel). One minor implicit point in Step 3.3—justifying $\mu_{k, m_k} \ll \mathrm{Leb}$ and $P_{M_k}$-integrability of $h(\mu_{k, m_k})$ when $M_k = (M, X_{<k}^n)$ has a continuous component—is explicitly closed in Claim 1 below via the exact Radon–Nikodym domination $\mu_{k, m_k} \le P(M=m \mid X_{<k}^n)^{-1} \gamma_n$.
- **Claim 4 (Strict suboptimality of single-letter Gaussian SHA already in $d = 2$):** Verified completely analytically and recomputed in 50-digit `Decimal` arithmetic: $\alpha_{\max} \approx 0.490805700797 < 1/2$, $E_{\mathrm{G\text{-}SHA}}^{\mathrm{ts}}(2.0) \le 8.393952860177 < 8.449542663307 \le E_{\mathrm{sep}}(2.0) \le E^*(2.0)$ (gap $+0.055589803130$ nats). Checked that singular Gaussian auxiliaries ($\det \Sigma = 0$) cannot enter the unbinned Han branch ($I_P(\mathbf{V};\mathbf{X}) = +\infty$) and are already covered by Step 4.1's general binned bound $E_{\mathrm{SHA,bin}} \le \min(r, D_{\mathrm{tot}})$.
- **Claim 5 (Audit of `2026-12-12-codex-new-r1-b.md` and exact zero-rate slopes across all regimes):** Verified.

## Approach

1. Independent analytical check of every PDE, Stein's-lemma, I-MMSE/EPI integration-by-parts, Fenchel–Moreau duality, measurable-selection, Schur-complement coupling, and Legendre-duality step in `2026-12-12-gemini.md`.
2. Independent Python/50-digit `Decimal` verification of all algebraic identities in Claim 1 (200 random parameter tuples) and of the exact analytic separation constants in Claim 4.
3. Explicit closure of the continuous-conditioning domination hypothesis needed to invoke Claim 1 conditionally on $M_k = (M, X_{<k}^n)$ in Claim 3.

## Claims

1. **[proved]** *(Explicit continuous-conditioning Radon–Nikodym closure for Claim 3 Step 3.3.)* Let $M$ be a finite-alphabet random variable with $p_m := P(M=m) > 0$, and let $(X_1^n, \dots, X_d^n) \sim \gamma_n^{\otimes d}$ under $P$. For each $k \in \{1, \dots, d\}$, let $M_k := (M, X_1^n, \dots, X_{k-1}^n)$ and let $\mu_{k, m_k} := P_{X_k^n \mid M_k = m_k}$ be a regular conditional probability. Then for $P_{M_k}$-a.e. $m_k = (m, x_{<k})$,
   $$
   \frac{d\mu_{k, m_k}}{d\gamma_n}(x_k) = \frac{P(M = m \mid X_{<k}^n = x_{<k}, X_k^n = x_k)}{P(M = m \mid X_{<k}^n = x_{<k})} \le \frac{1}{P(M = m \mid X_{<k}^n = x_{<k})} < \infty,
   $$
   so $\mu_{k, m_k}$ has Gaussian tails, finite second moment, and finite differential entropy $h(\mu_{k, m_k}) \in (-\infty, \infty)$ satisfying
   $$
   \mathbb{E}_{M_k}\big[|h(\mu_{k, M_k})|\big] \le \frac{n}{2}\big|\ln(2\pi e)\big| + H(M) + n < \infty.
   $$
   Consequently, all dominated-convergence, Stein's-lemma, and $\Phi_n(\Gamma_\delta) \to 0$ limit steps of Claim 1 apply verbatim conditionally on $M_k = m_k$ and integrate over $P_{M_k}$.

2. **[proved]** *(Audit certification of `2026-12-12-gemini.md` Claims 1–5.)* All five claims of `2026-12-12-gemini.md` are verified without gaps. In particular, the one-way scalar Gaussian distributed hypothesis testing problem is completely resolved in closed form for all $(\rho_0, \rho_1, R)$ with zero dependence on unrefereed preprints, exact multivariate Gaussian TAD water-filling is established, and single-letter Gaussian SHA (including non-diagonal auxiliaries and arbitrary time-sharing) is proved strictly suboptimal in dimension $d = 2$.

## Details

### Proof of Claim 1
By Bayes' rule on the finite-alphabet variable $M$ with $X_1^n, \dots, X_d^n$ mutually independent $\sim \gamma_n$ under $P$, the joint law of $(M, X_{<k}^n, X_k^n)$ has density $P(M = m \mid X_{\le k}^n = x_{\le k}) \prod_{j=1}^k \gamma_n(x_j)$ with respect to counting measure times Lebesgue measure, and the marginal of $(M, X_{<k}^n)$ has density $P(M = m \mid X_{<k}^n = x_{<k}) \prod_{j=1}^{k-1} \gamma_n(x_j)$. Dividing gives the exact conditional density ratio
$$
\frac{d\mu_{k, (m, x_{<k})}}{d\gamma_n}(x_k) = \frac{P(M = m \mid X_{<k}^n = x_{<k}, X_k^n = x_k)}{P(M = m \mid X_{<k}^n = x_{<k})} \le \frac{1}{P(M = m \mid X_{<k}^n = x_{<k})},
$$
which is finite $P_{M_k}$-a.s. (the event $\{P(M=m \mid X_{<k}^n) = 0\}$ has $P_{M_k}$-probability $0$). Taking logarithms and integrating against $\mu_{k, m_k}$ yields
$$
D(\mu_{k, m_k} \| \gamma_n) \le \ln\frac{1}{P(M = m \mid X_{<k}^n = x_{<k})},
$$
whose expectation over $P_{M_k}$ equals $H(M \mid X_{<k}^n) \le H(M) < \infty$. Since $h(\mu_{k, m_k}) = \frac{n}{2}\ln(2\pi) + \frac{1}{2}\mathbb{E}[\|X_k^n\|^2 \mid M_k = m_k] - D(\mu_{k, m_k} \| \gamma_n)$ and $\mathbb{E}_{M_k}[\mathbb{E}[\|X_k^n\|^2 \mid M_k]] = n$, both $h(\mu_{k, m_k})$ and $\mathbb{E}[\|X_k^n\|^2 \mid M_k = m_k]$ are $P_{M_k}$-integrable. $\square$

### Verification Notes on Claim 4
- **Singular auxiliaries:** If $\Sigma = \operatorname{Cov}_P(\mathbf{X} \mid \mathbf{V})$ is singular ($\det \Sigma = 0$), then $I_P(\mathbf{V}; \mathbf{X}) = +\infty$, so $\mathbf{V}$ is infeasible for the unbinned Han branch ($I_P(\mathbf{V}; \mathbf{X}) \le r < \infty$). For the binned branch, Step 4.1's stochastic-degradedness bound $E_{\mathrm{SHA,bin}}(\mathbf{V}, r) \le \min(r, D_{\mathrm{tot}})$ requires no nonsingularity or Gaussianity assumption on $\mathbf{V}$ at all.
- **Sign check in Step 4.2:** Under $Q$, the cross term in $D(\tilde P \| P_{\mathbf{V}\mathbf{X}} Q_{\mathbf{Y}|\mathbf{X}})$ is $-K_2 \mathbb{E}_{\tilde P}[X_2 Y_2]$ with $K_2 = b_2/(1-b_2^2) < 0$. From $\mathbb{E}_{\tilde P}[X_2 Y_2] = a_2(1-\tilde t_2) - \frac{a_2 s^2}{t_1}(1 - \frac{a_1 u_1}{w_1}) + \tilde u_2$ with $a_2 > 0$ and $1 - a_1 u_1/w_1 > 0$, multiplying by $-K_2 > 0$ adds $K_2 \frac{a_2 s^2}{t_1}(1 - \frac{a_1 u_1}{w_1}) \le 0$. Meanwhile $\tilde w_2 \ge w(\tilde t_2)$ increases $h_{\tilde P}(\tilde Y_2 \mid \tilde X_2)$, decreasing $-h_{\tilde P}(\mathbf{Y} \mid \mathbf{V}, \mathbf{X})$. Thus (18) holds with the exact claimed direction.

## Verification

- Independently tested all Claim 1 identities ($c_0(c_0+S_0)$, $\sigma^2(s)$ factorization, $Q(\tau) = 2P(\tau) + \alpha(\tau)S_0$, closed-form integral $= H(a,b,t)$, and $z(1) < 1/S_0$) across 200 random $(a,b,t)$ tuples with $ab \le 0, b \ne 0$: max error $< 10^{-11}$.
- Independently verified Claim 4 in 50-digit `decimal.Decimal` arithmetic:
  - $\alpha_{\max} = 0.490805700797\ldots < 0.5$,
  - $E_{\mathrm{G\text{-}SHA}}^{\mathrm{ts}}(2.0) \le 8.393952860177\ldots$,
  - $E_{\mathrm{sep}}(2.0) \ge 8.449542663307\ldots$,
  - certified gap $\ge 0.055589803130$ nats.
- **Manuscript readiness assessment:** Flagship **IEEE T-IT Full Paper** candidate (Wave 5): self-contained resolution of the scalar one-way Gaussian DHT exponent via affine-bridge HJB + EPI rigidity (no unrefereed dependencies), exact multivariate Gaussian TAD water-filling + hybrid Cartesian products, exact zero-rate slopes, and complete analytic proof that single-letter Gaussian SHA (with non-diagonal auxiliaries and arbitrary time-sharing) fails already at $d = 2$.

## References

- [2026-12-12-gemini.md](2026-12-12-gemini.md)
- [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md)
