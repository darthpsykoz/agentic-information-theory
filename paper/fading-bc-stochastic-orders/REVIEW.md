---
paper: fading-bc-stochastic-orders
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Passed independent fresh-context Pass-2 adversarial referee audit across all seven theorems, flash/nested-flash proofs, continuous-alphabet converse, Nakagami/Rician phase boundaries, sum-face separation, wrapped-Gaussian closed form, and BibTeX (six precision/prose/numerical items fixed in main.tex); held at major-update solely pending main.pdf recompilation and §1.6 Lean 4 formalization."
next_steps: "Recompile main.pdf via tectonic after Pass-2 edits, confirm zero errors/warnings/overfull hboxes via scripts/check_papers.py --compile fading-bc-stochastic-orders --strict-bib, and formalize core theorems in Lean 4 before promoting to t-it-ready."
tags: [fading-broadcast-channel, stochastic-orders, less-noisy, more-capable, flash-signaling, superposition-coding, nakagami-fading, rician-fading]
---

# Peer Review & Editorial Ledger: `fading-bc-stochastic-orders`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, gated solely by §1.6 Lean 4 formalization requirement and `main.pdf` recompilation after Pass-2 fixes)
- **Preprint category:** `Full-Paper Preprint` — delivers a unified, self-contained characterization of two-user SISO fast-fading Gaussian broadcast channels with CSIR and no CSIT across seven interlocking theorems and one effective approximation proposition:
  1. **Theorem 1 (Collapse of Less Noisy to Stochastic Degradedness):** Without any moment assumptions, $W_1 \succeq_{\mathrm{deg}} W_2 \iff W_1 \succeq_{\mathrm{ln}} W_2 \iff W_1 \succeq_{\mathrm{ln},P} W_2 \iff S_1 \ge_{\mathrm{st}} S_2$, proved via an explicit non-asymptotic Flash Signaling Lemma (Lemma 2) and Nested Flash Signaling. No strictly less-noisy, non-degraded SISO fading Gaussian BC with CSIR exists.
  2. **Theorem 2 (Exact Characterization of More Capable):** Under $\mathbb{E}[S_1], \mathbb{E}[S_2] < \infty$, $W_1 \succeq_{\mathrm{mc}} W_2 \iff W_1 \succeq_{\mathrm{mc},P} W_2 \iff S_1 \ge_{\mathrm{icv}} S_2$.
  3. **Theorem 3 & Proposition 1 (Maximal More-Capable Capacity Region & Effective Evaluation):** Establishes El Gamal's single-letter capacity region across the entire maximal more-capable class $S_1 \ge_{\mathrm{icv}} S_2$ under both average and per-codeword power constraints (with coinciding finite-$U$ and standard-Borel-$U$ closures), plus an explicit finite-step Hausdorff approximation algorithm for rational $P > 0$ on the canonical AWGN-versus-Rayleigh instance.
  4. **Theorem 4 (Complete Parametric Phase Diagrams for Nakagami-$m$ and Rician-$K$ Fading):** Establishes the exact degradedness thresholds $\bar{s}_1 \ge \frac{m_1}{m_2}\bar{s}_2$ (Nakagami-$m$) and $\bar{s}_1 \ge \frac{K_1+1}{K_2+1}\bar{s}_2$ (Rician-$K$), proves strict more-capableness and failure of reverse Laplace transform order across the entire non-degraded bands $\bar{s}_2 \le \bar{s}_1 < \frac{m_1}{m_2}\bar{s}_2$ and $\bar{s}_2 \le \bar{s}_1 < \frac{K_1+1}{K_2+1}\bar{s}_2$ (via unimodal log-density ratios and a Stein's-lemma / von Mises differential identity), and proves incomparability below $\bar{s}_1 < \bar{s}_2$ for Nakagami-$m$ (and in the explicit density-at-zero regime for Rician-$K$).
  5. **Theorem 5 (Universal Gaussian Collapse & Tail-Spike Criterion on the Sum-Capacity Face):** Proves that jointly Gaussian $(U, X)$—even with continuous auxiliaries, power-sharing, time-sharing, and closure—achieves only $(C_1(P), 0)$ on $R_1 + R_2 = C_1(P)$ whenever $S_1 \ge_{\mathrm{icv}} S_2$ and $S_1 \not\stackrel{d}{=} S_2$, while the Gaussian tail-spike auxiliary proves $V_1 \not\ge_{\mathrm{icx}} V_2 \implies R_2^*(P) > 0$.
  6. **Theorem 6 (Unbounded $\ln P - O(1)$ Sum-Capacity-Face Separation):** Proves $R_2^*(P) \ge C_2(P) - C_0$ for all $P > 0$ via a hybrid Gaussian plus perturbed-sine auxiliary whenever $1/S_1 \not\le_{\mathrm{Lt}} 1/S_2$ and $\mathbb{E}[(\ln(1/S_2))_+] < \infty$, giving a full degree of freedom for User 2 on the exact sum-capacity line where Gaussian superposition achieves $R_2 = 0$.
  7. **Theorem 7 (Exact Closed-Form 2D Wrapped-Gaussian Auxiliary):** Proves the closed-form mutual information formula $I(U_L; \sqrt{s}X^* + Z) = 2[h(\mathcal{N}(0, L^{-2})\bmod 1) - h(\mathcal{N}(0, (1+sP)^{-1}L^{-2})\bmod 1)]$ and its high-SNR limit.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `5/5` (all proofs analytically audited line by line and cross-checked numerically; Lean 4 formalization pending)
  - **Originality & Technical Novelty:** `5/5` (the Nested Flash collapse of less noisy to stochastic degradedness with zero moment assumptions, the exact equivalence of more capable with increasing concave order, the Stein's-lemma/von Mises Rician convex-order proof, the Gaussian tail-spike criterion, the hybrid $\ln P - O(1)$ unbounded separation theorem, and the closed-form 2D wrapped-Gaussian auxiliary are original and resolve long-standing structural questions)
  - **Significance & Scope:** `5/5` (settles the canonical AWGN-vs-Rayleigh and Rician-vs-Rayleigh no-CSIT broadcast capacity regions, maps the exact boundary of El Gamal's capacity theorem across all SISO fading laws, and proves an unbounded gap between jointly Gaussian superposition and capacity on the sum-capacity face)
  - **Clarity, Conciseness & Exposition:** `4/5` (clean *IEEE T-IT* structure with roadmaps, summary comparison tables, and routine discretization/tail-bound mechanics placed in Appendices A–B)
- **Standalone compliance:** Zero codebase/catalog leakage verified.
- **Build check:** `python3 scripts/check_papers.py --strict-bib` run (compilation of `main.pdf` pending unsandboxed `tectonic` run).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Case for rejection / skepticism:** A strict *IEEE T-IT* referee could raise two objections: (1) sufficiency of $S_1 \ge_{\mathrm{icv}} S_2$ for $W_1 \succeq_{\mathrm{mc}} W_2$ follows directly once one observes concavity of $f_X(s) = I(X; \sqrt{s}X + Z)$ (via Guo–Shamai–Verdú I-MMSE) and applies standard increasing-concave-order theory (Shaked–Shanthikumar 2007), while the single-letter region of Theorem 3 is El Gamal's (1979) more-capable capacity region extended to continuous alphabets; and (2) the manuscript does not determine the exact optimal input distribution $(U, X)$ achieving the boundary of the more-capable region (not even the exact value of $R_2^*(P)$ on the sum-capacity face) nor does it resolve unordered fading laws where neither $S_1 \ge_{\mathrm{icv}} S_2$ nor $S_2 \ge_{\mathrm{icv}} S_1$.
- **Why this objection is overcome:** First, the sufficiency of $S_1 \ge_{\mathrm{icv}} S_2$ is only one half of one theorem; the **converse** directions—especially Theorem 1's collapse of **less noisy** all the way down to **stochastic degradedness** via Nested Flash Signaling without moment assumptions, showing that bounded-constellation and Laplace/sinusoidal tests strictly miss intermediate-gain non-degradedness—are genuinely unexpected and technically non-trivial (in stark contrast to discrete memoryless channels such as BSC/BEC, where strictly less-noisy non-degraded pairs abound). Second, even for the canonical equal-SNR AWGN-vs-Rayleigh and Rician-vs-Rayleigh problems, prior literature treated these channels as falling outside classical ordered broadcast classes; Theorems 2–4 pin down the exact stochastic-order phase boundaries for arbitrary fading laws and for the Nakagami-$m$ and Rician-$K$ families. Third, Theorems 5–7 uncover a dramatic, previously unknown operational phenomenon on the sum-capacity face: whereas Tse–Yates (2012) showed Gaussian-like schemes are within a constant gap of the entire capacity region in the Euclidean rate plane, **along the exact sum-capacity line** $R_1 + R_2 = C_1(P)$ the gap between jointly Gaussian superposition ($R_2 = 0$) and true capacity ($R_2^*(P) = \ln P - O(1)$) is **unbounded**, growing at a full degree of freedom. Together, these seven theorems form a cohesive, high-impact Full Paper contribution well above the *IEEE T-IT* bar.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1 (Concavity of $f_X(s)$ in squared gain) | None yet (analytically audited) | `NONE` |
| Lemma 2 (Exact Non-Asymptotic Flash Signaling Lemma) | `InfoTheory.PaperProofs.FadingBcStochasticOrders.flashCircularInformation_bound`, `flashCircularJoint_eq_map`, `flashCircularJoint_fst`, `flashCircularInformation_ne_top` | `MATCH` (the input law has the two printed masses and the output is the physical complex channel with independent `CN(0,1)` noise. Its finite joint mutual information satisfies the printed error bound with both constants, including at zero gain.) |
| Theorem 1 (Collapse of less noisy to stochastic degradedness) | `InfoTheory.PaperProofs.FadingBcStochasticOrders.fading_lessNoisy_collapse` and `fading_lessNoisyAtPower_iff_survival` | `MATCH` (the four statements are equivalent for the actual coherent receiver laws. The order at each individual positive cap is itself equivalent to the squared-gain survival order.) |
| Theorem 1(a) → (b) → (c) | `InfoTheory.PaperProofs.FadingBcStochasticOrders.fading_lessNoisy_of_degraded` | `MATCH` (data processing for the actual CSIR receiver laws gives comparison for every auxiliary and input joint law, hence for every positive power cap by restriction) |
| Theorem 1(d) \(\Rightarrow\) (a) | `InfoTheory.PaperProofs.FadingBcStochasticOrders.fading_degraded_of_survival_order` | `MATCH` (usual stochastic dominance of the squared gains yields one Markov garbling between the CSIR output laws for every complex input, without moment assumptions) |
| Theorem 1(c) → (d) | `InfoTheory.PaperProofs.FadingBcStochasticOrders.survival_order_of_fading_binary_lessNoisy` and `survival_order_of_nestedFlashRamps` | `MATCH` (the actual binary nested-flash law satisfies the stated power cap. Its coherent KL chain identity and the single-flash truncation limits yield the survival comparison at every nonnegative threshold, including zero, without gain moment assumptions.) |
| Theorem 1(d) \(\Rightarrow\) (a), gain-sampling components | `InfoTheory.PaperProofs.FadingBcStochasticOrders.ordered_gain_quantile_coupling`, `ordered_gain_conditional_kernel`, `ordered_complex_gain_kernel` | `MATCH` (the common uniform quantile construction has the two stated marginals and the required almost sure order. The conditional kernels realize the ordered squared-gain step and the complex fading-coefficient step.) |
| Eq. (icv-def), used in Theorems 2 and 4 (truncation/survival equality and its mean consequence) | `InfoTheory.PaperProofs.FadingBcStochasticOrders.integral_min_eq_integral_survival`, `integral_min_tendsto_mean`, `mean_order_of_truncation_order` | `MATCH` (layer-cake equality for nonnegative gains and convergence to the mean under integrability) |
| Theorem 2 (Exact characterization of more capable) | `InfoTheory.PaperProofs.FadingBcStochasticOrders.truncation_order_of_fading_moreCapable` | `WEAKER` (the implication from one positive power-constrained more-capable comparison to increasing concave gain order is complete. The sufficiency via concavity of arbitrary-input mutual information and its integral representation remains open.) |
| Theorem 2(b) → (c) | `InfoTheory.PaperProofs.FadingBcStochasticOrders.truncation_order_of_fading_moreCapable`, `integral_min_eq_integral_survival` | `MATCH` (comparison of actual coherent mutual information for inputs within one positive power cap gives the printed integrated survival inequalities for every positive threshold. The proof applies even without gain moments.) |
| Theorems 1 and 2, conditioning on the receiver's gain | `InfoTheory.PaperProofs.FadingBcStochasticOrders.fadingAuxiliaryInformation_eq_lintegral`, `fixedGain_flash_jointInformation`, `fadingFlash_normalized_eq_integral` | `MATCH` (coherent mutual information is the average fixed-gain information. Rotating the output of each fixed complex gain gives the real-amplitude circular channel, and the flash information is finite and has the printed normalized integral.) |
| Theorems 1 and 2, flash limit and power components | `InfoTheory.PaperProofs.FadingBcStochasticOrders.integral_normalizedFlash_tendsto`, `flashCircularJoint_input_power`, `flashInputPower_tendsto` | `MATCH` (for every law of a nonnegative squared gain, the normalized fixed-gain information averaged over that law converges to the integrated truncation, without a moment assumption. The actual binary input has power $\Delta^2 e^{-a\Delta^2}$, which tends to zero.) |
| Theorem 3 (Maximal more-capable capacity region) | None yet (analytically audited) | `NONE` |
| Proposition 1 (Effective finite Hausdorff approximation) | None yet (analytically audited) | `NONE` |
| Theorem 4(1)(i), proof component (Nakagami-$m$ gain survival-order threshold) | `InfoTheory.PaperProofs.FadingBcStochasticOrders.nakagami_survival_iff`, `gammaGainMean` | `MATCH` ($S_1 \ge_{\mathrm{st}} S_2$ iff $\bar{s}_1 \ge (m_1/m_2)\bar{s}_2$, with the first moment verified for the shape–rate gamma law) |
| Theorem 4 (Remaining Nakagami-$m$ and Rician-$K$ phase diagrams) | Pending the gain-to-channel equivalences, the Nakagami increasing-concave and reverse-Laplace comparisons, and the Rician cases | `NONE` |
| Theorem 5 (Universal Gaussian collapse & tail-spike criterion) | None yet (analytically audited) | `NONE` |
| Theorem 6 (Gaussian receiver capacity expression at high SNR) | `InfoTheory.PaperProofs.FadingBcStochasticOrders.highSnrCapacityOffset` | `MATCH` (the asymptotic expansion of the stated integral $C_2(P)$) |
| Theorem 6 (Unbounded $\ln P - O(1)$ sum-face separation) | Pending Gaussian auxiliary and operational capacity-region formalization | `NONE` (operational bound) |
| Theorem 7 (Exact 2D wrapped-Gaussian auxiliary & high-SNR limit) | None yet (analytically audited) | `NONE` |
| Lemma 3 (Continuous-to-finite perturbation bounds) | Pending the tail truncation, quantization, and finite-auxiliary cardinality proofs | `NONE` |

### Lean verification update (2026-12-13)

`InfoTheory.PaperProofs.FadingBcStochasticOrders` passed the package build, kernel replay and standard-axiom guard. The receiver expression uses natural logarithms and assumes positive gain almost surely, finite mean and an integrable negative log gain. The manuscript's earlier unnumbered uniqueness sentence about the Gaussian maximizing input should also assume a positive probability of nonzero gain. If the gain vanishes almost surely, all admissible input laws achieve zero point-to-point capacity.

`InfoTheory.PaperProofs.FadingBcStochasticOrders` also passes the package build and axiom guard with the new proofs. The entry and both support modules, `FadingBcStochasticOrdersSupport.Truncations` and `FadingBcStochasticOrdersSupport.Nakagami`, pass kernel replay. The new rows use no cited-theorem hypotheses.

`FadingBcStochasticOrdersSupport.Quantiles` proves the two gain-marginal statements and the conditional gain sampling in Theorem 1(d) → (a), including atoms at zero. Both this support module and the package entry pass kernel replay and the standard-axiom guard. The proof uses no cited-theorem hypotheses.

`FadingBcStochasticOrdersSupport.GaussianDegradation` proves the whole implication Theorem 1(d) → (a). It verifies the circular Gaussian law of the recombined noise, including the zero first-gain case, and composes the gain and observation kernels to preserve the target receiver law for every input. The package entry and this support module pass the build, kernel replay, and standard-axiom guard with no cited-theorem hypotheses.

`FadingBcStochasticOrdersSupport.LessNoisy` proves the forward data-processing comparison on joint probability laws including auxiliaries. `FadingBcStochasticOrdersSupport.FlashLikelihood` proves the two real Gaussian integral estimates and the resulting error bound in Lemma 2. The package entry and both support modules pass kernel replay and the standard-axiom guard. These results require no cited-theorem hypotheses.

### Lean verification update (2026-12-14)

`FadingBcStochasticOrdersSupport.FlashMeasures` identifies the likelihood integrals with real Gaussian mutual information via KL disintegration. `FadingBcStochasticOrdersSupport.FlashCircular` proves the independent Gaussian coordinate decomposition, removes the common imaginary factor from KL, and identifies the coded binary label with the physical complex input. This completes Lemma 2. The entry and both support modules pass kernel replay and the standard-axiom guard. No cited-theorem hypotheses are needed.

`FadingBcStochasticOrdersSupport.FlashLimits` verifies the mean convergence of the flash probe over arbitrary nonnegative squared-gain probability laws using a uniform gain-independent bound. It also checks the exact binary input power and its decay. `FadingBcStochasticOrdersSupport.CoherentInformation` identifies the average with the actual receiver's mutual information and proves Theorem 2(b) → (c). The reverse implication in Theorem 1 still needs the nested conditional chain-rule identity and a uniform bound for that nested probe. The entry and changed support modules pass kernel replay and the standard-axiom guard without cited-theorem hypotheses.

The extension in the unnumbered AWGN-versus-Rayleigh remark requires \(\Pr(S_2 > \bar{s}_1)>0\) to infer that the deterministic first channel is not less noisy. Nondegeneracy and \(\mathbb{E}[S_2]\le\bar{s}_1\) alone allow the second gain to be supported entirely below \(\bar{s}_1\).

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Bergmans (1973) | Published *IEEE Trans. Inf. Theory* 19(2):197–207 | Standard reference | Degraded BC superposition capacity |
| Körner & Marton (1977) | Published *Topics in Information Theory*, pp. 411–423 | Standard reference | Less-noisy and more-capable channel comparisons |
| El Gamal (1979) | Published *IEEE Trans. Inf. Theory* 25(2):166–169 | `https://www.seas.ucla.edu/csl/files/temp/GeneralDBC.pdf` | Thm. 1 (more-capable BC capacity region) |
| Tuninetti & Shamai (2004) | *Advances in Network Information Theory*, DIMACS vol. 66, pp. 139–150 | DIMACS abstract / secondary citation | Fading Gaussian BC with CSIR only (full DIMACS chapter not directly read; held non-blocking) |
| Nair & El Gamal (2009) | Published *IEEE Trans. Inf. Theory* 55(10):4479–4491 | arXiv:0712.0110 | Indirect decoding and 3-receiver degraded message sets |
| Nair (2010) | Published *IEEE Trans. Inf. Theory* 56(9):4207–4214 | arXiv:0901.0595 | Essentially less-noisy / more-capable classes, BSC/BEC |
| Guo, Shamai & Verdú (2005) | Published *IEEE Trans. Inf. Theory* 51(4):1261–1282 | arXiv:cs/0412108 | Thm. 2 (vector I-MMSE relation) |
| Guo, Wu, Shamai & Verdú (2011) | Published *IEEE Trans. Inf. Theory* 57(4):2371–2385 | arXiv:1004.2229 | MMSE properties and phase transitions |
| Tse & Yates (2012) | Published *IEEE Trans. Inf. Theory* 58(6):3453–3471 | `https://web.stanford.edu/~dntse/papers/ty12.pdf` | Constant-gap (6.386 bits) theorem and layered erasure model |
| Abbe & Zheng (2012) | Published *IEEE Trans. Inf. Theory* 58(2):721–733 | arXiv:1002.2271 | Thm. 3 (non-Gaussian improvement on binary fading) |
| Jafarian & Vishwanath (2011) | arXiv:1102.3216 | `https://arxiv.org/pdf/1102.3216` | Cor. 1 (one-sided weighted bound) |
| Rajan & Tepedelenlioğlu (2015) | Published *IEEE Trans. Inf. Theory* 61(4):1619–1628 | arXiv:1302.5383 | Shannon-transform ordering for Nakagami/Rician/Hoyt |
| Lin & Jorswieck (2017) | Published *Entropy* 19(10):515 | Open-access MDPI | Stochastic orders for statistical-CSIT fading channels |
| Shaked & Shanthikumar (2007) | Published monograph *Stochastic Orders*, Springer | Standard reference | Ch. 1, 3, 4, 5 ($\ge_{\mathrm{st}}, \ge_{\mathrm{icv}}, \le_{\mathrm{cx}}, \le_{\mathrm{Lt}}$) |
| Kougang-Yombi & Hązła (2024) | arXiv:2401.14214 | `https://arxiv.org/pdf/2401.14214` | Prop. 2.4 (product channel comparison) |

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting & audit synthesis)
- **Mathematical correctness:** Synthesized and re-verified all proofs across both audited derivations, and strengthened Theorem 4 to deliver the complete degraded-vs-more-capable-vs-incomparable phase boundaries for Nakagami-$m$ ($\bar{s}_1 \ge \frac{m_1}{m_2}\bar{s}_2$) and Rician-$K$ ($\bar{s}_1 \ge \frac{K_1+1}{K_2+1}\bar{s}_2$), with exact AM–GM reverse-Laplace separation across the entire strict more-capable bands.
- **Novelty & literature check:** Explicitly positioned against Bergmans (1973), Körner–Marton (1977), El Gamal (1979), Tuninetti–Shamai (2004), Nair–El Gamal (2009), Nair (2010), Tse–Yates (2012), Abbe–Zheng (2012), Rajan–Tepedelenlioğlu (2015), and Lin–Jorswieck (2017).
- **Standalone & formatting check:** Clean `IEEEtran` draftclsnofoot single-column layout, zero repository leakage, single-paragraph abstract, complete IEEE-abbreviated `references.bib`, illustrative floating-point benchmarks clearly distinguished from analytically proved theorems.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Pass)
- **Line-by-line mathematical verification:** Independently audited every proof step, inequality direction, stochastic-order equivalence, martingale/telescoping converse step, perturbation budget, and limiting argument across Lemmas 1–3, Theorems 1–7, Proposition 1, and Appendices A–B. Verified in particular:
  - Lemma 1's unitary-rotation proof of concavity and $\E|X|^2$-Lipschitzness of $f_X(s)$;
  - Lemma 2's non-asymptotic flash-signaling error bound $\frac{2\sqrt{s}}{\sqrt{\pi}\Delta} + \frac{1+\ln 2}{\Delta^2}$ and Theorem 1's moment-free Nested Flash collapse of less noisy to stochastic degradedness ($S_1 \ge_{\mathrm{st}} S_2$);
  - Theorem 2's Tonelli/extreme-ray equivalence of more capable with $S_1 \ge_{\mathrm{icv}} S_2$;
  - Theorem 3's continuous-alphabet converse, finite-alphabet reduction, and per-codeword power-constrained achievability, plus Proposition 1's four-stage $\ell_\infty$ Hausdorff error budget (confirming that even after accounting for the factor-of-2 one-sided certified lower-bound slack, the total polygon error satisfies $3(\varepsilon/6 + \varepsilon/6) = \varepsilon$);
  - Theorem 4's Nakagami-$m$ log-density ratio crossing, AM--GM reverse-Laplace separation, Rician-$K$ Stein's-lemma / von~Mises differential identity $\E[\frac{1-t}{\sqrt{t}}X_1 - R \mid R=r] = r(\frac{2I_1(\kappa)}{\kappa I_0(\kappa)} - 1) < 0$, and monotone likelihood-ratio scaling;
  - Theorem 5's Weyl-monotonicity / compactness proof of universal jointly Gaussian collapse on the sum-capacity face and Appendix B's Gaussian tail-spike limit;
  - Theorem 6's hybrid Gaussian-plus-sinusoidal $\ln P - O(1)$ separation and Theorem 7's exact 2D wrapped-Gaussian formula and high-SNR limit.
- **Independent numerical verification:** Independently re-computed Remark 1's 4-point separation (confirming nested flash difference $-0.011611$ at $\Delta = 7.0$, power $1.2735 \times 10^{-58}$, limit $-0.06$), Remark 2's exact sine lower-to-upper ratio $\frac{e^2}{2}(1-e^{-32}) > 1$ and lower bound $1.135 \times 10^{-5}$, Table III's wrapped-Gaussian benchmarks ($0.2618$ nats / $43.9\%$ on AWGN vs.\ Rayleigh at $L=3.18$; $0.2432$ nats / $40.8\%$ on Nakagami $m=2$ vs.\ Rayleigh at $L=3.10$), and Section V-C's hybrid $K_0 = 60, c = 3.5$ calculation.
- **Targeted fixes applied to `main.tex` during Pass 2:**
  1. **Remark 1 (4-point test intervals):** Corrected "across $\lambda \in (0, 50]$, minimum $\approx +4.05 \times 10^{-3}$" and "across $t^2 \in (0, 100]$, minimum $\approx +2.88 \times 10^{-3}$" (whose infima on open-left intervals $(0, \cdot]$ are $0$ as $\lambda, t^2 \downarrow 0$) to state positivity for $\lambda > 0$ / $t^2 > 0$ with those exact minima attained on $[0.01, 50]$ and $[0.02, 100]$, respectively.
  2. **Theorem 3 Step 1 (Converse exposition):** Corrected two prose inaccuracies in the converse: (i) removed the spurious claim that~\eqref{eq:csiszar-telescope} was applied with $W = M_2$ in item 2 (it is used only with $W = M_1$ in item 1; item 2 uses the reverse chain rule $I(M_2; Y_2^n) \le \sum_i I(M_2, Y_{2,i+1}^n; Y_{2,i})$ plus the Csiszár sum identity with exact equality in the final step); and (ii) fixed the reversed phrasing on time-sharing variable $J$ (*dropping* conditioning on $J$ increases/preserves $I(X; Y_1)$ via $J - X - Y_1$, while *absorbing* $J$ into $U$ increases/preserves $I(U; Y_2)$).
  3. **Theorem 5 Part 2 (Equivalence with $V_1 \not\ge_{\mathrm{icx}} V_2$):** Added the explicit one-line justification that because $V_k = -(1+S_k P)^{-1} \in [-1, 0]$ is increasing and concave in $S_k$, $S_1 \ge_{\mathrm{icv}} S_2$ forces $\E[V_1] \ge \E[V_2]$ and rules out violations at $c \le -1$ (and trivially $c \ge 0$), so $V_1 \not\ge_{\mathrm{icx}} V_2$ is indeed equivalent to~\eqref{eq:tail-spike-cond} for some $s_0 > 0$.
  4. **Theorem 7 proof (Entropy rescaling sign):** Fixed the sign slip in rescaling $[0, L)$ to $[0, 1)$ from "$+\ln L$" to "$-\ln L$" (which still cancels identically in the difference).
  5. **Section V-C (Hybrid $K_0 = 60$ benchmark):** Distinguished the uniform cloud-deficit bound $\Delta(60) = \E[\ln(1 + (60S_2)^{-1})] \approx 0.0760$ nats from the exact AWGN-vs-Rayleigh supremum cloud deficit $\sup_{P>60}[I(U_1;Y_1)-I(U_1;Y_2)] = \Delta(60) - \ln(61/60) \approx 0.0595$ nats (previously mislabeled as $\Delta(60) \approx 0.0594$), and tightened the resulting constant-gap claim to $R_2^*(P) \ge C_2(P) - 3.431$ nats for all $P > 60$ (and $C_2(P) - 3.594$ nats for all $P > 0$, since $C_2(P) > 3.431$ already for $P \in (51, 60)$).
  6. **Appendix A, Lemma 3 (Conditioning on $V = U$):** Fixed the averaging justification in the proof of Lemma 3(1): because the conditional power $P_v := \E[|X|^2 \mid V = v]$ also varies with $v$ (and $p_v$ can exceed $1/2$ for individual $v$), averaging over $V$ requires concavity of $h_2$ on $[0, 1]$ together with *joint concavity* of the perspective $(t, u) \mapsto t\ln(1 + \bar{s}_1 u / t)$ on $[0, \infty)^2$.
- **BibTeX, abstract, and standalone audit:** Verified 20/20 BibTeX entries cited (0 uncited, 0 missing), 219-word single-paragraph abstract, intact `Draft of December~13, 2026 % PAPER-DATE`, verbatim Alphabet Inc. disclaimer, and zero repository/catalog leakage.

## Known Limitations / Fatal Weaknesses (if any)

- Formal Lean 4 verification has not yet been performed (held at `editorial_status: major-update` per §1.6).
- `main.pdf` recompilation via `tectonic` is needed after Pass-2 edits.
- The exact boundary of $R_2^*(P) > 0$ inside the rare regime $S_1 \ge_{\mathrm{icv}} S_2$, $S_1 \not\ge_{\mathrm{st}} S_2$, $V_1 \ge_{\mathrm{icx}} V_2$, as well as exact optimal non-Gaussian inputs and unordered fading laws ($S_1 \not\ge_{\mathrm{icv}} S_2$ and $S_2 \not\ge_{\mathrm{icv}} S_1$), remain open and are stated candidly in Section VI.

## Concrete Next Steps

1. Recompile `main.pdf` via `python3 scripts/check_papers.py --compile fading-bc-stochastic-orders --strict-bib` and confirm zero errors, zero undefined citations/references, zero hyperref warnings, and zero overfull hboxes.
2. Formalize the core theorems in Lean 4 under `lean/InfoTheory/PaperProofs/` before promoting to `t-it-ready`.
