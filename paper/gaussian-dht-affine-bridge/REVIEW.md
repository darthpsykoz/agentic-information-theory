---
paper: gaussian-dht-affine-bridge
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: statistical-info-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Self-contained resolution of one-way scalar Gaussian distributed hypothesis testing across all correlation signs, exponential strong converse, exact multivariate Gaussian TAD water-filling, and analytic 2D suboptimality of Gaussian SHA; Pass-2 fresh-context adversarial audit caught and fixed a sign slip in Appendix A, a mass-budget/derandomization bug in Appendix C, an outward-rounding slip in Theorem 5, and a scope mismatch in Appendix D; held at major-update solely pending §1.6 Lean 4 formalization."
next_steps: "Recompile main.pdf after Pass-2 fixes and formalize core analytic lemmas under lean/InfoTheory/PaperProofs/ before validation."
tags: [distributed-hypothesis-testing, error-exponents, gaussian, schrodinger-bridge, entropy-power-inequality, water-filling, binning]
---

# Peer Review & Editorial Ledger: `gaussian-dht-affine-bridge`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, gated solely by §1.6 Lean 4 formalization requirement; Pass-2 adversarial refereeing completed)
- **Preprint category:** `Full-Paper Preprint` — establishes five interlocking theorems: (1) unified affine-bridge block converse with explicit MMSE/EPI-deficit remainder and Gaussian rigidity for $ab \le 0, b \ne 0$; (2) completely self-contained resolution of the scalar one-way Gaussian DHT Stein exponent across all $(\rho_0, \rho_1, R)$ with zero dependence on unrefereed preprints; (3) exponential strong converse via Gaussian concentration and nearest-neighbor cell re-encoding; (4) exact closed-form water-filling for arbitrary multivariate Gaussian testing against dependence (TAD) and hybrid Cartesian products; and (5) complete analytic proof via Schur-complement coupling and Legendre duality that single-letter Gaussian SHA (including non-diagonal auxiliaries and arbitrary time-sharing) is strictly suboptimal already at $d = 2$.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `4/5` (all analytical proofs are now completely rigorous and numerically verified after Pass-2 fixes; held below `5/5` strictly by the §1.6 Lean 4 formal-verification gate)
  - **Originality & Technical Novelty:** `5/5` (the $Z = Y/b$ affine-bridge HJB heat-flow converse with zero-crossing SNR and EPI rigidity, the multivariate TAD water-filling via Fenchel–Moreau EOT strong duality + chain-rule coupling, and the analytic 2D Gaussian SHA suboptimality theorem are genuinely new and go far beyond WGW v4's scalar theorem)
  - **Significance & Scope:** `5/5` (resolves a long-standing Rahman–Wagner 2012 Gaussian DHT problem cleanly without unrefereed dependencies, establishes exact multivariate TAD water-filling, and settles the Gaussianity boundary at $d = 2$)
  - **Clarity, Conciseness & Exposition:** `4.5/5` (well-structured standalone *IEEE T-IT* presentation with clean separation of main proofs and technical appendices; Pass-2 tightened Theorem 4's hybrid statement, Proposition 2, Lemma 1, and Appendix C)
- **Standalone compliance:** Zero codebase/catalog leakage verified; 20/20 BibTeX entries cited (`check_papers.py --strict-bib` passes with 0 errors).
- **Build check:** Recompile `main.pdf` after Pass-2 edits via coordinator `python3 scripts/check_papers.py --compile gaussian-dht-affine-bridge --strict-bib`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Case for rejection / skepticism:** An aggressive *IEEE T-IT* Associate Editor might note that the scalar one-way Gaussian Stein exponent formula $E^*(R; a, b) = H(a, b, t_R)$ itself was recently claimed in an unrefereed preprint by Wen, Gohari, and Wigger (arXiv:2608.23465v4, Dec. 10, 2026, Thm. 12.2), and therefore ask whether this paper is merely an alternative proof of a contemporaneous preprint.
- **Why this objection is overcome:** First, even for the scalar problem, our affine-bridge HJB proof for $ab \le 0$ and Fisher-information heat-flow proof for $ab > 0$ yield **strictly stronger** quantitative conclusions than WGW v4: explicit nonnegative block EPI/Fisher-information remainders with exact Gaussian rigidity, an exponential strong converse (`-\ln \beta \le nE^*(R) + O(\sqrt{nk}+k)`), and a self-contained continuous-alphabet discretization proof directly from Han (1987) and SHA (1994). Second, Theorems 4 and 5 go strictly beyond the scalar setting in opposite, complementary directions—establishing exact closed-form water-filling for arbitrary-dimensional vector Gaussian TAD and hybrid Cartesian products (Theorem 4), and proving analytically that single-letter Gaussian SHA breaks down already at $d = 2$ even with arbitrary non-diagonal auxiliaries and time-sharing (Theorem 5).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Affine-bridge converse & rigidity, $ab \le 0$), full statement | The first inequality and the change of observation are verified below. The upper bound, the EPI/MMSE remainder, and Gaussian rigidity remain open in Lean. | `NONE` |
| Theorem 1, first inequality in (affine-converse) | `InfoTheory.PaperProofs.GaussianDhtAffineBridge.gaussian_block_kl_le_mean_transportCost`, using `klDiv_common_marginal_eq_lintegral` and `klDiv_le_transportCost` in the same namespace | `MATCH` |
| Theorem 1, rescaling in the opening of the proof | `InfoTheory.PaperProofs.GaussianDhtAffineBridge.correlation_block_rescale`, `alternative_block_becomes_heat_kernel`, and `klDiv_rescale_observation` in the same namespace | `MATCH` |
| Theorem 2 (Complete scalar one-way Stein exponent) | `InfoTheory.PaperProofs.GaussianDhtAffineBridge.gaussian_scalar_rate_parameter` proves existence and uniqueness of the two implicit positive-rate parameters. `hasDerivAt_gaussianHanValue`, `gaussianHanValue_strictAntiOn`, and `gaussianHanValue_antidiagonal` prove the exact scalar derivative, strict decrease for unequal correlations, and the printed anti-diagonal Han functional. | `WEAKER` (unconditional scalar analysis. Operational converse and continuous-alphabet coding are still open in Lean, and the printed numerical benchmark is unchecked.) |
| Theorem 3 (Exponential strong converse) | None yet (analytically audited) | `NONE` |
| Theorem 4 (Multivariate Gaussian TAD water-filling & hybrid products) | `InfoTheory.PaperProofs.GaussianDhtAffineBridge.gaussianTad_waterFilling` proves the exact maximization of the printed scalar Gaussian Han objectives over nonnegative rates, including the unique positive water level, inactive coordinates, and its closed-form objective value. | `WEAKER` (the entire algebraic optimization is unconditional. Relating the operational exponent to this maximum still needs canonical-correlation reduction, the entropic-transport block converse and scalar coding, including the hybrid assertions.) |
| Theorem 5 (2D suboptimality of single-letter Gaussian SHA) | None yet (analytically audited; 50-digit `Decimal` check) | `NONE` |
| Proposition 1 (Exact zero-rate slopes across all regimes) | `InfoTheory.PaperProofs.GaussianDhtAffineBridge.bridge_zeroRate_ratios` proves the three exact rational limits for the manuscript's $H$, $C+H$, and $C$ parametrizations, including derivatives at $t=1$ and the one-sided limits. | `WEAKER` (these analytic limits are unconditional. The operational identities still require the complete scalar Stein exponent theorem.) |
| Proposition 2 (Like-sign Fisher-information block converse) | No formal block bound or remainder yet. | `NONE` |
| Lemma 1 (Reversible Ornstein–Uhlenbeck bound) | The Gaussian semigroup inequality remains to be formalized. | `NONE` |
| Proposition 3 (Continuous Gaussian achievability) | The finite-alphabet approximation and continuity argument remain to be formalized. | `NONE` |
| Lemma 2 (EOT strong duality and Borel selection) | The duality, Borel selection, and measurability of the conditional transport cost remain to be formalized. | `NONE` |

The first inequality uses the actual Gaussian product kernels and the infimum of relative entropy over probability couplings with the two specified marginals. Lean expresses the normalized right-hand side as an extended nonnegative integral. The inequality holds with that integral independently of the separate measurability assertion in Lemma 2. The conditional relative entropy identity includes infinite values. The observation scaling has a measurable inverse and preserves the relative entropy of the joint message–observation laws. These declarations use no cited hypotheses.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Ahlswede & Csiszár (1986) | Published *IEEE Trans. Inf. Theory* 32(4):533–542 | Standard reference | Thm. 2 (testing against independence) |
| Han (1987) | Published *IEEE Trans. Inf. Theory* 33(6):759–772 | Standard reference | Thm. 2 (finite-alphabet unbinned exponent) |
| Shimokawa, Han & Amari (1994) | Published *Proc. IEEE ISIT* 1994, p. 114 | Standard reference | Finite-alphabet binned SHA exponent |
| Rahman & Wagner (2012) | Published *IEEE Trans. Inf. Theory* 58(10):6282–6303 | Standard reference | Gaussian TAI optimality & binning |
| Guo, Shamai & Verdú (2005) | Published *IEEE Trans. Inf. Theory* 51(4):1261–1282 | Standard reference | I-MMSE relation |
| Watanabe (2022) | Published *IEEE Trans. Inf. Theory* 68(1) & *ISIT* 2022 | arXiv:2201.13005 | Two-DSBS binning suboptimality |
| Wen, Gohari & Wigger (2026) | Unrefereed arXiv:2608.23465v4 (Dec. 10, 2026) | `https://arxiv.org/pdf/2608.23465v4` | Thm. 12.2, (12.9)–(12.12), App. D |

## Round-by-Round Review Log

### Round 1 (2026-12-13, `gemini-4-neon`)
- **Mathematical correctness:** Independently audited all five theorems and Proposition 1; verified every algebraic identity in Theorem 1 across 200 random tuples ($< 10^{-11}$), explicitly closed the continuous-conditioning Radon–Nikodym domination $\mu_{k, m_k} \le P(M=m \mid X_{<k}^n)^{-1} \gamma_n$ for Theorem 4, checked singular auxiliaries in Theorem 5, and verified Theorem 5's exact Legendre-duality gap ($+0.055589803130$ nats) in 50-digit `Decimal` arithmetic.
- **Novelty & literature check:** Positioned explicitly against Rahman–Wagner (2012), Watanabe (2022), Wen–Gohari–Wigger (arXiv:2608.23465v4, Dec. 2026), and Wu–Watanabe (arXiv:2608.24403v2, Oct. 2026).
- **Standalone & formatting check:** Clean `IEEEtran` draftclsnofoot layout, zero codebase/catalog references, single-paragraph abstract, complete IEEE-abbreviated `references.bib`.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Pass)
- **Line-by-line mathematical audit and fixes applied in `main.tex`:**
  1. *Appendix A, Proposition 2 (sign error fixed):* The quadratic coefficient of $B(z)$ in $\ln(\dd Q_{Z^n \mid X^n}/\dd L_S)$ was misprinted as $(a^2 - ab)/(2(1-b^2))$ with a false parenthetical $a^2 < 2ab$ (which fails whenever $0 < b < a/2$). Corrected to $\beta_B = (ab - a^2)/(2(1-b^2))$, which identically satisfies $1/(2S) - \beta_B = a^2/(2(1-b^2)) > 0$ for all $ab > 0$. Also stated the middle entropic-transport bound directly in Proposition 2 so Theorem 4 Step 4(iii) cites it cleanly.
  2. *Appendix C, Theorem 3 (mass-budget and derandomization bug fixed):* After decoder thresholding to $p/2$, three successive exclusions of $p/4$ each gave $p/2 - 3p/4 = -p/4 < 0$, and encoder randomization (permitted by Section II.A) was not derandomized; also $j = \lceil \|x - x'\|\rceil$ could be $0$ for $x = x'$. Fixed cleanly with encoder derandomization ($p' \ge p/2, \beta' \le 4\beta/p$), decoder thresholding ($p'' \ge p/4, \beta'' \le 16\beta/p^2$), $p/32 + p/16 + p/16$ exclusions leaving $P(X^n \in G) \ge 3p/32 \ge p/16$, and $j = \max(1, \lceil\|x - x'\|\rceil)$.
  3. *Section I & Theorem 5 (outward-rounding violation fixed):* Exact $1 + \beta_2(1/2) = 8.3939528602\ldots > 8.39395286$, so `<= 8.39395286` rounded an upper bound down. Fixed to `< 8.39395287 < 8.44954266` in both Section I and~\eqref{eq:2d-gap} per §1.5.1.
  4. *Appendix D, Lemma 2 & Theorem 1 Step 1 (scope mismatch fixed):* Lemma 2 previously assumed $\nu$ was Gaussian, whereas Theorem 1 applies it to $\nu_m = P_{Z^n \mid M=m}$ (non-Gaussian when $a \ne 0$). Generalized Lemma 2 to any $\nu \in \cP_2(\R^n)$ with $D(\nu \,\|\, \gamma_n) < \infty$ (and duality identity for all $\nu \in \cP(\R^n)$) and noted the same proof covers rescaled Gaussian kernels $Q_{Z^n \mid X^n}$; clarified pointwise data processing in Theorem 1 Step 1.
  5. *Minor clarifications:* Noted $d \ge 1$ ($E^*_{\mathrm{TAD}} = 0$ if $d = 0$) and accurate "additive rate-allocation characterization" wording for hybrid products in Theorem 4; clarified both Jensen steps (concave $\ln$ + self-adjointness, then convex $u \ln u$) in Lemma 1.
- **Verification checks:** Independently re-verified all Theorem 1 HJB/Gaussian/monotonicity identities, Proposition 2's $v'(0) > 0$ and sign-change monotonicity (including $v'(S) < 0$), Theorem 2 and Theorem 5 numerical values in 60-digit `Decimal` arithmetic, abstract word count (205 words), 20/20 cited BibTeX entries, and zero repository leakage (`check_papers.py --strict-bib` clean).
- **Disposition:** Mathematically publication-ready as a **Full-Paper Preprint**; held at `editorial_status: major-update` strictly due to the §1.6 Lean 4 formal-verification gate (Correctness capped at `4/5` until Lean proofs are completed).

## Known Limitations / Fatal Weaknesses (if any)

- The first affine-converse inequality and the Gaussian observation scaling have Lean 4 proofs. The full statements listed as `NONE` still block the §1.6 gate (`editorial_status: major-update`).
- Interactive $k \ge 2$ rounds of distributed Gaussian hypothesis testing and parallel opposite-sign products with $a_1, a_2 \ne 0$ remain open and are explicitly noted in Section VI.

## Concrete Next Steps

1. Coordinator to recompile `main.pdf` and verify 0 errors / 0 overfull hboxes after Pass-2 edits.
2. Formalize the core analytic and algebraic lemmas under `lean/InfoTheory/PaperProofs/` before promoting to `t-it-ready`.
