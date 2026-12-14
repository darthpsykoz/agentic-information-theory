---
paper: standard-simplex-decoupled-secant
editorial_status: major-update
target_venue: "Full-Paper Preprint"
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-13
human_contributors: []
verdict_summary: "Lean verifies the exact angular decoupling, sharp difference bound, trigonometric balance inequality, and Pareto coefficient barrier. The positive-parameter mean bound and radial arguments remain pending under §1.6."
next_steps: "Formalize the sharp step-kernel and positive-parameter angular bound, then connect the radial and finite-block certificate premises to Gaussian noise stability."
tags: [standard-simplex-conjecture, gaussian-noise-stability, plurality-is-stablest, circular-rearrangement, exact-integer-certification]
---

# Peer Review & Editorial Ledger: `standard-simplex-decoupled-secant`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`) — passes the *IEEE T-IT* Full-Paper bar on mathematics, novelty, significance, and exposition after Pass-2 adversarial audit and fixes; held at `major-update` pending the remaining §1.6 Lean proofs.
- **Preprint category:** `Full-Paper Preprint` — delivers a cohesive suite of conceptual and analytical advances (exact additive decoupling, sharp step-kernel and trigonometric lemmas, secant decomposition, purely analytic $(0, 1/5]$ proof, true $e^{z^2}$ diagonal asymptotics removing the $\rho = 1/2$ divergence barrier, exact-integer certification up to $29/50 = 0.58$, and a sharp Pareto-optimality barrier pinpointing the quadratic wall at $\rho^* \approx 0.5858$).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `4/5` (mathematically `5/5` after Pass-2 fixes — every analytic proof step, constant, outward-rounding inequality, dominating measure definition, and line of `certify_simplex_058.py` was independently audited and re-executed cleanly across all $89$ subintervals; calibrated to `4/5` solely because the §1.6 Lean 4 formalization gate is deferred).
  - **Originality & Technical Novelty:** `5/5` — introduces exact mean/difference decoupling, sharp $3$ vs.\ $9/2$ step-kernel bound, six-line secant decomposition, globally convergent $e^{z^2}$ diagonal asymptotics, and Pareto-optimality barrier.
  - **Significance & Scope:** `5/5` — breaks the $\rho = 1/2$ barrier on the flagship balanced 3-cell Standard Simplex Conjecture (leaping from $0.40$ to $0.58$, $99\%$ of the quadratic aligned-arc limit) while eliminating all reliance on unpublished preprints.
  - **Clarity, Conciseness & Exposition:** `5/5` — crisp standalone *IEEE T-IT* exposition with clear roadmap, quantitative positioning table, routine exact-integer mechanics cleanly separated into Appendix A, exact alignment between prose and code, and zero repository leakage.
- **Standalone compliance:** Zero codebase/catalog leakage verified (`scripts/check_papers.py --strict-bib`).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could mount four serious objections: (i) the full Standard Simplex Conjecture remains open on $(29/50, 1)$, for negative correlations $\rho \in (-1, 0)$ (which govern Max-$3$-Cut Unique-Games hardness), and for $q \ge 4$; (ii) the planar dimension-reduction step is cited from Heilman–Tarter (2021) Theorem 1.9 rather than reproved; (iii) the jump from $1/5$ to $29/50$ relies on a computer-assisted exact-integer certificate over $89$ subintervals rather than a closed-form analytic inequality; and (iv) Theorem 4 proves only *necessary* conditions for valid quadratic bounds (not validity of $(A_{\mathrm{half}}, B_{\mathrm{ex}})$ itself) and relies on non-certified Gauss–Legendre quadrature for the numerical spectral wall $\rho^* \approx 0.5858$. **Rebuttal:** (i) crossing the structural $\rho = 1/2$ midpoint barrier and extending the positive-correlation threshold from Heilman (Aug. 2026)'s $2/5$ to $29/50$—reaching $99\%$ of the proved quadratic Pareto limit—is a substantial advance on a major open problem that also diagnoses the exact non-quadratic obstruction beyond $0.586$; (ii) citing a peer-reviewed *Forum of Mathematics, Sigma* theorem is standard scholarly practice (marked `CITED`); (iii) even without computer assistance, Theorem 2 doubles Heilman (2023)'s analytic $1/10$ threshold in five lines, while Theorem 3's certificate uses zero floating-point trust in verification (100% exact Python integer/`Fraction` arithmetic); and (iv) Pass-2 revisions made Theorem 4's necessity wording completely exact and clearly labeled the $\rho^* \approx 0.5858$ quadrature values inside Remark 2 as non-certified numerical diagnostics.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Proposition 1 (Planar dimension reduction) | Heilman--Tarter (2021), Thm. 1.9 | `CITED` |
| Lemma 1 (Exact additive decoupling) | `arcIntegral_decouple`, `arcExcess_decouple` | `MATCH` |
| Lemma 2 (Sharp difference bound) | `differenceFunctional_ge`, `differenceFunctional_eq_of_endpoints` | `MATCH` |
| Lemma 3 (Sharp step-kernel mean bound) | The step-kernel estimate and its extension by integration over step kernels remain to be formalized | `NONE` |
| Lemma 4 (Trigonometric balance inequality) | `trigonometric_balance`, `meanFunctional_cosine_le` | `MATCH` |
| Theorem 1 (Decoupled secant angular inequality) | `secant_at_zero`, `exponential_difference_ge`, `secant_residual_nonpos`, `secant_residual_strictMono`, `mean_diff_polarization` | `WEAKER` — equality at $a=0$, and the difference bound and scalar secant estimates for the positive-parameter proof. The full mean-functional bound for $a>0$ remains open in Lean. |
| Proposition 2 (Radial quadratic reduction) | Analytic proof (Sec. IV); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Lemma 5 (Strict convexity of $W_{\mathrm{sec}}$) | Analytic proof (Sec. IV); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Theorem 2 (Purely analytic proof on $(0, 1/5]$) | Analytic proof (Sec. IV); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Lemma 6 (Exponential lower bound on $\widetilde{D}(z)$) | Analytic ($z \ge 3$) + `attempts/standard-simplex-conjecture/code/certify_simplex_058.py` ($z \in [1, 3]$) | `NUMERIC` |
| Proposition 3 (Globally convergent monomial tail) | Analytic proof (Sec. V); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Lemma 7 (Projected duality & congruence Gershgorin) | Analytic proof (Sec. V); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Theorem 3 (Balanced 3-cell SSC on $(0, 29/50]$) | Theorem 2 + `attempts/standard-simplex-conjecture/code/certify_simplex_058.py` | `NUMERIC` |
| Theorem 4 (Pareto optimality of $(A_{\mathrm{half}}, B_{\mathrm{ex}})$) | `pareto_necessary`, `pareto_diagonal_penalty`, `pareto_frontier_cross`, `pareto_frontier_pointwise`, `pareto_frontier_strict` | `MATCH` |

The declarations are in `InfoTheory.PaperProofs.StandardSimplexDecoupledSecant` and its support modules. The Pareto theorem verifies the necessary coefficient bounds and frontier comparisons. The numerical spectral-wall estimate remains part of Remark 2.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Heilman & Tarter (2021) | Published *Forum Math. Sigma*, vol. 9, e65 | `https://doi.org/10.1017/fms.2021.56` (verified via bibliographic search & problem dossier) | Theorem 1.9 (planar dimension reduction for $q=3$) |
| Isaksson & Mossel (2012) | *Israel J. Math.*, vol. 189, pp. 347--396 (arXiv:0903.3362) | `https://arxiv.org/pdf/0903.3362` | Conjecture 1.4(i) (Standard Simplex Conjecture) |
| Heilman (2023) | Author preprint | `https://www.stevenheilman.org/~heilman/papers/corthreev3.pdf` | Introduction & §6 (aligned-arc rearrangement, $\rho \le 1/10$) |
| Heilman (2026) | arXiv preprint `arXiv:2608.00333` | `https://arxiv.org/pdf/2608.00333` | Lemmas 8.2--8.3, Theorem A.1 ($\rho \le 2/5$ benchmark; not relied upon by our proofs) |
| Borell (1985), Mossel--O'Donnell--Oleszkiewicz (2010), Milman--Neeman (2022), Baernstein--Taylor (1976) | Published journal metadata verified | Standard bibliographic records | Classical context ($q=2$, invariance principle, $\rho \to 1^-$ multi-bubble, circular rearrangement) |

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting & self-audit)
- **Mathematical correctness:** Independently re-verified all analytic integrals in Python (`scipy.integrate`), catching and fixing a slight overestimate in the intermediate numerical display of $\int_0^{2/3}(2-5w)\cos^2(\pi w)\,dw$ (exact value $\frac{1}{9} + \frac{\sqrt{3}}{6\pi} + \frac{15}{16\pi^2} \approx 0.297988 > 0.297$, still cleanly exceeding $\frac{1}{3} - \frac{3}{2}C_{\mathrm{sec}} < 0.205$). Tightened Theorem 4 to state exact dominance on the pointwise-efficient frontier $B = B_{\mathrm{ex}} + \frac{1}{3}(A - A_{\mathrm{half}})$ and maximum diagonal penalty $\beta$, avoiding overclaiming against non-positive-definite trade-offs. Re-ran `certify_simplex_058.py` end-to-end (`PASSED` in $20.04\text{ s}$, all $89$ subintervals).
- **Standalone & Agentic T-IT formatting check:** Verified single-column `IEEEtran`, `\thispagestyle{plain}`, `PAPER-DATE`, `\thanks` metadata, verbatim Alphabet Inc. disclaimer, abstract $\le 250$ words with zero forbidden tokens, and zero uncited BibTeX entries.

## Round 2 — Fresh-Context Adversarial Referee (2026-12-13)

- **Independent computation & full code audit:** Re-executed `attempts/standard-simplex-conjecture/code/certify_simplex_058.py` end-to-end (`PASSED`, exit code 0, all $20$ outer intervals / $89$ adaptive subintervals verified, every single row of Table~\ref{tab:schedule} matched to all printed digits; exact tail bounds on rows 2–3 confirmed as $3.54\times 10^{-8}$ and $1.52\times 10^{-7}$, both $< 10^{-6}$). Independently verified the $25$-digit rational enclosures of $\pi, \sqrt{3}, \sqrt{\pi}$ via 50-digit Machin/Decimal arithmetic, all analytic integrals in Lemmas 5–6 and Theorem 2, the Gauss–Legendre quadrature eigenvalues in Remark 2 ($0.989575$, $1.007588$, $0.991412$, crossings at $0.5858$ and $0.5848$), and every line of the exact-integer rounding logic (`exp_lo_int`, `exp_hi_int`, `gamma_half_iv`, `build_D_poly`, `eval_D_over_z_lo`, `compute_panel_moments`, `tail_moment_ub_int`, `eval_E_bounds` Horner monotonicity of Poisson tail, `G_mid`/`G_rad`, and $P^\top A P$ Gershgorin margins).
- **Genuine mathematical and numerical bugs caught and fixed in `main.tex`:**
  1. **4x numerical error in $A_{\mathrm{sec}} - A_{\mathrm{half}}$ discrepancy (Abstract, Intro, Remark 2):** Pass-1 text claimed $\sup_{a \ge 0}|A_{\mathrm{sec}}(a) - A_{\mathrm{half}}(a)| < 0.0017$. Direct evaluation gives $\sup_{a \ge 0}|A_{\mathrm{sec}}(a) - A_{\mathrm{half}}(a)| = 0.007020\ldots < 0.0071$ (attained near $a \approx 2.801$), while $\sup_{a \ge 0}|W_{\mathrm{half}}(a) - W_{\mathrm{sec}}(a)| = \frac{1}{4}\sup|A_{\mathrm{sec}} - A_{\mathrm{half}}| = 0.001755\ldots < 0.0018$ (so $0.0017$ had both a factor-of-$4$ confusion and an inward truncation!). Fixed cleanly in Abstract, Intro, and Remark 2 with proper outward rounding ($0.0071$ in $A$, $0.0018$ in $W$).
  2. **False intermediate outward-rounding step in Lemma 6(a):** The displayed bound $\frac{1}{4}[\frac{2\cdot 1.997}{\sqrt{\pi}}(\sqrt{\pi} - 0.002 - \frac{5}{6\pi} - \frac{\sqrt{\pi}}{36}) - 0.001]$ evaluates to $0.81995575\ldots < 0.82008$ (the script obtained $0.82008$ using the unrounded negative bound $0.0004925$ instead of $0.001$). Fixed `> 0.82008` to `> 0.8199 > 4/5` so the displayed inequality chain is strictly true as written.
  3. **Dominating measure tail-exponent mismatch (Section V-B and Appendix A):** Pass-1 text defined $\nu$ with the $\rho$-independent tail $4x e^{-(1+\rho_L^2)x^2}\,dx$ on $[10, \infty)$, under which the tails of $A_i(\rho)$ and $B(\rho)$ would have exponents $1 + \rho_L^2 - \rho^2 < 1$ and $1 + \rho_L^2 - 2\rho^2 < 1 - \rho_U^2$, contradicting the script's $\alpha = 1$ and $\alpha = 1 - \rho_U^2$. Rewrote Section V-B, Lemma 7, Theorem 3 proof, and Appendix A items 3–5 to state the exact $\rho$-dependent dominating measure $d\nu_\rho = d\nu_{\mathrm{pan}}\mathbf{1}_{[0,10]} + 4x e^{-(1+\rho^2)x^2}\mathbf{1}_{[10,\infty)}\,dx$ actually certified by the script, where all three tail exponents ($1 + \rho^2 \ge 1 + \rho_L^2$, $1$, and $1 - \rho^2 \ge 1 - \rho_U^2$) and monotonicity bounds are 100% airtight.
  4. **Subinterval endpoint typo in $S_i$ (Section V-B):** Changed $S_i \ge \sqrt{\tau_i^{\mathrm{hi}}(2\rho_U)^i/i!}$ to the actual inner-subinterval endpoint $\rho_u$ used in `certify_simplex_058.py`.
  5. **Theorem 4 validity phrasing:** Tightened the concluding sentence of Theorem 4 so it states exact necessity ($\beta \le \beta_{\mathrm{half}}(a)$ with equality possible only at $(A_{\mathrm{half}}, B_{\mathrm{ex}})$) without implicitly claiming $(A_{\mathrm{half}}, B_{\mathrm{ex}})$ itself is proved valid for all $m \in \Delta_2$.
  6. **Additional precision & bibliographic fixes:** Fixed shifted integration variable set in Lemma 1 proof (`\{u \in [-p,p] : u - w \in [-q,q]\}`), clarified even $2$-periodic extension in Lemma 3, avoided $0/0$ ratio phrasing in Theorem 2 proof, clarified finite diagonal-weighted $L^2$ domain in Proposition 3, removed hardware-specific runtime from Table 2 caption, updated Acknowledgment to mention independent AI referee cross-checking (§1.4), and added `number = {2}, month = jun` to `BaernsteinTaylor1976` in `references.bib`.
- **Standalone & compliance checks:** Abstract word count verified at 227 words ($\le 250$), zero forbidden tokens/repository leakage, zero uncited BibTeX entries, and `stamp_paper_dates.py --check` / `check_papers.py --strict-bib` checked.

## Concrete Next Steps

1. Recompile `main.pdf` via `tectonic` to incorporate Pass-2 edits and verify 0 errors/warnings/overfull hboxes.
2. Complete the step-kernel and positive-parameter mean-functional inequalities, then the radial reduction, convexity, monomial tail, projected Gram argument, and small-correlation theorem.
