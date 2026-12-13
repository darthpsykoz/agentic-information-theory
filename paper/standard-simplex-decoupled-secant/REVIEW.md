---
paper: standard-simplex-decoupled-secant
editorial_status: major-update
target_venue: "Full-Paper Preprint"
category: entropy-inequalities
review_rounds: 1
last_reviewed: 2026-12-13
human_contributors: []
verdict_summary: "Proves the balanced 3-cell Gaussian Standard Simplex Conjecture for all n >= 2 and 0 < rho <= 29/50 = 0.58 (crossing rho = 1/2, leaping from 2/5 to 29/50, and self-contained beyond published Heilman–Tarter Thm. 1.9), plus a sharp Pareto-optimality barrier near 0.5858; held at major-update pending Pass-2 fresh-context adversarial referee audit and §1.6 Lean 4 formalization."
next_steps: "Run fresh-context Pass-2 adversarial referee audit; formalize Lemmas 1-5, Theorems 1-2, 4, and certified bounds in Lean 4 when the formalization phase opens."
tags: [standard-simplex-conjecture, gaussian-noise-stability, plurality-is-stablest, circular-rearrangement, exact-integer-certification]
---

# Peer Review & Editorial Ledger: `standard-simplex-decoupled-secant`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`)
- **Preprint category:** `Full-Paper Preprint` — delivers a complete suite of conceptual and analytical advances (exact additive decoupling, sharp step-kernel and trigonometric lemmas, secant decomposition, purely analytic $(0, 1/5]$ proof, true $e^{z^2}$ diagonal asymptotics removing the $\rho = 1/2$ divergence barrier, exact-integer certification up to $29/50 = 0.58$, and a sharp Pareto-optimality barrier pinpointing the quadratic wall at $\rho^* \approx 0.5858$).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `4/5` (mathematically `5/5` — every analytic step audited, subtle constant in $W_{\mathrm{sec}}''(a)$ corrected to the exact closed form $\frac{1}{9} + \frac{\sqrt{3}}{6\pi} + \frac{15}{16\pi^2} > 0.297$, Theorem 4 Pareto-frontier statement tightened to exact frontier dominance, and the exact-integer script re-run end-to-end passing all $89$ subintervals in $20.04\text{ s}$; calibrated to `4/5` pending Pass-2 adversarial audit and §1.6 Lean 4 formalization).
  - **Originality & Technical Novelty:** `5/5` — introduces exact mean/difference decoupling, sharp $3$ vs.\ $9/2$ step-kernel bound, six-line secant decomposition, globally convergent $e^{z^2}$ diagonal asymptotics, and Pareto-optimality barrier.
  - **Significance & Scope:** `5/5` — breaks the $\rho = 1/2$ barrier on the flagship balanced 3-cell Standard Simplex Conjecture (leaping from $0.40$ to $0.58$, $99\%$ of the quadratic aligned-arc limit) while removing all reliance on unpublished preprints.
  - **Clarity, Conciseness & Exposition:** `4.5/5` — clean standalone *IEEE T-IT* narrative with clear motivation, quantitative comparison table, routine exact-integer mechanics cleanly separated into Appendix A, and zero repository leakage; awaits Pass-2 polish.
- **Standalone compliance:** Zero codebase/catalog leakage verified (`scripts/check_papers.py`).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could argue that: (i) the full Standard Simplex Conjecture remains open on $(29/50, 1)$, for negative $\rho$, and for $q \ge 4$; (ii) the planar dimension-reduction step relies on published Heilman–Tarter (2021) Theorem 1.9 rather than reproving dimension reduction from scratch; and (iii) the extension from $1/5$ to $29/50$ uses a computer-assisted exact-integer certificate rather than a closed-form hand proof. Rebuttal: (i) crossing $\rho = 1/2$ and advancing from Heilman (Aug. 2026)'s $2/5$ to $29/50$ while reaching $99\%$ of the proved quadratic Pareto barrier ($\rho^* \approx 0.5858$) is a major structural leap that settles essentially the entire reach of quadratic aligned-arc methods and identifies the exact non-quadratic obstruction beyond $0.586$; (ii) citing a peer-reviewed *Forum of Mathematics, Sigma* theorem is standard scholarly practice and is explicitly marked as `CITED`; (iii) the purely analytic $(0, 1/5]$ theorem alone doubles Heilman (2023)'s analytic $1/10$ threshold in five lines, and the $[1/5, 29/50]$ certificate uses zero floating-point trust in verification ($20\text{ s}$ exact integer arithmetic).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Proposition 1 (Planar dimension reduction) | Heilman--Tarter (2021), Thm. 1.9 | `CITED` |
| Lemma 1 (Exact additive decoupling) | Analytic proof (Sec. III); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Lemma 2 (Sharp difference bound) | Analytic proof (Sec. III); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Lemma 3 (Sharp step-kernel mean bound) | Analytic proof (Sec. III); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Lemma 4 (Trigonometric balance inequality) | Analytic proof (Sec. III); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Theorem 1 (Decoupled secant angular inequality) | Analytic proof (Sec. III); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Proposition 2 (Radial quadratic reduction) | Analytic proof (Sec. IV); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Lemma 5 (Strict convexity of $W_{\mathrm{sec}}$) | Analytic proof (Sec. IV); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Theorem 2 (Purely analytic proof on $(0, 1/5]$) | Analytic proof (Sec. IV); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Lemma 6 (Exponential lower bound on $\widetilde{D}(z)$) | Analytic ($z \ge 3$) + `attempts/standard-simplex-conjecture/code/certify_simplex_058.py` ($z \in [1, 3]$) | `NUMERIC` |
| Proposition 3 (Globally convergent monomial tail) | Analytic proof (Sec. V); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Lemma 7 (Projected duality & congruence Gershgorin) | Analytic proof (Sec. V); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Theorem 3 (Balanced 3-cell SSC on $(0, 29/50]$) | Theorem 2 + `attempts/standard-simplex-conjecture/code/certify_simplex_058.py` | `NUMERIC` |
| Theorem 4 (Pareto optimality of $(A_{\mathrm{half}}, B_{\mathrm{ex}})$) | Analytic proof (Sec. VI); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |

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

## Concrete Next Steps

1. Run a fresh-context Pass-2 adversarial referee audit.
2. Formalize the core analytic lemmas and theorems in Lean 4 when the formalization phase opens.
