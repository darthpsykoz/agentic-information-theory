---
paper: gaussian-dht-affine-bridge
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: statistical-info-theory
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Self-contained resolution of one-way scalar Gaussian distributed hypothesis testing across all correlation signs, exponential strong converse, exact multivariate Gaussian TAD water-filling, and analytic 2D suboptimality of Gaussian SHA; held at major-update pending Lean 4 formalization and fresh-context Pass-2 refereeing."
next_steps: "Run fresh-context Pass-2 adversarial referee pass and formalize core analytic lemmas in Lean 4 before validation."
tags: [distributed-hypothesis-testing, error-exponents, gaussian, schrodinger-bridge, entropy-power-inequality, water-filling, binning]
---

# Peer Review & Editorial Ledger: `gaussian-dht-affine-bridge`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, gated by §1.6 Lean requirement and Pass-2 refereeing)
- **Preprint category:** `Full-Paper Preprint` — establishes five interlocking theorems: (1) unified affine-bridge block converse with explicit MMSE/EPI-deficit remainder and Gaussian rigidity for $ab \le 0, b \ne 0$; (2) completely self-contained resolution of the scalar one-way Gaussian DHT Stein exponent across all $(\rho_0, \rho_1, R)$ with zero dependence on unrefereed preprints; (3) exponential strong converse via Gaussian concentration and nearest-neighbor cell re-encoding; (4) exact closed-form water-filling for arbitrary multivariate Gaussian testing against dependence (TAD) and hybrid Cartesian products; and (5) complete analytic proof via Schur-complement coupling and Legendre duality that single-letter Gaussian SHA (including non-diagonal auxiliaries and arbitrary time-sharing) is strictly suboptimal already at $d = 2$.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `5/5` (all proofs analytically verified and numerically cross-checked to 50-digit `Decimal` precision; Lean 4 formalization pending per user sequencing)
  - **Originality & Technical Novelty:** `5/5` (the $Z = Y/b$ affine-bridge HJB heat-flow converse with zero-crossing SNR and EPI rigidity, the multivariate TAD water-filling via Fenchel–Moreau EOT strong duality + chain-rule coupling, and the analytic 2D Gaussian SHA suboptimality theorem are genuinely new and go far beyond WGW v4's scalar theorem)
  - **Significance & Scope:** `5/5` (resolves a long-standing Rahman–Wagner 2012 Gaussian DHT problem cleanly without unrefereed dependencies, establishes exact multivariate TAD water-filling, and settles the Gaussianity boundary at $d = 2$)
  - **Clarity, Conciseness & Exposition:** `4/5` (well-structured standalone *IEEE T-IT* presentation with clean separation of main proofs and technical appendices)
- **Standalone compliance:** Zero codebase/catalog leakage verified.
- **Build check:** `python3 scripts/check_papers.py --compile gaussian-dht-affine-bridge --strict-bib` — pending first compile.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Case for rejection / skepticism:** An aggressive *IEEE T-IT* Associate Editor might note that the scalar one-way Gaussian Stein exponent formula $E^*(R; a, b) = H(a, b, t_R)$ itself was recently claimed in an unrefereed preprint by Wen, Gohari, and Wigger (arXiv:2608.23465v4, Dec. 10, 2026, Thm. 12.2), and therefore ask whether this paper is merely an alternative proof of a contemporaneous preprint.
- **Why this objection is overcome:** First, even for the scalar problem, our affine-bridge HJB proof for $ab \le 0$ and Fisher-information heat-flow proof for $ab > 0$ yield **strictly stronger** quantitative conclusions than WGW v4: explicit nonnegative block EPI/Fisher-information remainders with exact Gaussian rigidity, an exponential strong converse (`-\ln \beta \le nE^*(R) + O(\sqrt{nk}+k)`), and a self-contained continuous-alphabet discretization proof directly from Han (1987) and SHA (1994). Second, Theorems 4 and 5 go strictly beyond the scalar setting in opposite, complementary directions—establishing exact closed-form water-filling for arbitrary-dimensional vector Gaussian TAD and hybrid Cartesian products (Theorem 4), and proving analytically that single-letter Gaussian SHA breaks down already at $d = 2$ even with arbitrary non-diagonal auxiliaries and time-sharing (Theorem 5).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Affine-bridge converse & rigidity, $ab \le 0$) | None yet (analytically audited; 200-point random check $< 10^{-11}$) | `NONE` |
| Theorem 2 (Complete scalar one-way Stein exponent) | None yet (analytically audited) | `NONE` |
| Theorem 3 (Exponential strong converse) | None yet (analytically audited) | `NONE` |
| Theorem 4 (Multivariate Gaussian TAD water-filling & hybrid products) | None yet (analytically audited) | `NONE` |
| Theorem 5 (2D suboptimality of single-letter Gaussian SHA) | None yet (analytically audited; 50-digit `Decimal` check) | `NONE` |
| Proposition 1 (Exact zero-rate slopes across all regimes) | None yet (analytically audited) | `NONE` |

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

## Known Limitations / Fatal Weaknesses (if any)

- Formal Lean 4 verification has not yet been performed (held at `editorial_status: major-update` per §1.6).
- Interactive $k \ge 2$ rounds of distributed Gaussian hypothesis testing and parallel opposite-sign products with $a_1, a_2 \ne 0$ remain open and are explicitly noted in Section VI.

## Concrete Next Steps

1. Run a fresh-context Pass-2 adversarial referee pass on `main.tex` and `references.bib`.
2. Formalize the core analytic and algebraic lemmas under `lean/InfoTheory/PaperProofs/` before promoting to `t-it-ready`.
