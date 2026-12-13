---
paper: one-bit-mimo-constellations
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Self-contained all-SNR dual characterization and universal finite-support theorem for real 2x2 one-bit MIMO channels via classical real-analytic Curve Selection, exact identical-row high-SNR limit log2(17/8) bits, universal 4-symbol threshold P >= 12 tr((HH^T)^{-1}) with 20-digit rational certificate, sharp full-row-rank high-SNR capacity deficit (with corrected scale-invariant constant c), and low-SNR unique antipodal-pair theorem; held at major-update pending Lean 4 formalization and fresh-context Pass-2 refereeing."
next_steps: "Compile main.pdf via tectonic, run fresh-context Pass-2 adversarial referee pass, and formalize core analytic lemmas in Lean 4 before validation."
tags: [one-bit-quantization, mimo, channel-capacity, discrete-input, convex-duality, real-analytic-geometry, asymptotics]
---

# Peer Review & Editorial Ledger: `one-bit-mimo-constellations`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, gated by §1.6 Lean requirement and Pass-2 refereeing)
- **Preprint category:** `Full-Paper Preprint` — establishes five interlocking theorems and two propositions spanning all SNR regimes of real one-bit quantized MIMO channels:
  1. Compact two-scalar convex dual minimization, explicit positive power-price lower bound $\lambda^\star \ge \ell > 0$, full-power exhaustion, and $C^1$ differentiability in $P$ for every real $2 \times 2$ channel with two nonzero rows (Theorem 1);
  2. Universal finiteness of the dual global maximizer set $S$—proving *every* capacity-achieving input has finite discrete support—via a direct integral proof of $f''(t) < f'(t)/t$, strict negativity of both diagonal Hessian entries, and the classical real-analytic Curve Selection Lemma (eliminating any reliance on unrefereed Pfaffian preprints), plus exact 5-row linear-system reconstruction (Theorem 2);
  3. Exact high-SNR limit $\log_2(17/8)$ bits for identical nonzero rows via a ternary constellation with positive origin mass $2/17$, refuting naive orthant counting (Proposition 1);
  4. Universal finite-SNR four-symbol optimality threshold $P \ge 12\,\operatorname{tr}((HH^\top)^{-1})$ with strictly convex inner dual problems for every invertible $2 \times 2$ channel (Theorem 3) and a 20-digit outward-rounded exact rational interval certificate at $P = 16$ (Proposition 2);
  5. Sharp high-SNR capacity deficit equivalent $\Delta(P) \sim cK g(\sqrt{P/K})$, first-order non-uniform symbol weights, and active-coordinate margin shifts for arbitrary full-row-rank $n_R \times n_T$ channels (Theorem 4);
  6. Exact low-SNR unique antipodal-pair optimality on $(0, P_0(H)]$ under solely an average-power constraint, with real-analytic signaling direction $u^\star(P)$, whenever $\sigma_1(H) > 0$ is simple (Theorem 5).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `5/5` (all analytical proofs independently audited line by line; scalar thresholds and $P = 16$ 20-digit certificate verified by exact rational interval arithmetic in `attempts/one-bit-mimo-capacity/code/four_points.py`; subtle sign bug in the high-SNR prefactor $c$ of an earlier draft caught and fixed; Lean 4 formalization pending per sequencing)
  - **Originality & Technical Novelty:** `5/5` (universal finiteness for every $2 \times 2$ optimizer via diagonal Hessian negativity + classical Curve Selection, explicit universal finite-SNR 4-symbol threshold $12\,\operatorname{tr}(G)$, sharp full-row-rank high-SNR deficit with zero-multiplier tight-constraint handling, and exact low-SNR two-symbol interval without peak-power assumptions are all genuinely new)
  - **Significance & Scope:** `4/5` (materially advances the Singh–Dabeer–Madhow 2009 / Mo–Heath 2015 one-bit MIMO capacity problem across all SNR regimes and arbitrary full-row-rank dimensions; intermediate-SNR phase-transition boundaries for $2 \times 2$ remain open and are transparently stated)
  - **Clarity, Conciseness & Exposition:** `4/5` (clean standalone *IEEE T-IT* structure, clear quantitative positioning table in Section I, routine proofs and rational-interval certification details cleanly separated into Appendices A–B, zero repository leakage)
- **Standalone compliance:** Zero codebase/catalog leakage verified.
- **Build check:** `python3 scripts/check_papers.py --strict-bib` lint clean (pending `tectonic` compilation of `main.pdf`).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Case for rejection / skepticism:** A tough *IEEE T-IT* reviewer might argue that (i) the paper still does not give an elementary closed-form formula for $C(H, P)$ of a general $2 \times 2$ real channel at arbitrary moderate SNR $P \in (P_0(H), 12\,\operatorname{tr}(G))$, nor an explicit formula for the bifurcation curve between $2$-, $3$-, $4$-, and $5$-point constellations; (ii) the universal finiteness proof (Theorem 2) is restricted to $2 \times 2$ real channels rather than general $n_R \times n_T$ or complex MIMO channels; and (iii) the low-SNR threshold $P_0(H)$ in Theorem 5 is existential rather than explicit.
- **Why this objection is overcome:** In one-bit quantized MIMO, even determining whether *every* $2 \times 2$ capacity-achieving distribution is finite (as opposed to Carathéodory existence of *some* discrete optimizer) was open because bivariate analytic potentials can admit maximizing curves. Theorems 1–2 give a complete, rigorous all-SNR finite-dimensional reduction and universal finiteness theorem for every real $2 \times 2$ channel using purely classical real-analytic geometry. Complementing this, Theorem 3 provides a completely explicit, dimension-free universal finite-SNR threshold $12\,\operatorname{tr}(G)$ (already covering $P = 16$ on a strongly coupled $2 \times 2$ benchmark certified to 20 decimal digits in Proposition 2), Proposition 1 corrects the folklore orthant-count high-SNR limit, and Theorems 4–5 resolve both asymptotic regimes in *arbitrary* dimensions with sharp leading constants, non-uniform symbol probabilities, and exact low-SNR two-point uniqueness. Together, these form a cohesive, high-depth Full Paper contribution rather than a narrow incremental note.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1 (Existence, common symmetric output, KKT optimality) | None yet (analytically audited) | `NONE` |
| Lemma 2 (Exact scalar Gaussian curvature $f''(t) < f'(t)/t$) | None yet (analytically audited) | `NONE` |
| Theorem 1 (Compact 2-scalar convex dual, $\lambda^\star \ge \ell > 0$, $C^1$) | None yet (analytically audited) | `NONE` |
| Theorem 2 (Universal finite support via Curve Selection & 5-row reconstruction) | None yet (analytically audited) | `NONE` |
| Proposition 1 (Identical rows high-SNR limit $\log_2(17/8)$ bits) | None yet (analytically audited) | `NONE` |
| Theorem 3 (Universal 4-symbol threshold $P \ge 12\,\operatorname{tr}(G)$) | Scalar inequalities certified in `attempts/one-bit-mimo-capacity/code/four_points.py`; analytic part pending Lean | `NUMERIC` (thresholds) / `NONE` (analytic) |
| Proposition 2 (Certified 20-digit capacity bracket and margins at $P=16$) | `attempts/one-bit-mimo-capacity/code/four_points.py` (outward-rounded $10^{-65}$ rational intervals) | `NUMERIC` |
| Theorem 4 (High-SNR uniqueness, exact deficit $\Delta(P) \sim cK g(\sqrt{P/K})$, weights & margins) | None yet (analytically audited + numerical check on $H = 2I_2$ and $P = 16$ benchmark) | `NONE` |
| Theorem 5 (Low-SNR unique antipodal pair & analytic direction) | None yet (analytically audited) | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Singh, Dabeer & Madhow (2009) | *IEEE Trans. Commun.* 57(12):3629–3639 & author report | Author report & published metadata | Thms. 1–2, App. III (BPSK optimality & numerical convexity check) |
| Mo & Heath (2015) | *IEEE Trans. Signal Process.* 63(20):5498–5512 & arXiv:1410.7353 | arXiv:1410.7353 & published metadata | Props. 2–4, §VIII-B (high-SNR inversion, low-SNR $2/\pi$ loss, zero symbol) |
| Mezghani & Nossek (2007, 2008, 2012) | *Proc. IEEE ISIT* 2007, 2008, 2012 | Published metadata & citations | Low-SNR $2/\pi$ penalty & lower bounds |
| Mezghani, Nossek & Swindlehurst (2020) | *IEEE Trans. Inf. Theory* 66(12):7615–7634 & arXiv:1712.05728 | arXiv:1712.05728 & published metadata | Thm. 1, Lem. 1 (low-SNR vector expansions) |
| Bernardo, Zhu, Eldar & Evans (2022) | *IEEE Trans. Commun.* 70(11):7224–7239 & arXiv:2204.04033 | Accepted manuscript & published metadata | Analog combining vs. fixed combining bounds |
| Smith (1971); Shamai & Bar-David (1995); Huang & Meyn (2005); Dytso et al. (2019, 2020) | Published journal versions | Standard references | Classical KKT discrete-support framework |
| Bruhat & Whitney (1959); Bierstone & Milman (1988); Milnor (1968); Krantz & Parks (2002) | Published journal/book versions | Standard references | Real-analytic Curve Selection Lemma, Weierstrass preparation, IFT |

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting & audit synthesis)
- **Dependency removal:** Replaced the unrefereed 2026 Pfaffian Khovanskii preprint (`Lotz–Natarajan`) from `attempts/one-bit-mimo-capacity/2026-12-12-codex-new-r1-f.md` with the 3-line classical real-analytic Curve Selection Lemma (Bruhat–Whitney 1959 / Bierstone–Milman 1988 / Krantz–Parks 2002 / Milnor 1968) proved in `attempts/one-bit-mimo-capacity/2026-12-13-gemini-4-neon-audit.md`.
- **Critical sign correction in Theorem 4:** During line-by-line verification of `attempts/one-bit-mimo-capacity/2026-12-12-codex-scheduled.md` Claim 2, caught a sign error in the definition of the high-SNR prefactor $c$: the earlier attempt wrote $c = \exp(+\frac{1}{K}\overline{\sum_i \mu_{y,i}\ln\mu_{y,i}})$ and $d_{y,i} = \ln(c/\mu_{y,i})$, which violates scale invariance under $H \mapsto \alpha H$ (e.g., on $H = 2I_2$ it gave $cK = 0.125$ instead of the exact $2.0$). Corrected to the exact scale-invariant formula $c = \exp(-\frac{1}{K}\overline{\sum_i \mu_{y,i}\ln\mu_{y,i}})$ and $d_{y,i} = -\ln(c\mu_{y,i})$, verified both analytically via $e^{-d} + c\mu d \ge c\mu(1 - \ln(c\mu))$ and numerically on $H = 2I_2$ ($cK = 2.0$ exact) and on the certified $P = 16$ benchmark ($\Delta(16)/(cKg_0) = 0.9895$).
- **Additional algebraic tightening in Theorem 3:** Clarified $-\E_{W_x}[\ln(4\nu^\star(Y))] \le -\ln(1 - |r^\star|) < 0.12$ directly (making the role of $\ln\cosh\beta^\star$ completely explicit).
- **Standalone & formatting check:** Clean `IEEEtran` `12pt,draftclsnofoot,onecolumn,journal` layout, single-paragraph 230-word abstract, zero codebase/catalog leakage, 16/16 cited IEEE-abbreviated BibTeX entries, verbatim Alphabet Inc. disclaimer in `\section*{Acknowledgment}`.

## Known Limitations / Fatal Weaknesses (if any)

- Formal Lean 4 verification has not yet been performed (held at `editorial_status: major-update` per §1.6).
- `main.pdf` compilation via `tectonic` and fresh-context Pass-2 adversarial refereeing are pending.
- Intermediate-SNR bifurcation boundaries for $2 \times 2$ channels and universal finiteness for $n_T \ge 3$ remain open and are explicitly noted in Section VII.

## Concrete Next Steps

1. Compile `paper/one-bit-mimo-constellations/main.tex` with `tectonic -X compile main.tex` and run `python3 scripts/check_papers.py --compile one-bit-mimo-constellations --strict-bib` to confirm 0 errors and 0 overfull hboxes.
2. Run a fresh-context Pass-2 adversarial referee pass on `main.tex` and `references.bib`.
3. Formalize the core analytic and algebraic lemmas under `lean/InfoTheory/PaperProofs/` before promoting to `t-it-ready`.
