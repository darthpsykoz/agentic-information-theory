---
paper: one-bit-mimo-constellations
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Passed independent fresh-context Pass-2 adversarial referee audit with all proofs, Curve Selection Lemma step, outward-rounded 20-digit rational certificate, and BibTeX verified (six minor notation/precision/rounding items fixed in main.tex); held at major-update solely pending main.pdf recompilation and §1.6 Lean 4 formalization."
next_steps: "Recompile main.pdf via tectonic after Pass-2 edits, confirm zero errors/warnings/overfull hboxes via scripts/check_papers.py --compile one-bit-mimo-constellations --strict-bib, and formalize core theorems in Lean 4 before promoting to t-it-ready."
tags: [one-bit-quantization, mimo, channel-capacity, discrete-input, convex-duality, real-analytic-geometry, asymptotics]
---

# Peer Review & Editorial Ledger: `one-bit-mimo-constellations`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, gated solely by §1.6 Lean 4 formalization requirement and `main.pdf` recompilation after Pass-2 fixes)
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

The entry module `InfoTheory.PaperProofs.OneBitMimoConstellations` passed the targeted build and standard-axiom guard. Kernel replay passed for the entry and its `EntropyBounds`, `IdenticalRows`, and `Reconstruction` support modules.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1 (Existence, common symmetric output, KKT optimality) | None yet (analytically audited) | `NONE` |
| Lemma 2 (Exact scalar Gaussian curvature $f''(t) < f'(t)/t$) | None yet (analytically audited) | `NONE` |
| Theorem 1 (Compact 2-scalar convex dual, $\lambda^\star \ge \ell > 0$, $C^1$) | None yet (analytically audited) | `NONE` |
| Theorem 2 (Universal finite support and exact reconstruction) | `reconstructed_output_law` proves that the printed reconstruction moments give the exact symmetric two-bit output law. `reconstruct_on_five` and `reconstruct_on_three_orbits` preserve the printed constraints using at most five symbols or three antipodal orbits whenever a finite reconstruction is feasible. Finiteness of the Gaussian dual maximizer set and the capacity-optimality equivalence remain open in Lean. | `WEAKER` |
| Proposition 1 (Identical-row high-SNR capacity) | `identicalRowCapacity_tendsto` and `identicalRowCapacity_tendsto_bits` give the printed limits for any nonzero identical row. The upper bound holds over all Borel input laws under average power and the lower bound uses the printed ternary weights. `identicalRows_openOrthants` identifies the two intersections and `identicalRow_limit_gt_log_two` verifies the strict improvement. | `MATCH` |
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

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Pass)
- **Line-by-line mathematical verification:** Independently audited every proof step, derivative, Hessian sign, KKT condition, compactness/attainment argument, and asymptotic expansion across Lemmas 1–2, Theorems 1–5, Propositions 1–2, and Appendices A–B. Verified in particular:
  - Lemma 2's integral identity $e^{t^2}\Phi(t)\Phi(-t) = \frac{1}{2\pi}\int_{[0,\infty)^2} e^{-(x^2+y^2)/2}\cosh(t(x-y))\dd x\dd y$ and Leibniz differentiation giving $f''(t) < f'(t)/t$;
  - Theorem 1's identity $h((1+q_1)/2) = (1-q_1)\atanh(q_1) + \ln(2/(1+q_1))$, explicit positive power-price bound $\lambda^\star \ge \ell > 0$, uniqueness of $(b^\star, \lambda^\star)$, and $C^1$ differentiability;
  - Theorem 2's sign rule, diagonal Hessian negativity $F_{uu}, F_{vv} < 0$ at every nonzero maximizer, IFT isolation of $S \setminus \{0\}$, and application of the classical real-analytic Curve Selection Lemma to the semianalytic set $S \setminus \{0\} = \{M - F_{b,\lambda}(x) = 0,\, \|x\|_2^2 > 0\}$;
  - Proposition 1's exact identical-row limit $\ln(17/8) = \log_2(17/8)$ bits;
  - Theorem 3's Gershgorin strict convexity bound on $[1.5, \infty)^2$ and strict diagonal dominance of the $4 \times 4$ channel transition matrix;
  - Theorem 4's scale-invariant constant $c$, tight zero-multiplier constraint handling, exact power identity, and first-order symbol probability expansion;
  - Theorem 5's support collapse, desingularized spherical-radial expansion $D(W_{ru}\|R) = D(U\|R) + r^2 B(r^2, u, R)$, strict radial concavity, and analyticity of $u^\star(P)$.
- **Independent high-precision numerical check:** Independently re-evaluated all seven Theorem 3 scalar inequalities and Proposition 2's 32-digit rational trial parameters at 60-digit precision (`decimal`): confirmed $w_+ \in (0.5016888500791403282, 0.5016888500791403284)$, $\beta \approx 0.00348922 < 0.12$, $V - B \approx 6.61 \times 10^{-33} < 10^{-30}$, $4 \cdot 84(V - B)/\lambda \approx 2.54 \times 10^{-27} < 10^{-24}$, and $C_{\mathrm{bits}}(H, 16) = 1.9966117843329804207600...$ strictly inside the outward-rounded bracket $(1.99661178433298042075, 1.99661178433298042077)$.
- **Targeted fixes applied to `main.tex` during Pass 2:**
  1. Eliminated a notation collision in Section III where `g` was reused locally as $\max\{\|h_1\|_2, \|h_2\|_2\}$ despite $g(t) := h(Q(t))$ being defined globally in Section II; renamed the local scalar to $h_{\max}$ (lines 225–283).
  2. Fixed a backwards equation reference `\eqref{eq:box-consts}--\eqref{eq:F-def}` in Theorem 1 (which printed `(8)--(7)` and omitted the paragraph defining $\ell$) to `\eqref{eq:box-consts} and the paragraph immediately following it`.
  3. Clarified Theorem 2(2) so the iff condition on $J := \supp(\pi) \subseteq S$ has no ambiguity regarding zero-weight points in $J$, and explicitly noted $b^\star := 0$ when one row of $H$ vanishes.
  4. Tightened Theorem 2 Step 3d from "continuous and nonconstant" to "real analytic and nonconstant, it cannot be constant on any open subinterval" so that every $\gamma(t)$ ($0 < t < \varepsilon$) is rigorously a nonzero accumulation point of $S$.
  5. Added the explicit two-line uniqueness argument for the outer minimizer $(\beta^\star, \lambda^\star)$ (and coercivity via $\lambda^\star > 0$) in Theorem 3 Step 3.
  6. Corrected the 5-digit rounding of $c = 0.9527606784\dots$ in Remark 1 from `0.95275` to `0.95276`.
- **BibTeX, abstract, and standalone audit:** Verified 16/16 BibTeX entries cited (0 uncited, 0 missing), confirmed accurate author/volume/page metadata (including `DytsoEtAl2019` and `MezghaniNossekSwindlehurst2020`), 240-word single-paragraph abstract, intact `Draft of December~13, 2026 % PAPER-DATE`, verbatim Alphabet Inc. disclaimer, and zero repository/catalog leakage.

## Known Limitations / Fatal Weaknesses (if any)

- Formal Lean 4 verification has not yet been performed (held at `editorial_status: major-update` per §1.6).
- `main.pdf` recompilation via `tectonic` is needed after Pass-2 edits.
- Intermediate-SNR bifurcation boundaries for $2 \times 2$ channels and universal finiteness for $n_T \ge 3$ remain open and are explicitly noted in Section VII.

## Concrete Next Steps

1. Recompile `paper/one-bit-mimo-constellations/main.tex` with `tectonic -X compile main.tex` and run `python3 scripts/check_papers.py --compile one-bit-mimo-constellations --strict-bib` to confirm 0 errors and 0 overfull hboxes.
2. Formalize the core analytic and algebraic lemmas under `lean/InfoTheory/PaperProofs/` before promoting to `t-it-ready`.
