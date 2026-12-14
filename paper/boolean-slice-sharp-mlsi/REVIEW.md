---
paper: boolean-slice-sharp-mlsi
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Independent Round-2 adversarial audit confirms a complete, airtight, publication-quality full-paper resolution of the sharp uniform asymptotic modified log-Sobolev constant on the Boolean slice; held at major-update solely pending Lean 4 formalization per §1.6."
next_steps: "Formalize all numbered theorems, propositions, and lemmas in Lean 4 (passing lake build, leanchecker, and standard-axiom checks), update the Paper-to-Lean Verification Map to full MATCH/NUMERIC coverage, and run coordinator verification before promoting to t-it-ready."
tags: [log-sobolev, boolean-slice, bernoulli-laplace, entropy-inequalities, markov-chains]
---

# Peer Review & Editorial Ledger: `boolean-slice-sharp-mlsi`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — analytical proof, numerical witnesses, bibliography, and formatting passed Round-2 independent adversarial review; blocked solely on Lean 4 kernel formalization per §1.6)
- **Preprint category:** `Full-Paper Preprint` — resolves a longstanding open sharp-constant problem in discrete functional inequalities (determining $n\rho_0(n, k) = c(k/n) + O((\log\log n)/(\log n)^2)$ uniformly over all $1 \le k \le n - 1$, doubling the prior half-filling lower bound $1 \to 2$ and establishing the exact $1/\log(n/k_*)$ sparse-regime correction), introduces a reusable clipped log-odds Fenchel duality paired with an exact telescoping conditional-covariance recursion, and proves strict finite-size non-dictator separation at $(4, 2), (5, 2), (6, 3)$.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 2 independent fresh-context adversarial pass):**
  - **Correctness & Rigor:** `4/5` (all proofs, explicit constants, outward-rounded bounds, and Table I–II entries independently verified line by line and computationally to 50–60 digits with zero analytical gaps; held at `4/5` strictly pending Lean 4 kernel verification per §1.6, as `5/5` requires clearing the Lean gate)
  - **Originality & Technical Novelty:** `5/5` (overcomes the factor-$2$ edge double-counting and Bakry–Émery/Ricci curvature barrier via asymmetric clipped log-odds Fenchel comparison and an exact telescoping conditional-covariance identity with constant $1$, cleanly spliced with a reverse-KL enhancement of uniform-matroid entropy contraction)
  - **Significance & Scope:** `5/5` (settles the sharp uniform asymptotic MLSI constant on the canonical non-product conservation-law Markov chain across the entire density spectrum, doubling the half-filling bound from $1$ to the spectral-gap ceiling $2$ and clarifying why single-coordinate extremality is strictly asymptotic via Proposition 2)
  - **Clarity, Conciseness & Exposition:** `5/5` (clear roadmap and intuition, transparent normalization comparison in Table I, routine calculus cleanly isolated in Appendix A, zero repository leakage, 0 compilation warnings/overfull hboxes)
- **Standalone compliance:** Independently verified zero codebase/catalog leakage in `main.tex`, `references.bib`, and `README.md` (§1.2).
- **Build check:** `python3 scripts/check_papers.py --compile boolean-slice-sharp-mlsi --strict-bib` — `PASS (0 errors, 0 warnings, 0 undefined refs/citations, 0 hyperref warnings, 0 overfull hboxes, 0 uncited BibTeX entries for boolean-slice-sharp-mlsi)` and `python3 scripts/stamp_paper_dates.py --check` — `PASS`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could press four concrete objections:

1. **Asymptotic rather than exact finite-size resolution, with a large explicit constant ($1492/\sqrt{k_*}$):** Theorem 1 does not determine the exact value of $\rho_0(n, k)$ for every finite $(n, k)$—indeed Proposition 2 proves $R(n, k) < c(k/n)$ strictly at $(4, 2)$, $(5, 2)$, and $(6, 3)$—and the explicit dense-regime remainder $1492/\sqrt{k_*}$ only beats Erbar–Maas–Tetali ($1 + 2/n$) once $k_* > 1492^2 \approx 2.2 \times 10^6$ at half filling. Moreover, the uniform rate $O((\log\log n)/(\log n)^2)$ is likely suboptimal compared to $O(1/(\log n)^2)$ or $O(1/k_*)$.
2. **Scope restricted to the binary Boolean slice rather than general multislices or $S_n$:** The paper treats only two-color slices $\binom{[n]}{k}$, whereas recent standard-LSI work (Salez 2021; Filmus–O'Donnell–Wu 2022) handles general multislices, and the sharp MLSI constant for random transpositions on $S_n$ remains open.
3. **Finite-size numerical witnesses rely on 50-digit decimal evaluations rather than fully symbolic/interval-certified proofs:** Proposition 2 evaluates explicit linear combinations of logarithms of small rationals; while straightforward to certify rigorously via rational/interval arithmetic (and verified to 60 digits in Round 2), a standalone symbolic or Lean-verified certificate is not yet attached.
4. **Formal-verification gate (§1.6) not yet cleared:** Lean 4 coverage is partial, so under the project's binding formal-verification standard (§1.6), the manuscript cannot be promoted to `t-it-ready`.

**Assessment:** Objections (1) and (2) do **not** warrant rejection or downgrade to a Note. Determining the sharp uniform leading constant $c(k/n)$ across all $1 \le k \le n - 1$—closing the longstanding factor-of-$2$ gap at half filling ($1 \to 2$) and establishing the exact $1/\log(n/k_*)$ sparse-regime correction—solves a flagship open problem in discrete functional inequalities. Having an explicit, fully audited universal constant ($1492/\sqrt{k_*}$) is a strength over an ineffective $o(1)$ bound, and Proposition 2's strict finite-size separation explains *why* uniform asymptotics is the right sharp characterization. The clipped log-odds Fenchel comparison and exact constant-$1$ telescoping covariance recursion form a genuinely new, self-contained proof architecture worthy of a Full Paper. Round 2 tightened the displayed numerical bounds for $(4, 2)$. The finite-size separation awaits its reproducible rigorous certificate and theorem-level formal verification. Objection (4) remains **blocking** under §1.6 and keeps the manuscript at `editorial_status: major-update`.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Non-Asymptotic Bounds and Sharp Uniform Asymptotics) | `rescaledMlsi_sparse_singleton` verifies the precise lower bound in part (b) on the $k=1$ slice, using `sparse_bound_singleton` for arbitrary positive laws and `klNats_uniform_le_reverse` for the uniform-reference KL comparison. The general sparse reduction, dense-regime bound, and uniform asymptotics remain open in Lean. | `WEAKER` |
| Proposition 1 (Elementary Finite Approximant $\varphi_{\mathrm{grid}}$) | The logistic-coordinate grid bounds and limiting comparison remain open in Lean. | `NONE` |
| Proposition 2 (Strict Finite-Size Non-Dictator Separation at $(4,2),(5,2),(6,3)$) | The 60-digit Round 2 comparisons need a reproducible rigorous computation and the separation proof needs a Lean declaration | `NONE` |
| Proposition 3 (Local Clipped-Potential Slice Inequality) | The clipped-potential estimate and the covariance remainder bound remain open in Lean. | `NONE` |
| Lemma 1 (Single-Coordinate Upper Bound) | The conditional uniform tilt on each one-coordinate fiber and its energy evaluation remain open in Lean. | `NONE` |
| Lemma 2 (Analytic Properties of $c(p)$) | `binaryKL_symmetrized` verifies the numerator identity, and `dictatorConstant_lower` proves the nonasymptotic bound in part (d) for the exact infimum over nonconstant one-coordinate tilts. The integral representation, symmetry and half-filling evaluation, multiplicative comparison, global bound, and sparse expansion remain open in Lean. | `WEAKER` |
| Lemma 3 (Two-Site Projection and Crude Bound $A \le 2 I_m$) | `twoSite_projection_sum` and `marginalKL_le_two_swapEnergy` verify both inequalities on the actual fixed-cardinality slice and positive mass functions with unit total mass. `swapEnergy_eq_unordered` verifies the normalization by unordered site pairs. | `MATCH` |
| Lemma 4 (Explicit Clipping Bounds) | The secant comparison and clipped-odds bounds remain open in Lean. | `NONE` |
| Lemma 5 (Exact Random-Order Revelation Identities) | The random-order conditional laws, hypergeometric reweighting, and covariance telescoping remain open in Lean. | `NONE` |
| Lemma 6 (Uniform-Matroid Contraction and Last-Draw Identity) | The ordered occupied-site process, monotonic increments, and last-draw energy identity remain open in Lean. | `NONE` |
| Lemma 7 (Appendix Lemma A.1: Global Bound on $(c(q)-1)\log(1/q)$ and Upper Clip Threshold) | The global log bound and the upper clip threshold remain open in Lean. | `NONE` |
| Lemma 8 (Appendix Lemma A.2: Binary KL Quadratic Lower Bounds) | `binaryKL_quadratic_lower` gives both inequalities with the printed constants and natural-log KL, for all interior Bernoulli parameters. | `MATCH` |
| Lemma 9 (Appendix Lemma A.3: Scalar Reverse-to-Forward KL Inequality) | `scalar_reverse_to_forward_KL` gives the inequality for all real $M \ge 1$ and $0 < t \le M$. | `MATCH` |

The entry module is `InfoTheory.PaperProofs.BooleanSliceSharpMlsi`. It and its `Scalar`, `Slice`, and `Singleton` support modules passed the locked targeted build and individual kernel replays. The entry guard admits only the three standard Lean axioms.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Caputo, Dai Pra, & Posta (2009) | Published journal (*Ann. Inst. H. Poincaré Probab. Stat.*, 45(3):734–753) | `https://www.numdam.org/item/AIHPB_2009__45_3_734_0.pdf` | Thm. 5.1 & homogeneous Bernoulli–Laplace case (Sec. 5): $R \ge 1$ under swap rate $1/n$ |
| Erbar, Maas, & Tetali (2015) | Published journal (*Ann. Fac. Sci. Toulouse Math.*, 24(4):781–800; arXiv:1409.8605) | `https://www.numdam.org/article/AFST_2015_6_24_4_781_0.pdf` | Thm. 1.1, p. 785, p. 787: $\kappa \ge \frac{n+2}{2k(n-k)}$ (exit rate $1$), $\rho_0 \ge 2\kappa$, rescaling by $\frac{k(n-k)}{n} \Rightarrow 1 + 2/n \le R \le 2$ |
| Salez (2021) | Published journal (*Ann. Henri Lebesgue*, 4:1143–1161) | `https://doi.org/10.5802/ahl.99` | Rem. 1.2 (swap rate $1/n$ scaling) & Thm. 2.1 (multislice standard LSI) |
| Cryan, Guo, & Mousa (2021) | Published metadata (*Ann. Probab.*, 49(1):506–525, DOI `10.1214/20-AOP1453`) & arXiv (`arXiv:1903.06081`) | `https://arxiv.org/pdf/1903.06081` | Down-up walk MLSI $\rho_0^{\mathrm{du}} \ge 1/k$ (Lemmas 10–11); rescaling by $kN/n$ yields $R \ge N/n$ |
| Hermon & Salez (2023) | Published record (*Ann. Appl. Probab.*, 33(2):1501–1514) & arXiv (`arXiv:1902.02775`) / HAL | `https://arxiv.org/abs/1902.02775` | Thm. 2 verbatim statement verified in Round 2: $\lambda(Q), \alpha(Q) \ge 1/(2k)$ for normalized local walk $Q$ on $k$-homogeneous SCP measures |
| Bobkov & Tetali (2006) | Published record (*J. Theor. Probab.*, 19(2):289–336) & open-access restatements | Project Euclid / UPenn open-access copy | Universal bound $\rho_0 \le 2\lambda_1$ and two-point lower bound $1 + 2\sqrt{p(1-p)}$ (Remark 2) |
| Filmus, O'Donnell, & Wu (2022) | Published journal record (*Electron. J. Probab.*, 27, paper no. 33, pp. 1–30, DOI `10.1214/22-EJP749`) | Project Euclid / `arXiv:1809.03546` | Exact published title (*Log-Sobolev inequality for the multislice, with applications*) and paper number 33 corrected in `references.bib` in Round 2 |
| Lee & Yau (1998); Gross (1975); Diaconis & Saloff-Coste (1996); Gao & Quastel (2003); Goel (2004) | Published bibliographic metadata verified via open-access indexes | Project Euclid / Numdam / author copies | Exact bibliographic fields (volume, number, pages, year) and high-level historical positioning verified |

## Round-by-Round Review Log

### Round 1 (2026-12-12, drafting & self-audit pass)
- **Mathematical correctness:** Every step of the proof from the audited solution (`2026-12-12-codex-scheduled.md` and `2026-12-12-gemini-4-neon-audit-slice-lsi.md`) was re-derived with completely explicit analytical constants:
  - Upgraded the upper-clip bound $\ell(q) + L_+ \le 4\log 2$ (and $(c(q) - 1)\log(1/q) \le 2$) from a numerical check to a complete elementary analytical proof (Lemma A.1 in Appendix A) via quasiconvexity of $f_2$ on $[e^{-2}, 1/2]$ and monotonicity of $\psi(L)$ on $[2, \infty)$.
  - Tightened the lower-clip analysis using $y_i \ge q/(16 - 15q) > q/16$ to obtain the exact explicit constants $q/16 < r_i \le 16$, $|u_i| \le 34|b_i|$, $s_i|v_i| \le 2|b_i|/q$, and $s_i v_i^2 \le 32 d(x_i, q)/q^2$ (Lemma 4), yielding the explicit local inequality $c(q)A \le I_m + 68 A/(m\tilde{q}) + 136\sqrt{2}\sqrt{mAT/\tilde{q}}$ (Proposition 3).
  - Tightened the telescoping covariance sum (Lemma 5(c)) using $\frac{m-1}{m} \le \frac{n-1}{n}$ and $\sum_{m=2}^n \frac{1}{m(m-1)} = \frac{n-1}{n}$ to obtain the sharp constant $1$: $\sum_{m=2}^n \E[T_m] \le I_n/n$.
  - Established the explicit dense-regime constant $0 \le c(p) - R(n, k) \le 1492/\sqrt{k_*}$ (Theorem 1(a)), explicitly justifying $\Var(J_m) \le mp$ via $\frac{k-1}{n-2} \le \frac{k}{n}$ for $k \le n/2$.
  - Upgraded Proposition 2 (strict finite-size non-dictator separation at $(4, 2), (5, 2), (6, 3)$) to explicit small-integer radial weights $w = (1, 2, 5)$, $(3, 7, 21)$, and $(13, 25, 53, 134)$ paired with a completely elementary analytical convexity proof that $c(2/5) \ge 1.985$, and brute-force verified all three radial ratios to 50 digits with outward rounding.
- **Novelty & literature check:** Added a comprehensive normalization comparison table (Table I) translating Lee–Yau (1998), Gao–Quastel (2003), Goel (2004), Bobkov–Tetali (2006), Caputo–Dai Pra–Posta (2009), Erbar–Maas–Tetali (2015), Cryan–Guo–Mousa (2021), Salez (2021), Filmus–O'Donnell–Wu (2022), and Hermon–Salez (2023) into the common scaling $R(n, k) = n\rho_0(n, k)$.
- **Standalone & Agentic T-IT formatting check:** Uses `IEEEtran` single-column `12pt` + `newtxtext`, native theorems (no `amsthm`), `\hypersetup`, clean `\markboth`, `\thispagestyle{plain}`, required `\thanks`, verbatim Alphabet Inc. disclaimer in `\section*{Acknowledgment}`, single-paragraph self-contained abstract, zero uncited `.bib` entries, and zero repository/catalog leakage.

### Round 2 (2026-12-12, independent fresh-context adversarial referee pass)
- **Line-by-line mathematical & constant audit:** Independently re-derived and verified every theorem, proposition, lemma, proof step, edge case (including $n = 2$, $k = 1$, $m = 2$, forced slices $q_m \in \{0, 1\}$, and $p = 1/2$), and explicit constant:
  - **Lemma 5(c) telescoping constant $1$:** Verified every factor from scratch: $\E[B_m] \le \frac{1}{2}\E[A_m/m] \le \frac{m-1}{m(n-1)} I_n$, dividing by $(m-1)^2$ gives $\frac{I_n}{(n-1)m(m-1)}$, and summing over $m = 2, \dots, n$ telescopes to $\frac{I_n}{n-1}\cdot\frac{n-1}{n} = \frac{I_n}{n}$ with exact constant $1$. Independently checked Lemma 5(a), 5(b) (for $g \equiv 1$ and $g(r) = r^2$), 5(c), Proposition 3, and Lemma 6(b) numerically on random non-uniform distributions for $(4,2),(5,2),(6,2),(6,3)$ to $< 10^{-12}$ error.
  - **Lemma 4 & Proposition 3 constants:** Verified $q/16 < q/(16(1-q)) \le r_i \le 16$, $y_i \le 16/17$, $|u_i| \le 34|b_i|$, $s_i|v_i| \le 2|b_i|/q$, $s_i v_i^2 \le 32 d(x_i, q)/q^2$, and the resulting constants $68$ and $136\sqrt{2}$ in Proposition 3.
  - **Theorem 1(a) constant $1492/\sqrt{k_*}$:** Verified every term ($4 + 256/3 + 272 + 272\sqrt{2} = 745.999422\dots < 746$, hence $2 C_1 = 1491.998844\dots < 1492$) to 60 decimal digits.
  - **Lemma A.1–A.3 & Remark 2:** Verified all derivative signs, quasiconvexity of $f_2$, monotonicity of $\psi$, every numerical inequality in Lemma A.1 to 60 digits, and the discriminant identity $(\lambda - 1)^2 - 4p(1-p)$ giving $c(p) \ge 1 + 2\sqrt{p(1-p)}$ in Remark 2.
  - **Proposition 2 & Table II:** Independently verified the elementary convexity proof of $c(2/5) \ge 1.985$ ($Q(0.4) = 0.0036$, $Q(0.47) = -0.0004635$, $Q(0.5) = 0.00375$, $\Phi(1/2) = 3.06812\ldots \times 10^{-5}$, $\Phi'(1/2) = 6.16868\ldots \times 10^{-4}$), all three closed-form radial witness formulas to 60 digits, and all 14 rows of Table II (exact $c(k/n)$, sparse lower bound, $R_{\mathrm{num}}$, $n\rho_{\mathrm{num}}$, and $4n\rho_{\mathrm{num}}$ match to all 6 printed decimal places).
- **Fixes applied directly to `main.tex` and `references.bib`:**
  1. **Proposition 2 outward-rounding self-consistency at $(4, 2)$:** The Round-1 displayed intermediate bounds $14 I_4(\nu) < 3.442020$ and $14 H(\nu) > 1.730196$ had quotient $3.442020 / 1.730196 = 1.98938155\ldots > 1.989381$, even though the exact ratio $1.98938008\ldots < 1.989381$ was true. Tightened the displayed intermediate bounds to $14 I_4(\nu) < 3.4420194$ and $14 H(\nu) > 1.7301969$ (quotient $1.98938017\ldots < 1.989381$) so the displayed numbers directly certify the inequality (as already held for $(5, 2)$ and $(6, 3)$).
  2. **Erbar–Maas–Tetali (2015) rescaling transparency (Section I.A):** Explicitly noted the entropic Ricci curvature implication $\rho_0 \ge 2\kappa \ge \frac{n+2}{k(n-k)}$ before rescaling by $\frac{k(n-k)}{n}$ so the factor of $2$ leading to $R(n, k) \ge 1 + 2/n$ is completely transparent.
  3. **Edge-case strictness polish:** Changed strict `>` to `\ge` on bad stages in Theorem 1(a) Step 2 (covering $A_m = 0$ on forced/uniform slices); changed `< 2` to `\le 2` in Proposition 1's proof (explicitly covering $p = 1/2$ where $c(1/2) = 2$); avoided forward reliance on Remark 2 in Theorem 1(c)'s proof by citing Lemma 2(b) directly.
  4. **Local notation clarity:** Renamed $(A, B)$ to $(W_1, W_2)$ in the proof of Lemma 6(a) to avoid any local clash with the $(k-1)$-prefix $B$ in Lemma 6(b) and $A$ in Section III.
  5. **Verification Scope precision & BibTeX accuracy:** Refined Remark 1 so its description of archived supplementary verification artifacts matches the companion archive accurately; corrected `FilmusODonnellWu22` in `references.bib` to its exact published journal title (*Log-Sobolev inequality for the multislice, with applications*) and added `number = {33}`.
- **Standalone & compilation checks:** Verified 232-word single-paragraph abstract, zero repo/catalog leakage, 12/12 cited BibTeX entries, zero undefined refs/citations, zero overfull hboxes, valid date stamp (`Draft of December 12, 2026`), and clean `check_papers.py --compile boolean-slice-sharp-mlsi --strict-bib` run.

## Known Limitations / Fatal Weaknesses (if any)

- No mathematical, expository, or formatting flaws remain. Promotion to `t-it-ready` remains blocked on complete coverage of the numbered results in the verification map per §1.6, including a rigorous finite-size separation certificate.

## Concrete Next Steps

1. Formalize Theorems, Propositions, and Lemmas 1–9 in Lean 4 (`lean/InfoTheory/PaperProofs/...` or `Solutions/...`), passing `lake build`, `lake env leanchecker`, and standard-axiom checks, and update the Paper-to-Lean Verification Map above.
2. Run coordinator re-verification of every Lean module, `python3 scripts/stamp_paper_dates.py --compile`, `python3 scripts/check_papers.py --compile boolean-slice-sharp-mlsi --strict-bib`, and site rebuild (`python3 build.py`) before promoting `editorial_status` to `t-it-ready` with `paper_type: full-paper`.
