---
paper: sparse-pca-herglotz-query-bounds
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: statistical-info-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Complete, independently audited analytical draft with certified outward-rounded constants and sharp rectangular sparse PCA total-variation bounds (Pass-2 referee caught and fixed a 50/9 vs. 100/9 arithmetic typo in Theorem 1, a missing explicit alpha*beta < 1 hypothesis in Corollary 1, Table II/III outward-rounding slips, and minor edge-case guards); held at major-update strictly pending Lean 4 formalization under §1.6."
next_steps: "Formalize Theorem 1, Lemma 1, Theorem 2 (Lemmas 2--4), Corollary 1, and Proposition 1 in Lean 4 under lean/InfoTheory/PaperProofs/ (passing lake build, leanchecker, and standard-axiom checks), update the Paper-to-Lean map and verification remarks in main.tex, and run coordinator verification prior to promotion to t-it-ready."
tags: [sparse-pca, spiked-covariance, information-computation-gap, herglotz-inequality, total-variation, adaptive-queries]
---

# Peer Review & Editorial Ledger: `sparse-pca-herglotz-query-bounds`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — Pass-2 fresh-context adversarial referee audit complete; held strictly pending Lean 4 formalization per §1.6)
- **Preprint category:** `Full-Paper Preprint` — justified by contribution depth rather than length: the manuscript introduces a reusable dimension-free Herglotz relative-derivative inequality for Gaussian polynomials with explicit constants (Theorem 1 & Lemma 1), a new exterior-wedge moving gradient-span + truncated Gaussian rotation integration-by-parts proof architecture yielding unconditional total-variation indistinguishability for adaptive linear + polynomial-batch queries across the full rectangular $(n, p, k, \lambda)$ hard phase (Theorem 2 & Corollary 1), and a matching finite-sample exhaustive signed-scan upper bound (Proposition 1).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `3.5/5` (all analytical proofs, boundary cases, and outward-rounded numerical constants verified line by line in an independent fresh-context Round 2 audit with all 7 defects resolved, but strictly held below `5/5` until Lean 4 formalization clears §1.6)
  - **Originality & Technical Novelty:** `4.5/5` (explicit-constant Herglotz Gaussian relative-derivative bound + exterior-wedge $\sqrt{j}$ adapted-basis contraction + truncated Gaussian rotation TV bound for adaptive linear + polynomial batches with arbitrary postprocessing)
  - **Significance & Scope:** `4/5` (unconditional TV indistinguishability without Planted Clique across the full rectangular $(n, p, k, \lambda)$ hard phase, closing the moment-vs-threshold gap for arbitrary measurable postprocessing up to sum-of-degrees $o((mA^3)^{1/4})$)
  - **Clarity, Conciseness & Exposition:** `4.5/5` (crisp Section I positioning table, roadmap before technicalities, unambiguous sum-of-degrees terminology, routine shift-moment / geometric-series / jump-counting mechanics relegated to Appendices A--C, zero codebase leakage)
- **Standalone compliance:** Zero codebase/catalog leakage verified (`scripts/check_papers.py`)
- **Build check:** `tectonic -X compile main.tex` and `check_paper` — verified spotless after Round 2 revisions (0 errors, 0 warnings, 0 undefined refs/citations, 0 bookmark warnings, 0 overfull hboxes)

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could advance three substantive objections:

1. **Suboptimal degree ceiling relative to LDLR:** In the Wishart spiked-covariance model, Ding--Kunisky--Wein--Bandeira (2024) establish low-degree likelihood ratio (LDLR) boundedness up to degree $D \ll \min\{k, m\}$ where $m = k^2/(n\lambda^2)$, whereas Theorem 2 requires $D \ll (m A^3)^{1/4}$ (a fourth-root loss in $m$) and restricts the linear-query prefix to $q \ll p/\lambda$ (which is sublinear in the full matrix dimension $np$ whenever $n\lambda \gg 1$). Thus the result neither resolves general polynomial-time hardness of sparse PCA without the Planted Clique Hypothesis nor matches the full $D \asymp m$ degree range of the LDLR framework.
2. **Restricted adaptivity:** Only the linear-query prefix is multi-round adaptive; the polynomial stage is a single transcript-chosen batch rather than multi-round adaptive polynomial queries.
3. **Missing Lean 4 verification (§1.6 gate):** None of the numbered theorems or lemmas yet has a kernel-verified Lean 4 proof.

**Assessment:** Objection 3 is **currently blocking** and keeps the manuscript at `editorial_status: major-update` until formalization is completed. Objections 1 and 2 are genuine limitations—candidly acknowledged in Section I, Table I, and Section VII—but are **not fatal** to Full-Paper publication once Lean-verified: the LDLR $L^2$-norm bound does not imply total-variation indistinguishability for arbitrary measurable postprocessing (e.g., thresholded heavy-tailed polynomials or joint polynomial maps preceded by adaptive linear projections), nor does it reveal the latent spike $(g, v)$ afterward. Overcoming the moment-versus-TV barrier unconditionally across the entire rectangular phase diagram via a genuinely reusable Herglotz + exterior-wedge + Gaussian-rotation architecture is a substantive analytical advance well above the Full-Paper novelty and significance bar.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

The guarded entry is `InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds`. The declarations below are in its namespace.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Scalar $2D/(u+D)$ and vectorized $191D/u$ Herglotz inequalities) | `boundary_tail_mean`, `rootHerglotz_boundary_tail`, `reflectRoot_imaginary`, `trigonometric_boundary_tail`, and `polynomialOrbit_tail` prove the deterministic angular inequality with the exact scalar constant for the circular restriction of any real multivariate polynomial of degree at most $D$. The rotation step for the independent Gaussian vectors and the vectorized estimate remain open in Lean. | `WEAKER` |
| Lemma 1 (Dyadic simultaneous higher-derivative envelope $K(Z)$) | The vectorized Gaussian input and simultaneous derivative argument remain open in Lean. | `NONE` |
| Theorem 2 (Unconditional rectangular $(n,p,k,\lambda)$ adaptive-linear plus polynomial TV bound) | The adaptive Gaussian conditional laws and polynomial-stage TV bound remain open in Lean. | `NONE` |
| Corollary 1 (Rectangular hard-phase indistinguishability and automatic $\lambda/p\le M^3$) | The operational TV bound and its asymptotic specialization remain open in Lean. | `NONE` |
| Lemma 2 (Rectangular shift covariance and tensor moments $b_j\le 3Mjw_j$) | The isotropic shift covariance, signed-support overlap law, and tensor estimates remain open in Lean. | `NONE` |
| Lemma 3 (Exterior-wedge moving gradient span and $\Pr(G^c)\le C_G DM$) | The exterior contraction, uniform path bounds, and probability estimates remain open in Lean. | `NONE` |
| Lemma 4 (Truncated Gaussian rotation identity and circular variation bound) | The truncated moment formula, directional identity, and variation proof remain open in Lean. | `NONE` |
| Proposition 1 (Exhaustive signed scan) | `scan_typeI`, `scan_typeII_conditioned`, `scan_typeII`, and `signedScan_error_tendsto_zero` give the exact finite-sample bounds for the Gaussian row laws and the uniform signed spike, and the claimed success regime including the square specialization. The tail estimates follow from the Gaussian square moment-generating function `gaussianRows_energy_mgf` and Chernoff bounds. | `MATCH` |
| Tables II--III (Outward-rounded constants, MC tails, exact Hypergeometric MGF) | `attempts/sparse-pca-computational-gap/code/verify_sparse_pca_audit.py` | `NUMERIC` |
| Pinsker's inequality (Eq. (4)) | Tsybakov (2009), Lemma 2.5 | `CITED` |
| Laurent--Massart chi-square tails (Eq. (22)) | Laurent & Massart (2000), Lemma 1 | `CITED` |

Proposition 1's Lean proof derives the required chi-square tail bounds without external theorem hypotheses. Theorem 1's verified scope can be stated as a separate deterministic theorem for a polynomial evaluated along $\theta\mapsto x\cos\theta+y\sin\theta$, with uniform angular measure and bound $2D/(u+D)$. The Gaussian and vector-valued conclusions require the indicated additional proof steps.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Johnstone & Lu (2009) | *J. Amer. Statist. Assoc.*, vol. 104, no. 486, pp. 682--693 | Indexed metadata verified via web search | Spiked covariance sparse PCA formulation |
| Baik, Ben Arous & P\'ech\'e (2005) | *Ann. Probab.*, vol. 33, no. 5, pp. 1643--1697 | Indexed metadata verified via web search | BBP spectral phase transition $\lambda \asymp \sqrt{p/n}$ |
| Amini & Wainwright (2009) | *Ann. Statist.*, vol. 37, no. 5B, pp. 2877--2921 | Indexed metadata verified via web search | Diagonal thresholding & SDP thresholds |
| Cai, Ma & Wu (2013) | *Ann. Statist.*, vol. 41, no. 6, pp. 3074--3110 | Indexed metadata verified via web search | Minimax optimal rates $\sqrt{k\ln(p/k)/n}$ |
| Berthet & Rigollet (2013, COLT & AOS) | *Proc. COLT* (PMLR vol. 30, pp. 1046--1066) & *Ann. Statist.*, vol. 41, no. 4, pp. 1780--1815 | PMLR vol. 30 (`mlr.press`) & indexed metadata verified in Round 2 | Planted Clique reduction & optimal detection threshold |
| Krauthgamer, Nadler & Vilenchik (2015) | *Ann. Statist.*, vol. 43, no. 3, pp. 1300--1322 | Author/institutional copy & indexed metadata verified in Round 2 | Failure of standard SDP relaxation for $k \gtrsim \sqrt{n}$ |
| Wang, Berthet & Samworth (2016) | *Ann. Statist.*, vol. 44, no. 5, pp. 1896--1930 | Project Euclid metadata verified in Round 2 | Estimation tradeoffs under Planted Clique |
| Gao, Ma & Zhou (2017) | *Ann. Statist.*, vol. 45, no. 5, pp. 2074--2101 | Project Euclid / PMC metadata verified in Round 2 | Sparse CCA/PCA computational barriers |
| Brennan & Bresler (2019, 2020) | *Proc. COLT* (PMLR vol. 99, pp. 469--470 / arXiv:1902.07380; PMLR vol. 125, pp. 648--847) | PMLR & arXiv metadata verified in Round 2 | Full rectangular Gaussian sparse PCA reductions from PCH / Secret Leakage PC |
| Ding, Kunisky, Wein & Bandeira (2024) | *Found. Comput. Math.*, vol. 24, no. 3, pp. 865--914 (arXiv:1907.11635) | Author copies (`kunisky.com`, `ethz.ch`) verified in Round 2 | Wishart LDLR lower bound (Thm. 2.14) and subexponential-time tradeoff |
| Kunisky, Wein & Bandeira (2022) | *Mathematical Analysis, its Applications and Computation*, Springer (PROMS vol. 385), pp. 1--50 (arXiv:1907.11636) | arXiv & Springer volume metadata verified in Round 2 | General LDLR framework |
| Feldman et al. (2017) | *J. ACM*, vol. 64, no. 2, pp. 8:1--8:37 | DBLP / Dagstuhl metadata verified in Round 2 | Statistical query framework for planted problems |
| Diakonikolas, Kane & Stewart (2017) | *Proc. 58th IEEE FOCS*, pp. 73--84 | Proceedings metadata verified in Round 2 | High-dimensional Gaussian SQ lower bounds |
| Brennan, Bresler, Hopkins, Li & Schramm (2021) | *Proc. COLT* (PMLR vol. 134, p. 774 / arXiv:2009.06107) | PMLR & arXiv metadata verified in Round 2 | Almost-equivalence of SQ and low-degree tests for sparse PCA |
| Kane (2011) | *Comput. Complexity*, vol. 20, no. 2, pp. 389--412 | Journal / DOI `10.1007/s00037-011-0012-6` verified in Round 2 | Gaussian surface area & rotation root-counting for degree-$d$ PTFs |
| Laurent & Massart (2000) | *Ann. Statist.*, vol. 28, no. 5, pp. 1302--1338 | Lemma 1 exact upper/lower chi-square tail statement verified in Round 2 | Lemma 1 chi-square upper and lower tail inequalities |
| Tsybakov (2009) | *Introduction to Nonparametric Estimation*, Springer, New York | Indexed metadata verified via web search | Lemma 2.5 Pinsker's inequality |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Drafting & Self-Audit Pass 1)
- **Mathematical correctness:** Verified every proof step and boundary case:
  1. Theorem 1: checked $\deg f = 0$ and $L = 0$ degenerate cases, root reflection for both $|\zeta_\ell| \ge 1$ and $0 < |\zeta_\ell| < 1$, exact identity $\operatorname{Re}(w/(v+w)) - 1/2 = (|w|^2 - v^2)/(2|v+w|^2)$ on $\operatorname{Re} w \ge 0$, harmonic mean value + Fatou, singular-value 4th-moment bound $\mathbb{E}[W^4 \mid Z] \le 9\|J\|_F^4$, Paley--Zygmund + exact Gaussian tail at $(0.45, 2.5)$ giving $190.755\ldots < 191$.
  2. Lemma 1: proved explicit $W_{\mathrm{dyad}} = 2/(1 - 2^{-1/4}) < 12.58$, $C_2 = 4 \cdot 2^{1/4} < 4.76$, and $C_1 = 764\,W_{\mathrm{dyad}} < 9604$ valid for all $A > 0$ and $D \ge 1$.
  3. Lemma 2 (Appendix A): verified $(k-r)^2/(p-r) \le k^2/p$ for all $0 \le r \le k-1$ under $k < \sqrt{p}$, exact Hypergeometric MGF $\mathbb{E}[e^{AT}] \le e$, and explicit constant $C_b = 4 \cdot 6^{1/4} e^{-3/4} < 2.96 < 3$.
  4. Lemma 3 & Appendix B: verified $D_U = 0$ and $r = 1$ edge cases, adapted-ONB Leibniz bound $\sum_\beta \|\iota_{f_\beta}(W)\|^2 \le j\|W\|^2$, explicit $e\sqrt{j}(j+1) \le 6^j$ induction, and non-asymptotic $\mathbb{E}[\min(1, \alpha^2 K^2)] \le (1 + 2C_1)\alpha$ valid for all $\alpha > 0$.
  5. Lemma 4 & Appendix C: verified exact $c = \operatorname{erf}(1/\sqrt{2}) - \sqrt{2/\pi} e^{-1/2} \in [0.198748, 0.198749]$, denominator-clearing degrees ($2D, 6D, 4D+2, 4D+1$), zero-counting ($|\mathcal{Z}| \le 38D$, $N_{\mathrm{arc}} \le 39D$), explicit circular IBP bound $156/(\pi c) < 250$, and $\varepsilon \downarrow 0$ lower semicontinuity of TV under weak convergence.
  6. Theorem 2 & Corollary 1: verified Gram--Schmidt orthogonalization invariant, null-to-planted KL chain rule $\le q\lambda/(2p)$, untouched prior under $P_0^{\mathrm{pre}}$, and automatic validity of $\lambda/p \le M^3$ throughout $1/2 - \alpha\beta < \gamma < (1 - \alpha\beta)/2$ for every $\beta > 0$.
  7. Proposition 1: verified exact Laurent--Massart Type-I and Type-II non-asymptotic bounds and both $\gamma \ge 0$ and $\gamma < 0$ regimes.
- **Novelty & literature check:** Verified exact bibliographic metadata for all 19 entries in `references.bib` via web search; all 19 entries are cited in `main.tex` (zero uncited entries, zero withdrawn preprints).
- **Standalone & Agentic T-IT formatting check:** Confirmed zero codebase/catalog leakage, 1-paragraph abstract within 150--250 words with no displayed math or refs/citations, `IEEEkeywords`, `\hypersetup`, clean `\markboth`, `\thispagestyle{plain}`, required `\thanks` metadata, verbatim Alphabet Inc. employer disclaimer in `\section*{Acknowledgment}`, and spotless `tectonic` compilation.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Audit)
- **Line-by-line mathematical audit and defects caught & fixed:**
  1. **Arithmetic typo in Theorem 1(2) (fixed):** The display for $\frac{2\tau}{\theta\, p(\theta, \tau)}$ at $(\theta, \tau) = (0.45, 2.5)$ erroneously wrote `50/9` (which is $\tau/\theta$) instead of `100/9` ($2\tau/\theta = 5/0.45 = 100/9$, yielding $190.755138\ldots < 190.76 < 191$). Fixed to `100/9`. Also verified Theorem 1(1) root reflection when $h$ has roots on $|z| = 1$ or $\deg P < 2D$ ($L \le 2D$, $\operatorname{Re} H > 0$ on $\mathbb{D}$, finite pole set $E_h$ of measure zero, holomorphic boundary extension on $[0, 2\pi) \setminus E_h$, and exact identity $\operatorname{Re}(w/(v+w)) - 1/2 = (|w|^2 - v^2)/(2|v+w|^2)$).
  2. **Missing explicit $\alpha\beta < 1$ hypothesis in Corollary 1 (fixed):** Pass 1 wrote `$1/2 - \alpha\beta < \gamma < (1 - \alpha\beta)/2$ (so $0 < \alpha\beta < 1$)`, which is mathematically false when $\gamma < 0$ (e.g., $\beta = 3, \alpha = 0.4, \gamma = -0.4$ satisfies the $\gamma$-interval with $\alpha\beta = 1.2 > 1$), and when $\alpha\beta \ge 1$ the proof's bound $M^{-1} \ll n^{1/4}(\ln n)^{3/4} \le n$ fails (indeed $M^{-1}$ can exceed $n$ if $\alpha\beta \ge 4$). Promoted $\alpha\beta < 1$ to an explicit hypothesis of Corollary 1, proved explicitly that $(\alpha\beta + \gamma - 1/2)/2 < \alpha\beta/4 < 1/4$ guarantees $M^{-1} \ll n^{1/4}(\ln n)^{3/4} \ll n$ and hence $D \le n$ eventually, and added $0 < \alpha\beta < 1$ to the corresponding Section I summary bullet for Proposition 1.
  3. **Outward-rounding violation in Table III & truncated-ellipsis inaccuracy in Table II (fixed):** Independent Python recomputation caught that Table II listed `249.8457\ldots` for $156/(\pi c) = 249.8456914\ldots < 249.8457$ (fixed to `249.84569\ldots`), and Table III rounded the theoretical upper bounds $2D/(u+D)$ *downward* (`0.5714`, `0.3333`, `0.1481`, `0.4615`) instead of outward-upward per §1.5(1) (fixed to exact rational fractions paired with outward-upward 4-decimal bounds: $4/7 \le 0.5715$, $1/3 \le 0.3334$, $4/27 \le 0.1482$, $3/4 = 0.7500$, $6/13 \le 0.4616$, $3/14 \le 0.2143$, and 5-decimal consistent empirical tails). Also tightened Remark 1's optimal Markov constant from `589.5` to `589.4` (exact $589.4338\ldots$).
  4. **Strict inequality nit in Lemma 1 (fixed):** Replaced `< 2\sqrt{S_L}` with `\le 2\sqrt{S_L}` to handle the zero case $S_L = 0$ cleanly.
  5. **Self-contained hypothesis binding in Lemma 4 (fixed):** Explicitly added `In the setting of Lemma~\ref{lem:moving-span} (with $1 \le r \le D$)` to Lemma 4's statement so $F_\varepsilon, P_{z+ts}, G, D, M$ are bound inside the lemma statement.
  6. **Full-rank linear-prefix edge case $d = 0$ in Theorem 2 Step 2 (fixed):** Added an explicit guard for $\mathcal{U}_q = \R^{n \times p}$ ($d = 0$), where $X = x_\parallel$ is fixed by $T_q$ so $K_0 = K_1$ and the residual TV is $0$.
  7. **Unambiguous "sum of degrees at most $D$" wording & abstract/Theorem 2 alignment (fixed):** Aligned the abstract from `$1 \le D \le n$` to `$0 \le D \le n$` (matching Theorem 2) and replaced "of total degree at most $D$" with "with sum of degrees at most $D$" in the abstract, Section I, Table I, Section VII, and `README.md` to prevent misreading as a per-polynomial degree bound.
- **Verified without flaw:** Lemma 2 & Appendix A (confirmed $D \le n$ suffices without needing $D \le p - 1$, verified $\mathbb{E}[(g^\top g')^{2j}] \le (6nj)^j$, exact Hypergeometric MGF $\mathbb{E}[e^{AT}] \le e$, and exact $C_b = 4 \cdot 6^{1/4} e^{-3/4} = 2.957174\ldots < 3$), Lemma 3 & Appendix B (adapted-ONB Leibniz contraction $\sum_\beta \|\iota_{f_\beta}(W)\|^2 \le j\|W\|^2$, $e\sqrt{j}(j+1) \le 6^j$, unconditional $\Pr(G_2^c \mid \widetilde{Z}) \le \min(1, \alpha^2 K^2)$ for all $DM > 0$), Lemma 4 & Appendix C (trigonometric degrees $2D_U, 6D_U, 4D_U+2, 4D_U+1$, $|\mathcal{Z}| \le 38D$, $N_{\mathrm{arc}} \le 39D$, arc variation $\le 8M$, $156/(\pi c) < 250$), Theorem 2 Step 2 (Gram--Schmidt invariant, null-to-planted KL direction $\DKL(P_0^{\mathrm{pre}} \| P_1^{\mathrm{pre}}) \le q\lambda/(2p)$, untouched latent prior on $\mathcal{U}_q^\perp$), and Proposition 1 (Laurent--Massart Lemma 1 Type-I and Type-II bounds).
- **Independent numerical & literature audit:** Re-ran `attempts/sparse-pca-computational-gap/code/verify_sparse_pca_audit.py` and an independent Python script verifying every explicit constant and Table II/III entry; spot-checked 13 primary references via web search (all 19 BibTeX entries cited, 0 uncited, 0 withdrawn, 0 metadata errors); confirmed 0 leakage and spotless `tectonic` compilation (0 errors, 0 warnings, 0 overfull hboxes).
- **Editorial disposition:** Remains `major-update` strictly pending Lean 4 formalization (§1.6 gate).

## Known Limitations / Fatal Weaknesses (if any)

- **Lean 4 formalization pending (§1.6 gate):** The ledger records the verified claims and the remaining analytic and operational proofs required for promotion.
- **Suboptimal degree exponent relative to LDLR:** Degree ceiling $D = o((m A^3)^{1/4})$ vs.\ $D = o(\min\{k, m\})$ for LDLR; linear query budget $q = o(p/\lambda)$ vs.\ $np$ full matrix reads.

## Concrete Next Steps

1. Formalize Theorem 1, Lemma 1, Lemmas 2--4, Theorem 2, Corollary 1, and Proposition 1 in Lean 4 under `lean/InfoTheory/PaperProofs/` (passing `lake build`, `leanchecker`, and standard-axiom checks).
2. Update the Paper-to-Lean Verification Map, `\thanks`, Section VI Remark, and `\section*{Acknowledgment}` in `main.tex` to reflect the verified Lean 4 scope.
3. Run coordinator verification (`lake build`, `leanchecker`, `stamp_paper_dates.py`, `check_papers.py`) before promotion to `t-it-ready`.
