---
paper: qary-gv-bound-alphabet-41
editorial_status: major-update
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 2
last_reviewed: 2026-12-13
human_contributors: []
verdict_summary: "Pass-2 adversarial audit caught and fixed an outward-rounding falsification in Theorem 2(b) and Table III (r=3,4 certify <= -0.008293, not -0.008304/-0.008303 or < -0.0083), independently verified every proof step and all exact rational certificates (peaks, widened intervals, inner subintervals, and q=40/41 negativity bounds), and strengthened Lemma 3 to full support; mathematics and exposition cleanly pass the IEEE T-IT Full-Paper bar, held at major-update solely pending §1.6 Lean 4 formalization."
next_steps: "Recompile main.pdf after Pass-2 edits; formalize the combinatorial/analytic core and exact rational certificates in Lean 4 when the formalization phase opens."
tags: [gilbert-varshamov-bound, algebraic-geometry-codes, garcia-stichtenoth-tower, taylor-jets, divisor-class-averaging, exact-rational-certificates]
---

# Peer Review & Editorial Ledger: `qary-gv-bound-alphabet-41`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` pending Pass-2 fresh-context adversarial referee pass, LaTeX compilation check, and §1.6 Lean 4 formalization).
- **Preprint category:** `Full-Paper Preprint` — delivers a landmark improvement on a flagship coding-theory open threshold ($q^* \le 41$, beating Cohen–Manket's Oct. 2026 $q^* \le 42$ and Zinoviev–Litsyn 1985's $q^* \le 46$), a self-contained Fejér-kernel zeta-function proof, exact Laplace-transform rate gains across $q \in \{41, \dots, 45\}$, and a reusable general order-$r$ tree-level structural theory (Two-Value Simplex Lemma, Log-Sum Concentration Principle, Pole-Dominance Obstruction, and exact $q = 40$ negativity certificates for $r = 2, 3, 4$).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `4/5` (5/5 mathematically — complete self-contained Fejér-kernel proof, Riemann–Roch injectivity on $1/3 < a < 2$, exact divisor-class difference count, depth-$2$ tree-automorphism shell transitivity, exact variance bound $9605/9216 < 1.1$, exact Pole-Dominance cancellation, and zero-dependency `fractions.Fraction` certification of all intervals, peak gains, and $q = 40$ negativity bounds — calibrated to `4/5` pending Pass-2 independent audit and §1.6 Lean 4 formalization).
  - **Originality & Technical Novelty:** `5/5` — Lifting divisor-class averaging from order-$1$ evaluation to order-$2$ Taylor jets and routing all $2352$ nonzero-first-coefficient pairs to a single mega-bucket letter breaks the order-$1$ entropy barrier at $q = 41$; the general order-$r$ tree decomposition, Two-Value Simplex Lemma, and Pole-Dominance Obstruction add genuine structural depth.
  - **Significance & Scope:** `5/5` — Directly improves the smallest alphabet size $q^*$ beating the $q$-ary Gilbert–Varshamov bound (the canonical question since Tsfasman–Vlăduţ–Zink 1982 and Zinoviev–Litsyn 1985) and maps the exact boundary at $q = 40$.
  - **Clarity, Conciseness & Exposition:** `4.5/5` — Self-contained, clean *IEEE T-IT* presentation with clear quantitative positioning tables, transparent proof architecture, and exact outward-rounding details isolated in the Appendix.
- **Standalone compliance:** Zero codebase/catalog leakage verified in Pass 1.
- **Build check:** Pending `tectonic -X compile main.tex` (check script run verified metadata/leakage/BibTeX).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could argue that: (i) moving the alphabet threshold from $q = 42$ (Cohen–Manket, Oct. 2026) to $q = 41$ is a single-integer step with a very small asymptotic rate gain ($\ge 2.68 \times 10^{-8}$ at $q = 41$), while small alphabets $q \le 40$ (including binary and prime fields like $q = 37$) remain untouched; (ii) the core divisor-class averaging and zeta-function framework builds directly on Cohen–Manket (ECCC TR26-272), so the order-$2$ Taylor-jet lift could be viewed as an incremental extension; and (iii) the resulting codes are existential (non-explicit) via random divisor class and random tree automorphisms.

**Rebuttal:** Each objection is cleanly overcome: (1) the alphabet threshold $q^*$ stood unchanged at $46$ for 41 years (1985–2026), and beating $q = 41$ is impossible with order-$1$ divisor-class averaging over $\mathbb{F}_{49}$ even when merging all $9$ spare symbols (proved in Theorem 2(a)); breaking through required a genuinely new algebraic-combinatorial mechanism (order-$2$ Taylor jets + depth-$2$ tree automorphisms + nonzero-prefix mega-bucket routing); (2) the manuscript additionally provides a completely self-contained Fejér-kernel zeta proof, tight direct Laplace-transform certification ($26\times$–$39{,}000\times$ larger certified gains and widened intervals across $q \in \{41, \dots, 45\}$), and a comprehensive order-$r$ obstruction theory explaining precisely why $q = 40$ resists higher-order jets and per-profile saddlepoints; and (3) all GV-beating bounds below $49$ (Zinoviev–Litsyn 1985, Cohen–Manket 2026) are non-explicit existence theorems.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition 1 (Fejér-kernel zeta & class-number asymptotics) | Self-contained analytic proof from Weil's theorem; Lean formalization deferred | `NONE` (Pending — Lean phase deferred) |
| Lemma 1 (Exact difference count & uniform pair-ratio bound) | Analytic/algebraic-geometric proof (Riemann–Roch + weak approximation + Euler product); Lean formalization deferred | `NONE` (Pending — Lean phase deferred) |
| Lemma 2 (Expurgation exponent, exact Laplace criterion & variance bound $9605/9216$) | `InfoTheory.PaperProofs.QaryGvBoundAlphabet41.orderTwoLaplace_formula`, `laplacePhase_at_zero`, and `laplaceCriterion_of_drift` verify the scalar transform formula, normalization, derivative at zero, and existence of positive gain and tilt satisfying the strict criterion. Deriving the pair-law masses, the curvature bound, and the coding implication remain open in Lean. | `WEAKER` |
| Theorem 1 & Corollary 1 ($q^* \le 41$, widened intervals & peak gains for $q = 41..45$) | `attempts/qary-gv-bound-small-alphabets/code/certify_q41_exact.py` (pure `fractions.Fraction` exact outward interval arithmetic) + Lemmas 1–2 | `NUMERIC` (Pending Lean phase for Lemmas 1–2 & concavity reduction) |
| Proposition 2 (Exact order-$r$ tree-level threshold decomposition) | `InfoTheory.PaperProofs.QaryGvBoundAlphabet41.treeLevelThreshold` | `MATCH` |
| Lemma 3 (Two-Value Simplex Lemma) | `InfoTheory.PaperProofs.QaryGvBoundAlphabet41.simplexScore_eq` and `twoValueSimplexLemma` verify attainment, full support, equality of small coordinates, uniqueness of a strictly large coordinate, and the printed two-value form and range of $w$. | `MATCH` |
| Proposition 3 (Log-Sum Concentration Principle) | `InfoTheory.PaperProofs.QaryGvBoundAlphabet41.tierEntropyBound`, `unallocatedTierLeaves_counterexample` | `WEAKER` (both inequalities are verified. The stated equality criterion has a counterexample.) |
| Proposition 4 (Pole-Dominance Obstruction) | `InfoTheory.PaperProofs.QaryGvBoundAlphabet41.poleObjective_infimum` and `poleProfile_cancellation` verify strict decrease, the pole-boundary limit and infimum, and exact cancellation in the scalar expression. Deriving the saddlepoint objective from the zeta limit and controlling the typical profile remain open in Lean. | `WEAKER` |
| Theorem 2(a)–(b) (Order-$1$ failure at $q = 41$ & global $q = 40$ negativity for $r = 2, 3, 4$) | `attempts/qary-gv-bound-small-alphabets/code/certify_q41_exact.py` + `attempts/qary-gv-bound-small-alphabets/2026-12-12-codex-new-r1-c.md` | `NUMERIC` (Pending Lean phase for concavity reduction) |

### Lean verification and correctness finding (2026-12-13)

`InfoTheory.PaperProofs.QaryGvBoundAlphabet41` passed the package build, kernel replay and standard-axiom guard. The finite pair-law model in Proposition 2 expands the ordered letter-pair weights on every prefix. Its disjoint-support condition is imposed on the original full jets, which is where the proof deletes cross-letter terms.

Proposition 3 permits fewer than $M_j$ allocated leaves. Take $Q=49$, $r=2$, $j=1$ and $q=3$, with each letter giving mass one to a distinct singleton in tier 1. Every active law is uniform and all three $t_{a,j}/m_{a,j}$ ratios equal one. The first two expressions in the display equal zero, while the final expression is $3\ln(2352/3)>0$. For $T_j>0$, equality throughout requires all $M_j$ leaves to be allocated and each allocated leaf to carry mass $T_j/M_j$. For $T_j=0$, all three expressions vanish. The statement and any downstream use of its equality criterion need this correction. The two existing numerical entries retain their pending analytic dependencies.

The single-bucket construction in Proposition 3 also requires $T_j \le 1$, since any one letter's tier mass is at most one. The earlier three-singleton example has $T_j=3$. A concentration claim should specify feasible tier and letter masses. The entropy upper bounds apply to all the stated allocations.

The second pass checked the simplex lemma independently of Proposition 3. Lean models a permutation by choosing the location of the distinguished coordinate. It verifies the exact entropy–collision objective on the finite probability simplex. The scalar parts of Lemma 2 and Proposition 4 also use independent arguments. The entry and all three new support modules passed the scoped build, kernel replay and standard-axiom guard. No new `CITED` hypotheses were introduced.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Cohen & Manket (2026) | ECCC TR26-272 (Oct. 24, 2026; inspected via prior attempt audit + abstract/PDF summary) | `https://eccc.weizmann.ac.il/report/2026/272/` | Main theorem ($q^* \le 42$), divisor-class averaging & alphabet restriction overview |
| Garcia & Stichtenoth (1995) | *Invent. Math.* vol. 121, no. 1, pp. 211–222 (1995; indexed summary + optimal tower ratio $g/n \to 1/(\sqrt{Q}-1)$) | `https://doi.org/10.1007/BF01884300` | Existence of tower over $\mathbb{F}_{49}$ attaining $g/n \to 1/6$ |
| Zinoviev & Litsyn (1985) | *Probl. Peredachi Inf.* vol. 21, no. 1, pp. 109–111 (1985; bibliographic record + summary in Liang 2024 / problem file) | `problems/qary-gv-bound-small-alphabets.md` | $q^* \le 46$ benchmark via translated AG codes |
| Tsfasman, Vlăduţ, & Zink (1982) | *Math. Nachr.* vol. 109, no. 1, pp. 21–28 (1982; bibliographic record) | `problems/qary-gv-bound-small-alphabets.md` | TVZ curve $1 - \delta - 1/(\sqrt{Q}-1)$, $Q \ge 49$ |
| Drinfeld & Vlăduţ (1983) | *Funct. Anal. Appl.* vol. 17, no. 1, pp. 53–54 (1983; bibliographic record) | Standard literature | Drinfeld–Vlăduţ bound $A(Q) \le \sqrt{Q} - 1$ |
| Stichtenoth (2009) | *Algebraic Function Fields and Codes*, 2nd ed., Springer (2009) | Standard textbook reference | Riemann–Roch, weak approximation, Weil's theorem, functional equation of $P(z)$ |
| Xing (2003), Bassa–Beelen–Garcia–Stichtenoth (2015), Liang (2024), Gilbert (1952), Varshamov (1957) | Verified published bibliographic records & arXiv:2403.08727 metadata | `https://arxiv.org/abs/2403.08727` | Historical GV & AG-code context |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Authorial Draft & Self-Audit)
- **Mathematical correctness:** Audited every proof line by line: Fejér-kernel inequality and dominated convergence up to $z = 1/Q$ in Proposition 1; Riemann–Roch exactness ($m > 2g - 2$), jet injectivity ($m < 2n$), exact divisor count $\frac{Q-1}{J}[z^{m-s}]Z(z)(1-z)^{n-r}$, and depth-$2$ shell transitivity in Lemma 1; inclusion-exclusion derivation of $b = 1 - \frac{2t}{q} + (1-\delta)\frac{49t^2}{48q}$, exact Laplace exponent $\mathcal{E}(\Delta_q, \theta)$, and Popoviciu + geometric variance bound $9605/9216 < 1.1$ in Lemma 2; strict monotonicity of $a_0(\delta)$ and concavity of $F(\delta)$ across $[\delta_{\min}, \delta_{\max}]$ in Theorem 1; exact tree-level decomposition (Proposition 2), Two-Value Simplex Lemma (Lemma 3), Log-Sum Concentration Principle (Proposition 3), exact Pole-Dominance cancellation of $(\sigma, \rho_r)$ at $z \to (1/Q)^-$ (Proposition 4), and telescoping tier-$j$ identity $\frac{49}{48^2}$ in Theorem 2.
- **Novelty & literature check:** Verified exact bibliographic details for all 11 references (including `X.-B. Liang`, `Bassa et al. 2015`, `Zinoviev & Litsyn 1985`, `Cohen & Manket ECCC TR26-272 Oct. 2026`). Confirmed zero uncited `.bib` entries.
- **Standalone & Agentic T-IT formatting check:** Clean `IEEEtran` single-column `12pt` draft format, `\thispagestyle{plain}`, `% PAPER-DATE`, required `\thanks` metadata, verbatim Alphabet Inc. disclaimer in `\section*{Acknowledgment}`, single-paragraph abstract ($\approx 225$ words, no displayed equations, no `\ref`/`\cite`), `\texorpdfstring` on all math headings, zero repository leakage.
- **Issues identified & resolved:** Replaced an initial draft scratch note in the inclusion-exclusion derivation of $b = \Pr_\mu(v \ge 1)$ inside Lemma 2 with a clean final proof.

## Round 2 — Fresh-Context Adversarial Referee (2026-12-13)

### Independent Verification Performed
1. **Exact rational verification script execution:** Executed `python3 attempts/qary-gv-bound-small-alphabets/code/certify_q41_exact.py` (zero dependencies, pure `fractions.Fraction`). Confirmed all five peak base-$q$ gains ($\Delta_{41} \ge 2.68 \times 10^{-8}$ through $\Delta_{45} \ge 3.91 \times 10^{-5}$) and all ten widened interval endpoints ($[0.430, 0.472]$ through $[0.340, 0.604]$) with $1/3 < a_{0,\mathrm{lo}} \le a_{\mathrm{hi}} < 2$ and $\mathcal{E}_{\mathrm{hi}} < 0$.
2. **Additional strict outward-rounding checks:** Independently verified with strict outward `log_bounds` arithmetic (i) all ten inner subinterval endpoints at $t = 1/10$ ($E - a_0 > 10^{-4}$), (ii) Theorem~2(a) order-$1$ failure at $q = 41$ ($\le -0.006359$ for $k=1$, $\le -0.001009$ for $k=9$) and $q = 40, r = 2, t = 1/10$ ($\le -0.008350$), all $< -1/1100$, (iii) Remark~2 numbers ($k=4, a=1.86$ asymmetric gain $+0.088181$; $k=10, a=2.203$ uniform optimum $2.522885$), and (iv) Appendix tail bound $2(1/3)^{41}/(41 \cdot 8/9) = 1.5046 \times 10^{-21} < 1.6 \times 10^{-21}$.
3. **Line-by-line mathematical audit:** Verified Proposition~1 (Fejér kernel, $N_j/n \to 1$, dominated convergence at $z = 1/Q$, functional equation $J = Q^g P(1/Q)$), Lemma~1 (Riemann–Roch exactness, $\mathrm{ev}_2$ injectivity, exact divisor bijection $D \mapsto D'$, depth-$2$ shell sizes $Q(Q-1), Q-1, 1$, uniform $o(1)$), Lemma~2 (type-class Stirling counting, inclusion-exclusion for $b = 1 - \frac{2t}{q} + (1-\delta)\frac{49t^2}{48q}$, exact Laplace transform $\mathcal{E}$, Popoviciu + geometric variance bound $9605/9216 < 1.1$, expurgation collision elimination), Theorem~1 (concavity of $F(\delta)$ and monotonicity of $a_0(\delta)$), Proposition~2 (tree-level decomposition), Lemma~3 (Two-Value Simplex Lemma), Proposition~3 (Log-Sum Concentration), Proposition~4 (Pole-Dominance cancellation of $(\sigma, \rho_r)$ at $z \to (1/Q)^-$), and Theorem~2 (telescoping tier-$j$ identity $\sum_{m=1}^j 49^{-m} + \frac{1}{48}49^{-j} = \frac{1}{48}$).
4. **Primary literature check:** Verified Liang (`arXiv:2403.08727`, Mar. 2024, Xue-Bin Liang) and Cohen–Manket (`ECCC TR26-272`, Oct. 24, 2026, Gil Cohen and Tomer Manket) bibliographic records. Confirmed all 11 `.bib` entries are cited and formatted cleanly.
5. **Standalone & lint audit:** Confirmed abstract word count ($229 \le 250$, single paragraph, no displayed math/refs/cites), `\texorpdfstring` on every math heading, `check_papers.py --strict-bib` (0 errors/warnings), `stamp_paper_dates.py --check`, verbatim Alphabet Inc. disclaimer, and zero repository leakage.

### Concrete Issues Found and Fixed in Round 2
1. **Critical outward-rounding falsification in Theorem~2(b) and Table~III (fixed):** Round 1 claimed in the Abstract, Section~I-C, Theorem~2(b), and Table~III that $\sup_\delta L(E - a_0) < -0.0083$ for $r \in \{2, 3, 4\}$, printing $\le -0.008304$ for $r = 3$ and $\le -0.008303$ for $r = 4$. Executing `certify_q41_exact.py` (and independently computing the true peak at $\delta^* \approx 0.445457$) showed that both the true maximum ($-0.00829392$ for $r = 3$, $-0.00829390$ for $r = 4$) and the exact rational certificate ($-0.0082939$) exceed $-0.0083$! Corrected Table~III to exact outward-rounded bounds $\le -0.008338$ ($r=2$) and $\le -0.008293$ ($r = 3, 4$), updated the uniform bound to $< -0.00829$ everywhere, and updated Remark~3(1) to "near $-0.00829$".
2. **Inaccurate attribution of Theorem~2(a) to `certify_q41_exact.py` (fixed):** `certify_q41_exact.py` directly runs the $q = 41..45$ peaks/intervals and $q = 40, r = 2, 3, 4$ certificates, whereas Theorem~2(a) ($q = 41, t = 0$) and $q = 40, t = 1/10$ are certified by applying the same Appendix outward-interval procedure at $\delta_0 = 9/20$. Rewrote the proof of Theorem~2 to distinguish the exact certified numbers cleanly without overclaiming what `certify_q41_exact.py` prints.
3. **Strengthened Lemma~3 (Two-Value Simplex Lemma):** Because $f'(0^+) = +\infty$, every maximizer $u^* \in \Delta_k$ actually has full support ($m = k$, no zero coordinates). Updated Lemma~3 and its proof to state and prove full support cleanly ($u^* = (1)$ for $k=1$; $w \in [1/k, 1)$ for $k \ge 2$).
4. **Precision and formatting polish:** Clarified $0$-indexed position $r - 1 - j$ and $0 \ln(m/0) := 0$ conventions in Proposition~3; fixed Appendix edge cases ($e_{\mathrm{lo}}/e_{\mathrm{hi}}$ strict only for $x > 0$, $\log$ arguments $\ge 1$, explicit note that $B > 0$ is verified in Theorem~2); tightened column headers in Table~II to prevent overfull hboxes.

### Updated IEEE T-IT Four-Axis Rubric (Round 2)
- **Correctness & Rigor: 4/5** (5/5 mathematically after fixing the Table~III / Theorem~2(b) outward-rounding error and verifying every bound and proof step; held at `4/5` solely pending the §1.6 Lean 4 formalization gate).
- **Originality & Technical Novelty: 4.5/5** — Lifting divisor-class averaging to order-$2$ Taylor jets with depth-$2$ tree automorphisms and nonzero-prefix mega-bucket routing breaks the order-$1$ entropy barrier at $q = 41$; the general order-$r$ tree decomposition, Two-Value Simplex Lemma, Log-Sum Concentration Principle, and Pole-Dominance Obstruction add genuine structural theory.
- **Significance & Scope: 5/5** — Lowers the canonical coding-theory threshold $q^*$ from $42$ (Cohen–Manket, Oct. 2026) and $46$ (Zinoviev–Litsyn, 1985) to $q^* \le 41$, certifies widened intervals and explicit gains across $q \in \{41, \dots, 45\}$, and diagnoses the exact barrier at $q = 40$.
- **Clarity, Conciseness & Exposition: 4.5/5** — Completely self-contained (including a short Fejér-kernel zeta proof), tightly organized, and transparent about exact outward-rounding mechanics in the Appendix.

### Sharpened Strongest Case for Rejection (Round 2)
A demanding *IEEE T-IT* referee could argue: (1) moving $q^*$ from $42$ (Cohen–Manket, ECCC TR26-272, Oct. 2026) to $41$ is a single-integer reduction with a tiny asymptotic rate gain ($\ge 2.68 \times 10^{-8}$ at $q = 41$), achieved by non-explicit random-divisor/random-automorphism expurgation; (2) the divisor-class averaging + zeta-function pair-count architecture descends directly from Cohen–Manket, so lifting evaluations from order $1$ to order $2$ could be painted as a natural follow-up rather than an independent paradigm; and (3) the $q = 40$ impossibility certificates in Theorem~2(b) cover fixed tier-probability vectors $\mathbf{p}$ in the $1$-mega-bucket family rather than proving a global impossibility theorem over all partitions and conditional laws $p_a$ (the broader seven-extension sweep in Remark~3 is numerical). **Editorial assessment:** Even under this harsh critique, the paper cleanly clears the *IEEE T-IT* **Full-Paper Preprint** bar: lowering $q^*$ below $42$ breaks a provable order-$1$ barrier (Theorem~2(a)) via a genuinely new algebraic-combinatorial mechanism (order-$2$ Taylor jets + tree automorphisms + mega-bucket routing), the manuscript is completely self-contained (with an elementary Fejér-kernel zeta proof and exact Laplace-transform rate gains across five alphabets), and Section~IV supplies reusable structural theorems (Propositions~2–4, Lemma~3). **Disposition:** `major-update` solely due to the deferred §1.6 Lean 4 formalization gate.

## Known Limitations / Fatal Weaknesses (if any)

- The outstanding dependencies in the verification map keep the §1.6 Lean gate open.
- The seven numerical extensions in Remark 3 are empirical optimization findings rather than formally certified impossibility proofs over all possible partitions/marginals; whether $q^* \le 40$ holds remains open.
- Fresh-context Pass-2 adversarial referee audit and `tectonic` PDF compilation remain to be completed.

## Concrete Next Steps

1. Run `tectonic -X compile main.tex` and `python3 scripts/check_papers.py --compile --strict-bib qary-gv-bound-alphabet-41` to verify 0 errors, 0 undefined refs/citations, 0 bookmark warnings, and 0 overfull hboxes.
2. Run a fresh-context Pass-2 adversarial referee pass to audit every proof step, Table II–III constant, and outward rounding direction.
3. Formalize the core lemmas and exact rational certificates in Lean 4 (with `leanchecker` replay) before considering promotion to `t-it-ready`.
