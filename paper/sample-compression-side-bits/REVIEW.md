---
paper: sample-compression-side-bits
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: statistical-info-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Passed Pass 2 independent fresh-context adversarial referee audit after fixing a U = empty decoder-collision bug in Theorem 2, an outward-rounding error at x* in Table II, a domain/reference slip in Proposition 2(b), and primary-source inaccuracies in Table I and references.bib; held at major-update strictly pending Lean 4 kernel formalization."
next_steps: "Formalize Lemmas 1--2, Propositions 1--3, and Theorems 1--3 in Lean 4 under InfoTheory.PaperProofs (with standard-axiom guards and leanchecker replay), update the Paper-to-Lean map and verification remarks, and run coordinator validation before promoting to t-it-ready."
tags: [sample-compression, vc-dimension, side-information, hall-marriage-theorem, kl-projection, csiszar-pythagorean]
---

# Peer Review & Editorial Ledger: `sample-compression-side-bits`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — Pass 2 independent adversarial audit completed with all mathematical, rounding, and bibliographic defects fixed; held strictly pending Lean 4 formalization gate per §1.6)
- **Preprint category:** `Full-Paper Preprint` — synthesizes three cohesive, general analytical advances on the Littlestone--Warmuth / Floyd--Warmuth sample compression conjecture: (i) a domain-independent black-box side-bit elimination theorem attaining the exact Hall-table / run-pairing Pareto frontier with matching converses, (ii) an unordered Csiszár KL-projection boosting architecture with exact binary-KL step progress that characterizes $k(\mathcal{C}) = O(d)$, and (iii) an explicit $\Omega(d/\delta)$ structural obstruction against small-error first-representative termination rules.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `4/5` (all proofs audited line by line in an independent fresh-context Pass 2 pass, every boundary case and decoder collision fixed, and all 84 cells of Tables II--III verified to 60 decimal digits for exact outward rounding; held below `5/5` strictly because Lean 4 kernel verification per §1.6 is pending)
  - **Originality & Technical Novelty:** `4/5` (the $T$-free run-pairing decoupling + non-alternating Hall code + Chernoff-tilt frontier, exact binary-KL unordered Csiszár boosting + subset-index coding, and the $\binom{[N]}{d}\cup\{\emptyset\}$ small-error obstruction are clean, reusable, and not present in prior published literature)
  - **Significance & Scope:** `4/5` (formally equates the linear sample compression conjecture with and without $O(d)$ side bits, transfers side-bit-assisted near-quadratic VC bounds to strict zero-side-bits schemes, characterizes $k(\mathcal{C})=O(d)$ via KL-bounded pools, and delineates a sharp barrier for small-error first-representative stopping rules)
  - **Clarity, Conciseness & Exposition:** `5/5` (crisp proof roadmaps, accurate quantitative Section I positioning table, self-contained baselines with no unexplained constants, clean Appendix separation of exact integer/calculus checks, zero codebase/catalog leakage)
- **Standalone compliance:** `Zero codebase/catalog leakage verified`
- **Build check:** `check_paper(Path("paper/sample-compression-side-bits"), do_compile=True)` & raw `tectonic -X compile main.tex` — `0 errors, 0 warnings, 0 undefined refs/citations, 0 bookmark warnings, 0 overfull hboxes`

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could argue three points against full-paper acceptance:
1. **The main Littlestone--Warmuth conjecture $k(d) = O(d)$ remains open.** Neither Theorem 1 nor Theorem 2 improves the asymptotic exponent in $d$ beyond the recent unrefereed $O(d^2 \log^2 d)$ bound of Cai et al. (arXiv:2611.25011); instead, Corollary 1(b) transfers that bound into the zero-side-bits model, while Theorem 2 reduces the linear conjecture to finding $(O(d), O(d), \Omega(1))$ KL-bounded pools.
2. **Improper reconstruction is essential in Theorem 1.** The run-boundary fallback decoder outputs an order-based step function that need not belong to $\mathcal{C}$, so Theorem 1 does not apply to *proper* sample compression schemes.
3. **Theorem 3 targets a specific ordering-dependent termination rule.** A different representative selection rule (or a constant-margin mixture, as noted in Remark 5) bypasses the $\binom{[N]}{d} \cup \{\emptyset\}$ obstruction.

**Why this objection is overcome (pending Lean 4):** Even without resolving $k(d) = O(d)$, the manuscript delivers three genuinely general, tightly coupled structural tools on a 40-year-old problem: (i) Theorem 1 is a completely general black-box reduction valid for *any* concept class and *any* $(k,b)$ scheme, with exact and asymptotically sharp constants ($2b$ at $k=0$, $2(1+\varepsilon)b + O_\varepsilon(k)$ as $b/k \to \infty$) backed by matching Hall-table volume and architecture-independent lower bounds; (ii) Theorem 2 + Proposition 3 provide a clean information-theoretic characterization of linear compression that removes $\Omega(d\log d)$ ordering bits via unordered Csiszár projection; and (iii) Theorem 3 sharply delineates why small-error first-representative termination cannot yield linear compression while constant-margin mixtures remain viable. The scope and cohesion comfortably merit a Full-Paper Preprint once the Lean 4 formalization gate is cleared.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1 (Existence of Non-Alternating Hall Tables) | `InfoTheory.PaperProofs.SampleCompressionSideBits.nonalternating_hall_tables` and `hallLoad_eq` | `MATCH` |
| Proposition 1 (Run-1-Omitted Run-Pairing Codec) | Pending Lean 4 (end-to-end codec tested in `verify_sample_compression_audit.py`) | `NONE` |
| Theorem 1 (Sharpened Zero-Side-Bits Conversion & Frontier) | Pending Lean 4 (finite load checks in `verify_sample_compression_audit.py`) | `NONE` |
| Corollary 1 (Linear Equivalence & Zero-Side-Bits Transfer) | Pending Lean 4 (Part (b) explicitly conditioned on unrefereed preprint Cai et al., 2026) | `NONE` |
| Proposition 2 (Hall-Table Volume Frontier & Lower Bound) | `InfoTheory.PaperProofs.SampleCompressionSideBits.hall_table_finite_volume`, `cube_pure_side_bits`, and `cube_zero_side_bits_count` prove the finite volume bound, its pure-side implication, and the Boolean-cube construction and counting inequality. The entropy frontier and the $\theta^* b$ lower bound remain open in Lean. | `WEAKER` |
| Lemma 2 (Support Containment & Exact Binary-KL Progress) | Pending Lean 4 (SLSQP numerical check in `verify_sample_compression_audit.py`) | `NONE` |
| Theorem 2 (Unordered KL-Projection Compression) | Pending Lean 4 | `NONE` |
| Proposition 3 (Converse Characterization of Linear Compression) | Pending Lean 4 | `NONE` |
| Theorem 3 (First-Representative Termination Obstruction) | `InfoTheory.PaperProofs.SampleCompressionSideBits.first_representative_termination_obstruction` | `MATCH` |
| Tables II & III (Outward-Rounded Pareto & Binary-KL Tables) | 60-digit Decimal Python certification (outward rounding verified on all 84 cells after Pass 2 fix at $\rho(x^*) \le 0.6470$) | `NUMERIC` |

### Lean verification pass

- Lemma 1 proves the matching for the actual labels and retained positions on each table input. The normalized load is algebraically equal to the displayed load on the stated domain.
- In Theorem 3, Mathlib's VC dimension is evaluated on the positive supports of the binary concepts. The proof constructs the decoder on the labeled samples, bounds the mass of the first representatives under every law satisfying the pointwise error cap, and proves the termination threshold with the stated floor and constants.
- For Proposition 2, the proved finite wording is that an injective Hall table obeys the volume inequality and, at $k=0$ and $b>0$, needs $n\ge b+1$. The full Boolean cube has a $(0,b)$ scheme, and any $(k',0)$ scheme satisfies $2^b\le\sum_{i=0}^{k'}\binom{b}{i}2^i$. The asymptotic Hall frontier and the entropy step from the cube count to the numerical slope are outside this tranche.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Littlestone & Warmuth (1986) | Bibliographic metadata & standard formulation via public abstracts/indexes | UC Santa Cruz Tech. Rep. (1986) | Definition of sample compression & conjecture statement |
| Floyd & Warmuth (1995) | Bibliographic metadata (*Mach. Learn.*, vol. 21, no. 3, pp. 269--304) | Public index / publisher metadata | $O(d\log m)$ boosting bound, maximum-class $O(d)$ bound, sample compression conjecture |
| Warmuth (2003) | Bibliographic metadata (COLT 2003, LNCS 2777, pp. 743--744) | Springer / PMLR metadata | Open problem $k(d) = d$ |
| Kuzmin & Warmuth (2007) | Bibliographic metadata (*J. Mach. Learn. Res.*, vol. 8, no. 70, pp. 2047--2081) | JMLR open-access metadata (Pass 2 verified) | Unlabeled size-$d$ schemes for maximum classes |
| Moran & Warmuth (2016) | Bibliographic metadata (ALT 2016, LNCS 9925, pp. 34--49) | DBLP / Springer metadata (Pass 2 verified) | Labeled size-$d$ compression for extremal/ample classes |
| Moran & Yehudayoff (2016) | Bibliographic metadata (*J. ACM*, vol. 63, no. 3, Art. 21, pp. 21:1--21:10) | Open-access metadata / arXiv:1503.06960 summary (Pass 2 verified & corrected from `1--21` and `O(2^d)` to `21:1--21:10` and `2^{O(d)}`) | $k(d) = 2^{O(d)}$ minimax / $\varepsilon$-net bound |
| Bassily et al. (2018) | Bibliographic metadata (ALT 2018, PMLR vol. 83, pp. 25--55) | PMLR open-access metadata (Pass 2 verified) | Information-complexity connections to compression |
| Bousquet et al. (2020) | Bibliographic metadata (COLT 2020, PMLR vol. 125, pp. 582--609) | PMLR open-access metadata (Pass 2 verified) | Proper learning and dual Helly number |
| Pálvölgyi & Tardos (2020) | Bibliographic metadata (*Discrete Appl. Math.*, vol. 276, pp. 102--107) | Open-access metadata (Pass 2 verified) | Unlabeled compression exceeding VC dimension |
| Chalopin et al. (2022) | Bibliographic metadata (*J. Comput. Syst. Sci.*, vol. 127, pp. 1--28) | DBLP / arXiv:1812.02099 summary (Pass 2 verified & corrected Table I: refutes corner peeling for maximum/ample classes; constructs new unlabeled size-$d$ scheme for maximum classes via cubical geometry/USO) | Unlabeled compression for maximum classes; refutation of corner peeling |
| Cai et al. (2026) | arXiv v1 summary & bibliographic metadata (`arXiv:2611.25011`, Nov. 2026, unrefereed) | `https://arxiv.org/abs/2611.25011` (Pass 2 verified via web index; Theorem 1.1 & Lemma 3.1 checked in prior attempt log) | Theorem 1.1 ($O(d^2 \log^2 d)$ examples, $O(d \log^2 d)$ side bits) and Lemma 3.1 representative-pool termination alternative |
| Hall (1935) | Bibliographic metadata (*J. London Math. Soc.*, vol. s1-10, no. 1, pp. 26--30) | OUP metadata | Hall's marriage theorem |
| Csiszár (1975) | Bibliographic metadata (*Ann. Probab.*, vol. 3, no. 1, pp. 146--158) | Project Euclid metadata | $I$-projection Pythagorean inequality |
| Cover & Thomas (2006) | Textbook, 2nd ed., Wiley-Interscience | Standard textbook | KL divergence, log-sum inequality, binomial entropy bound |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Pass 1 drafting & self-audit)
- **Mathematical correctness:** Verified every theorem, lemma, proposition, corollary, and boundary case:
  - Checked $k=0, b=0$; $k=0, b\ge 1$ ($n=b+1$); $k\ge 1, b=0$; $r=0, 1, 2$ collision-freeness in the unified run-1-omitted decoder; multiple points of $T$ in one run-pair and points of $T$ beyond run $2n$; AM--GM proof of $\alpha(x) > 4$ on $(0, 1/2)$ giving $f \ge 15/16 \ge \rho(x)$ for all $x \in (0, 7/16]$; exact integer proofs of $\alpha(1/10) < 4.51$ and $\beta(1/10) < 1.36$.
  - Verified Legendre duality $\min_{x \in (0,1/2)} \alpha(x) = \alpha(x^*) = 1/\theta^*$ and the architecture-independent lower bound $k(\{0,1\}^b) \ge \theta^* b$.
  - Checked Theorem 2 boundary cases ($K = 0$, $s = 0$, $|U| = \ell < K$ subset-index encoding without padding, strict majority tie-freeness, support containment implying $\alpha < 1$, and $\gamma = 1/2$ limit $\dKL(0\|1/2) = \ln 2$). Corrected an earlier informal note's wording that called the $1.386\times$ step-size gain at $\gamma = 1/2$ a "$38.6\%$ iteration reduction": the exact step-size gain is $+38.6\%$ ($2\ln 2 \approx 1.386\times$), which yields a $27.9\%$ ($1 - 1/(2\ln 2)$) iteration-budget reduction (rounded down to $27.8\%$ in Table III).
  - Checked Theorem 3 ($N = \lfloor d/(8\delta) \rfloor \ge 2d$ for $0 < \delta \le 1/16$, $\mathrm{VC}(\mathcal{C}) = d$, $k(\mathcal{C}) \le d$, $q(\mathcal{R}(W)) \le 1/8$, and exact bound $N - d + 1 > d/(16\delta)$).
- **Novelty & literature check:** Verified all 14 BibTeX entries via web search; explicitly flagged Cai et al. (2026) as an unrefereed preprint in both `main.tex` and Corollary 1(b).
- **Standalone & Agentic T-IT formatting check:** Confirmed zero codebase/catalog leakage, single-paragraph 210-word abstract with no displayed equations/refs/citations, native `IEEEtran` theorems (no `amsthm`), `\hypersetup`, clean `\markboth`, `\thispagestyle{plain}`, exact `% PAPER-DATE` line, verbatim Alphabet Inc. disclaimer in Acknowledgment, and honest disclosure that Lean 4 formalization is pending.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Audit)
- **Line-by-line mathematical audit and fixes applied:**
  1. **Theorem 2 ($U = \emptyset$ decoder collision & totality — FIXED):** Pass 1 stated that on $\widetilde{S} = \emptyset$ the encoder outputs $(U = \emptyset, j = 0)$ *"reconstructed as the all-$0$ hypothesis."* That special case collided with any nonempty sample terminating at $U = \emptyset$ (e.g., $\mathcal{C} = \{\mathbf{1}\}, s = 0, B = 0, \gamma = 1/2$). Fixed by removing the special-case decoder override: $\widetilde{S} = \emptyset$ outputs $(\emptyset, j_\emptyset)$, and the unified decoder recovers $W = \emptyset$ (valid since $|\emptyset| = 0 \le s$), computes $r_\emptyset = p_\emptyset$, and outputs $\widehat{h}_\emptyset$, which is vacuously consistent with $\emptyset$ and exact on any nonempty sample terminating at $U = \emptyset$. Also added explicit constant-$0$ fallback guards for unreachable $j \ge M(K,s)$ or $\mathcal{F}_U = \emptyset$.
  2. **Proposition 2(b) (Chernoff domain $x \in (0, 1]$ & Appendix reference — FIXED):** Pass 1 claimed $\sum_{i=0}^{k'} \binom{b}{i} 2^i \le x^{-k'}(1+2x)^b$ holds for all $x > 0$ and cited Appendix A (which proves Legendre duality, not the Chernoff bound). For $x > 1$ the inequality is false (e.g., $b = k' = 1, x = 2$ gives $3 \le 2.5$). Fixed to state the 1-line Chernoff inequality directly for $0 \le k' \le b$ (noting $k' > b$ is trivial) and $x \in (0, 1]$, citing Appendix A specifically for $(x^*)^{-\theta^*}(1 + 2x^*) = 2$.
  3. **Proposition 1 (implicit $k \le n - 2$ & branch guards — FIXED):** Added the 1-sentence volume proof that existence of an injection $\tau : \mathcal{A}_{k,b,n} \to \mathcal{W}_n$ forces $k \le n - 2$ (otherwise $|\mathcal{A}_{k,b,n}| \ge 3^n - 2^n > 2^n - 2 = |\mathcal{W}_n|$ for $n \ge 2$), ensuring $n - |T| \ge 2$ without an extra hypothesis. Verified the $r = 1$ vs. $r = 2$ non-collision in full (both compress to a single point, yet the unified step decoder outputs $y_1$ on $x \succeq x_1$ for $r = 1$ and $1 - y_{i_2}$ on $x \prec x_{i_2}$ for $r = 2$, achieving 100% consistency on $S$ in both cases). Explicitly added $\ell \ge 1$ to the alternating decoder branch and renamed the index variable in~\eqref{eq:run-decoder} to $s$ to avoid colliding with run index $t$.
  4. **Proposition 2(a) (asymptotic clarity at $b = 0$ — FIXED):** Clarified explicitly that at $b = 0$ ($\eta = 0$) the Hall-table volume barrier gives $\theta \le \theta^*$, i.e., $\liminf n/k \ge 1/\theta^* = \alpha(x^*) > 4.4034$ and $2n - 2 \ge (2/\theta^* - o(1)) k$ (since finite instances such as $k = 1, n = 4$ satisfy volume feasibility with $n/k = 4 < 4.4034$).
  5. **Verified airtight:** Lemma 1, Theorem 1 (including AM--GM proof of $\alpha(x) > 4$, edge case $x = 7/16, k = 1, b = 0$, and exact integer verifications $2^{100}\cdot 3^{451} < 5^{351}$ and $2^{25}\cdot 3^{34} < 5^{34}$), Corollary 1, Lemma 2 (directional derivative $-\infty$, support containment, $\alpha < 1$, log-sum boundary $\beta = 0$), Proposition 3, Theorem 3, Remark 5, and Appendix A.1--A.3.
- **Independent numerical audit (60-digit Decimal arithmetic + re-run of `verify_sample_compression_audit.py`):**
  - **Table II outward-rounding violation — FIXED:** Caught that row $x^* \approx 0.1469$ printed $\rho(x^*) \le 0.6469$ whereas exact $\rho(x^*) = 0.64690768667\dots > 0.6469$ (rounded *down*!). Corrected to `0.6470`. Verified all remaining 47 cells of Table II (all rounded up) and all 36 cells of Table III (all rounded down), plus Proposition 2(b)'s non-asymptotic lower bound $k(\{0,1\}^b) \ge \theta^* b$ for all $1 \le b \le 50$.
- **Primary-source literature & standalone audit:**
  - **Moran & Yehudayoff (2016) — FIXED:** Corrected `references.bib` page range from `1--21` (confused with Art. no. 21) to `21:1--21:10` (*J. ACM*, vol. 63, no. 3, 2016), and corrected `O(2^d)` / `$k = O(2^d), b = O(d 2^d)$` in Section I and Table I to the actual bound $2^{O(d)}$.
  - **Chalopin et al. (2022) & Floyd & Warmuth (1995) in Table I — FIXED:** Pass 1 misattributed `Corner peeling` and `unlabeled` size-$d$ schemes for `Maximum / ample classes` to Floyd & Warmuth (1995) and Chalopin et al. (2022); in fact Chalopin et al. (2022) *refuted* corner peeling for maximum/ample classes and proved unlabeled size-$d$ compression for maximum classes via cubical geometry/USO (leaving unlabeled ample classes open), while Floyd & Warmuth (1995) and Moran & Warmuth (2016) gave labeled size-$d$ schemes. Fixed Table I row 2 accurately and added `number = {70}` to `KuzminWarmuth07` in `references.bib`.
  - **Standalone baseline hygiene — FIXED:** Removed the unexplained `14(s + \lfloor 2s\ln 2\rfloor) \approx 33.41 s` baseline from Section I and Section V (a holdover from an earlier suboptimal Hall tilt) and replaced it with the self-contained comparison against the Pinsker-based $K_{\mathrm{Pinsker}} = s + \lfloor 2s\ln 2\rfloor$ inside Theorem 2's own conversion ($\approx 28.02 s + 2$ vs. $23.48 s + 2$, a $27.9\%$ iteration-budget reduction and $16.2\%$ total-size reduction).
  - **Standards & build check:** Confirmed 233-word single-paragraph abstract (no displayed math, no `\ref`/`\cite`), 0 uncited `.bib` entries, 0 codebase/catalog leakage, verbatim Alphabet Inc. disclaimer, `% PAPER-DATE` intact, and clean compilation with 0 errors, 0 warnings, 0 undefined refs/cites, 0 bookmark warnings, and 0 overfull hboxes.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for validation (`t-it-ready`):** The map records complete coverage of Lemma 1 and Theorem 3 and partial coverage of Proposition 2. The run-pairing codec and conversion theorems, KL-projection results, and asymptotic and entropy estimates remain open in Lean.
- **Conditional corollary:** Corollary 1(b) transfers the unrefereed preprint bound of Cai et al. (`arXiv:2611.25011`); it is explicitly stated as conditional.

## Concrete Next Steps

1. Formalize Lemma 2, Propositions 1 and 3, the remaining clauses of Proposition 2, Theorems 1 and 2, and Corollary 1 in Lean 4 under `lean/InfoTheory/PaperProofs/` with standard-axiom guards and kernel replay (`lake build`, `lake env leanchecker`).
2. Update the Paper-to-Lean map in `REVIEW.md` and the verification remarks in `main.tex` once Lean 4 proofs pass.
3. Re-run coordinator verification (`lake build`, `leanchecker`, `check_papers.py --compile`, `stamp_paper_dates.py --check`) before promoting to `t-it-ready`.
