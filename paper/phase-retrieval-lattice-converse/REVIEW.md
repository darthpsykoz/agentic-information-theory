---
paper: phase-retrieval-lattice-converse
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: statistical-info-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Pass 2 independent fresh-context adversarial referee audit complete: all five analytical results, finite-d digamma bounds, outward-rounded tables, and 14 primary sources verified and five subtle gaps/bugs fixed in place (Proposition 1 scaling guard and lambda_1 case split, Theorem 1 dyadic-rational denominator clearing, Theorem 4 inner-product conjugation, Lemma 2 maximal separated net); held at major-update strictly pending Lean 4 formalization under §1.6."
next_steps: "Complete the Gaussian probability arguments, real lattice precision theorem, complex lattice obstruction, and all remaining clauses in the Lean ledger, then rerun the scoped kernel checks before promotion."
tags: [phase-retrieval, lattice-reduction, strong-converse, side-information, statistical-computational-gap, gaussian-integers]
---

# Peer Review & Editorial Ledger: `phase-retrieval-lattice-converse`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — Pass 2 fresh-context adversarial review complete; held strictly pending Lean 4 formal verification gate §1.6)
- **Preprint category:** `Full-Paper Preprint` — synthesizes five cohesive, non-trivial analytical theorems/propositions across both $\mathbb{R}$ and $\mathbb{C}$ built around a reusable explicit-constant Beta projection tail and exact real/complex density-ratio and volume-packing methods (exceeding Note scope in depth and breadth).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Pass 2 independent adversarial assessment):**
  - **Correctness & Rigor:** `3/5` (all analytical proofs audited line by line with five subtle defects caught and repaired in Pass 2, and all numerical tables/digamma bounds independently verified; held at `3/5` strictly until Lean 4 kernel verification clears §1.6, at which point it advances to `5/5`)
  - **Originality & Technical Novelty:** `4/5` (sharp $o(d)$-bit slide-reduction precision tradeoff for $k \ge 1$ with intrinsic Minkowski lower bound, exact $\sqrt{e}$-constant Beta tail, non-asymptotic real sign-entropy bound & side-information strong converse, unbounded-rate complex $m \le d$ strong converse, and complex $\mathbb{Z}[i]^m$ SVP obstruction)
  - **Significance & Scope:** `4/5` (maps the real vs. complex statistical--computational boundaries of Gaussian phase retrieval cleanly and clarifies exactly what lattice reduction resolves and where it breaks down)
  - **Clarity, Conciseness & Exposition:** `4/5` (quantitative Section I comparison table, clear roadmaps, routine concentration/perturbation mechanics relegated to Appendices A--B, zero repository leakage)
- **Standalone compliance:** `Zero codebase/catalog leakage verified` (223-word single-paragraph abstract, 0 uncited `.bib` entries, verbatim Alphabet Inc. employer disclaimer, honest disclosure that Lean 4 formalization is pending).
- **Build check:** `check_paper(Path("paper/phase-retrieval-lattice-converse"), do_compile=True)` and `tectonic -X compile main.tex` — `0 errors, 0 warnings, 0 undefined refs/citations, 0 hyperref warnings, 0 overfull hboxes` (`stamp_paper_dates.py --check` passed).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE Transactions on Information Theory* Associate Editor could press three substantive objections:
1. **Prior-art overlap on $\alpha_{\mathrm{alg}} = 1$ in the real noiseless model:** Andoni, Hsu, Shi, and Sun (COLT 2017) and Song, Zadik, and Bruna (NeurIPS 2021) already established that polynomial-time LLL lattice reduction succeeds at $m = d + 1$ in the noiseless real Gaussian phase retrieval model with polynomial bit precision. A skeptical referee could ask whether sharpening the precision from $O(d^2)$ bits at $k = 1$ to $O((m^2/k)\log\log m / \log m)$ bits for $1 \le k \le d$ (reaching $o(d)$ bits at fixed $\alpha > 1$) is sufficiently consequential given that real-world / noisy phase retrieval requires $O(\log d)$ bits or $O(1)$ additive noise, where lattice reduction still fails.
2. **Non-resolution of the noisy real and noiseless complex GAMP gaps:** Neither the noisy/bounded-precision real threshold $\alpha_{\mathrm{AMP}} \approx 1.13$ nor the noiseless complex computational threshold in $(2, 2.027)$ is resolved here; Theorem 4 rules out only direct single-vector approximate SVP decoding over $\mathbb{Z}[i]^m$, not multi-vector lattice algorithms or general polynomial-time methods.
3. **Suboptimality of the real $m = d$ side-information threshold:** Theorem 2 establishes a strong converse for $R < 1 - \frac{1}{2\ln 2} \approx 0.27865$ bits/coord, leaving a gap to the trivial achievability bound $R = 1$ bit/coord (and the exact asymptotic conditional entropy $\lim_{d\to\infty} d^{-1} H_2(s \mid A, |Ax|)$ remains undetermined).

**Why these objections do not warrant rejection (once Lean-verified):** The manuscript is completely transparent in Section I (and Table I) about AHSS/SZB's priority on $\alpha_{\mathrm{alg}} = 1$, and its contribution stands on four genuinely new pillars beyond AHSS/SZB: (i) the first quantitative sample--precision tradeoff exploiting all $k = m - d$ surplus rows and breaking the linear-bit barrier to $o(d)$ bits at fixed $\alpha > 1$, paired with a matching Minkowski sharpness lower bound showing the exponent $(m-1)/k$ is intrinsic; (ii) the non-asymptotic conditional sign-entropy bound and exponential strong converse at $m \le d$ with side information; (iii) the striking real-vs-complex phase transition at $m \le d$ (unbounded-rate strong converse in $\mathbb{C}$ with rate--distortion scaling $c(R) = \Theta(16^{-R})$); and (iv) the first rigorous obstruction explaining why the integer-relation lattice strategy cannot be directly ported to $\mathbb{C}$ via $\mathbb{Z}[i]^m$. Together, these constitute a cohesive Full-Paper Preprint once Lean 4 formalization is completed.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Lean entry module is `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse`.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1, full conditional projection tail | The CDF calculation below is verified after the conditional law has been identified. | `WEAKER` |
| Lemma 1 (`lem:beta-proj`), scalar Beta CDF inequalities after identification of the law | `PhaseRetrievalLatticeConverse.betaMeasure_lattice_projection_tail` proves both constants in (beta-tail) for Mathlib's Beta measure with the manuscript's dimensions | `MATCH` |
| Lemma 1, conditional Gaussian projection law | Identifying the conditional squared length with that Beta measure still requires the Gaussian and Haar projection argument | `NONE` |
| Theorem 1 (`thm:real-precision`, real finite-precision lattice recovery) | The finite-precision algorithm, SVP reduction, and success probability remain to be formalized. The existing exact-rational LLL demonstration at $d=8, m=9$ has illustrative scope | `NONE` |
| Proposition 1 (`prop:minkowski-sharpness`, intrinsic Minkowski lower bound) | The rank and covolume argument giving the deterministic precision lower bound remains to be formalized | `NONE` |
| Theorem 2, full sign entropy and strong converse | Only the deterministic converse clauses below are verified. | `WEAKER` |
| Theorem 2 (`thm:real-converse`), conditional sign entropy | The law, conditional entropy, and divergence estimate remain to be formalized | `NONE` |
| Theorem 2, deterministic sign and list bounds in the strong converse | `PhaseRetrievalLatticeConverse.real_square_sign_hamming`, `binary_hammingBall_card_le`, `realDecoderList_card_le` prove the square-case Hamming reduction up to global sign and the union-list bound $2M\exp(d h(\rho))$ | `MATCH` |
| Theorem 2, strong converse probability and reduction from $m<d$ | The Gaussian likelihood and concentration bounds and the measurement-padding argument remain to be formalized | `NONE` |
| Theorem 3, full complex strong converse | Only the deterministic phase comparison below is verified. | `WEAKER` |
| Theorem 3 (`thm:complex-converse`), deterministic phase bounds | `PhaseRetrievalLatticeConverse.phase_chord_le` proves (phase-chord) including the tie at zero. `complex_phase_chord_energy` proves the resulting good-coordinate squared-chord bound for the square design and arbitrary common unit phase | `MATCH` |
| Theorem 3, strong converse probability | The phase-volume estimate, Gaussian density comparison, concentration, and measurement-padding argument remain to be formalized | `NONE` |
| Theorem 4, full Gaussian-integer lattice obstruction | Only the deterministic graph and complex Gram clauses below are verified. | `WEAKER` |
| Theorem 4 (`thm:complex-obstruction`), Gaussian-integer graph and complex Gram identity in Step 1 | `PhaseRetrievalLatticeConverse.gaussianLatticeVector_eq`, `gaussianLatticeVector_injective`, and `complex_lattice_gram` give the injective lattice map and $M^*M=I_m+N^2DPD$ using the sensing matrix and its magnitude diagonal. `planted_phase_null_relation` proves $PDs=0$ | `MATCH` |
| Theorem 4, real covolume, short-vector and phase obstruction bounds | The realification and covolume step, Minkowski estimate, and probabilistic packing arguments remain to be formalized | `NONE` |
| Lemma 2 (`lem:chi-op`, chi-square, operator-norm, and small-magnitude tails) | The joint list of Gaussian concentration estimates remains to be formalized | `NONE` |
| Lemma 3 (`lem:det-tails`, Gaussian Gram–Schmidt determinant tails) | The Gaussian decomposition and determinant tail estimates remain to be formalized | `NONE` |
| Lemma 4 (`lem:real-typical` / `lem:complex-typical`, typicality events $\mathcal{G}, \mathcal{G}_{\mathbb C}$) | The probabilities of the joint typicality events remain to be formalized | `NONE` |
| Lemma 5, full projector perturbation and bit complexity | Only the magnitude-diagonal inequality below is verified. | `WEAKER` |
| Lemma 5 (`lem:perturb`), magnitude-diagonal inequality in (a) | `PhaseRetrievalLatticeConverse.dyadic_magnitude_operator_error` proves $\|\widetilde D-D\|_{\mathrm{op}}\le 2m^2\delta$ for the specified clamped dyadic floor | `MATCH` |
| Lemma 5, the other two inequalities in (a) and parts (b)–(d) | Sensing-matrix and projector perturbation, least squares, and rational arithmetic bit complexity remain to be formalized | `NONE` |

*(Note: External published theorems invoked in Theorem 1—Aggarwal et al. CRYPTO 2020 Thm. 1.1 / Sec. 4, Gama--Nguyen STOC 2008, Micciancio--Voulgaris SIAM J. Comput. 2013, and Lenstra--Lenstra--Lovász Math. Ann. 1982—are `CITED` primary results.)*

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Balan, Casazza, Edidin (2006) | Published journal metadata (*Appl. Comput. Harmon. Anal.*, vol. 20, no. 3, pp. 345--356) | Verified via web search / SIAM & Numdam indexing | $m \ge 2d - 1$ real generic injectivity |
| Conca, Edidin, Hering, Vinzant (2015) | Published journal / arXiv (*Appl. Comput. Harmon. Anal.*, vol. 38, no. 2, pp. 346--356) | Verified via arXiv & journal metadata | $m \ge 4d - 4$ complex generic injectivity |
| Candès, Strohmer, Voroninski (2013) | Published journal (*Commun. Pure Appl. Math.*, vol. 66, no. 8, pp. 1241--1274) | Verified via publisher indexing | PhaseLift SDP exact/stable recovery |
| Candès, Li, Soltanolkotabi (2015) | Published journal (*IEEE Trans. Inf. Theory*, vol. 61, no. 4, pp. 1985--2007) | Verified via arXiv & IEEE indexing | Wirtinger flow recovery |
| Mondelli, Montanari (2019) | Published journal (*Found. Comput. Math.*, vol. 19, no. 3, pp. 703--773; arXiv:1708.05932) | `https://arxiv.org/abs/1708.05932` | Weak recovery thresholds $\alpha_{\mathrm{WR}} = 1/2$ ($\mathbb{R}$), $1$ ($\mathbb{C}$) |
| Luo, Alghamdi, Lu (2019) | Published journal (*IEEE Trans. Signal Process.*, vol. 67, no. 9, pp. 2347--2356) | Verified via NSF/IEEE indexing | Optimal spectral initialization weak-recovery threshold |
| Barbier, Krzakala, Macris, Miolane, Zdeborová (2019) | Published journal (*Proc. Natl. Acad. Sci. USA*, vol. 116, no. 12, pp. 5451--5460) | `https://doi.org/10.1073/pnas.1802705116` | Replica-symmetric MI/MMSE; $\alpha_{\mathrm{IT}} = 1$ ($\mathbb{R}$), $2$ ($\mathbb{C}$); $\alpha_{\mathrm{AMP}} \approx 1.13$ ($\mathbb{R}$), $2.027$ ($\mathbb{C}$) |
| Maillard, Loureiro, Krzakala, Zdeborová (2020) | Published proceedings (*NeurIPS 2020*, vol. 33, pp. 11071--11082) | Verified via NeurIPS/arXiv indexing | High-dimensional phase retrieval phase transitions |
| Andoni, Hsu, Shi, Sun (2017) | Published proceedings (*COLT 2017*, PMLR vol. 65, pp. 105--126) & author PDF App. C | `https://proceedings.mlr.press/v65/andoni17a.html` | App. C, Alg. 2 & Thm. 12: $m = d + 1$ LLL real phase retrieval with $\log N = \Theta(d^2)$ |
| Song, Zadik, Bruna (2021) | Published proceedings (*NeurIPS 2021*, vol. 34, pp. 29602--29615) & NeurIPS supplement App. F | `https://proceedings.neurips.cc/` | App. F, Cor. F.1 ($e^{-(d\log d)^3}/(2\pi)$ noise at $d+1$) & Thm. F.2 (no exact recovery at $m=d$) |
| Lenstra, Lenstra, Lovász (1982) | Published journal (*Math. Ann.*, vol. 261, no. 4, pp. 515--534) | Verified via EuDML indexing | Polynomial-time $2^{(m-1)/2}$-approximate SVP |
| Gama, Nguyen (2008) | Published proceedings (*STOC 2008*, pp. 207--216) | Verified via ACM/arXiv indexing | Original slide reduction for divisible block sizes |
| Aggarwal, Li, Nguyen, Stephens-Davidowitz (2020) | Published proceedings (*CRYPTO 2020*, LNCS vol. 12171, pp. 274--295; arXiv:1908.03724) | `https://arxiv.org/abs/1908.03724` | Thm. 1.1 & Sec. 4: arbitrary-block-size slide reduction SVP approximation factor |
| Micciancio, Voulgaris (2013) | Published journal (*SIAM J. Comput.*, vol. 42, no. 3, pp. 1364--1391) | Verified via SIAM/author indexing | Deterministic $2^{2b + o(b)}$-time exact SVP via Voronoi cells |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Pass 1 Drafting & Internal Audit)
- **Mathematical correctness:**
  - Verified all boundary cases and exact constants across Lemma 1, Theorems 1--4, Proposition 1, and Appendices A--B:
    - Checked $\beta(d - 1) \ge 2$ condition in Lemma 1 and elementary one-line Gamma bounds ($\psi(s) < \ln s$ via convexity of $\ln\Gamma$; $\Gamma(p + 1) > \int_p^\infty p^p e^{-v}\, dv = (p/e)^p$), plus trivial validity for $t \ge r$.
    - Checked $(x, z)$-measurability of conditioning sets ($\mathcal{G}_0$ in Theorem 1; $\mathcal{G}_{\mathbb{C}}$ and $\mathcal{A}(u)$ in Theorem 4) so Lemma 1 is never applied conditional on events depending on the remaining $d - 1$ columns of $A$.
    - Verified exact non-asymptotic conditional sign-entropy lower bound $\frac{1}{d} H(s \mid A, |Ax|) \ge \ln 2 - \frac{1}{2} - \frac{1 + \ln d}{d}$ via $\psi(u) > \ln u - 1/u$ for all $u > 0$.
    - Verified tie-breaking at $(A\hat{x})_j = 0$ in both Theorem 2 and Theorem 3 (including $|e^{i\hat{\theta}_j} - v/|v|| \le 2|u - v|/|v|$ at $u = 0$), odd/even $d$ in $\lceil d/2 \rceil$, and explicit distortion scaling $c(R) = \Theta(16^{-R})$.
    - Verified real-dimension-$2m$ covolume $\covol_{\mathbb{R}}(L_N) = \det_{\mathbb{C}}(I_m + N^2 D P D)$, $u_1 \neq 0$ argument in Step 2 of Theorem 4, exact volume packing with $\prod D_{jj} \ge e^{-4m}$ and $\|z\|_2 \ge \sqrt{m}/4$, and exact $H^{2m} = N^{2k}$ cancellation.
    - Verified rational projector perturbation $\|\widetilde{P} - P\|_{\op} \le 3 m^4 \delta$, $\|\widetilde{P}\widetilde{D} - P D\|_{\op} \le 4 m^5 \delta$, least-squares error $\le 10 m^6 \delta$ (including rational approximation to $\sqrt{d}$), and Bareiss fraction-free polynomial bit-complexity.
  - Re-ran `attempts/phase-retrieval-computational-gap/code/verify_phase_retrieval_audit.py` and verified all Table II entries with outward rounding (upper bounds rounded up in the last printed digit) and finite-$d$ digamma expectations at $d = 40$.
- **Novelty & literature check:** Verified primary bibliographic metadata for all 14 entries in `references.bib`; prominently credited Andoni--Hsu--Shi--Sun (COLT 2017) and Song--Zadik--Bruna (NeurIPS 2021) for $\alpha_{\mathrm{alg}} = 1$ in the polynomial-precision noiseless real model in Section I and Table I.
- **Standalone & Agentic T-IT formatting check:** Uses `IEEEtran` 12pt single-column with `newtxtext`, no `amsthm`, no `\tableofcontents`, complete `\hypersetup`, clean `\markboth`, `\thispagestyle{plain}`, verbatim Alphabet Inc. employer disclaimer in `\section*{Acknowledgment}`, accurate disclosure that Lean 4 formalization is pending, zero uncited `.bib` entries, zero codebase/catalog leakage.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Audit)
- **Line-by-line mathematical audit (all 10 numbered results: Lemma 1, Proposition 1, Theorems 1--4, Lemmas 2--5):**
  - **Five genuine defects caught and fixed directly in `main.tex`:**
    1. *Proposition 1 (`prop:minkowski-sharpness`, invalid equivalence when $N m < 1$):* Pass 1 claimed $(1 + N m)^{k/(m - 1)} \ge F$ is equivalent to $\log_2 N \ge \frac{m - 1}{k}\log_2 F - \log_2(2m)$, which fails whenever $N m < 1$ (e.g., $F = 1, m = 4, k = 1, N = 10^{-3}$). Fixed to state the exact equivalent inequality $N \ge (F^{(m - 1)/k} - 1)/m$, which implies $\log_2 N \ge \frac{m - 1}{k}\log_2 F - \log_2(2m)$ whenever $F^{(m - 1)/k} \ge 2$.
    2. *Proposition 1 proof (missing $\lambda_1(L_N)$ vs.\ $\|L_N(s)\|_2$ case split):* Pass 1 deduced $\|L_N(u)\|_2 < F\sqrt{m} = F\|L_N(s)\|_2$ and declared $u \notin \mathbb{Z} s$ a valid $F$-approximate shortest nonzero vector without checking whether $\lambda_1(L_N) < \sqrt{m}$. Fixed with an explicit case split: if $\lambda_1(L_N) < \sqrt{m}$, any shortest nonzero vector $u^*$ automatically lies outside $\mathbb{Z} s$ (since every nonzero multiple of $s$ has norm $\ge \sqrt{m}$); if $\lambda_1(L_N) = \sqrt{m}$, then $\|L_N(u)\|_2 < F\lambda_1(L_N)$.
    3. *Theorem 1 Algorithm Steps 2--4 & Lemma 5(d) (denominator-clearing bug for $\widetilde{D}_{ii}$ and exact norm guard):* Pass 1 used generic bisection for $\widetilde{D}_{ii}$ without guaranteeing $\widetilde{D}_{ii} \in 2^{-B}\mathbb{Z}_{\ge 0}$, so $Q_0 = \det(2^{2B}\widetilde{A}^\top\widetilde{A})\cdot 2^B$ was not guaranteed to clear all denominators of $N\widetilde{P}\widetilde{D}$. Fixed by specifying integer binary search $\widetilde{D}_{ii} := 2^{-B}\lfloor \sqrt{2^{2B}\bar{y}_i / d}\rfloor \in 2^{-B}\mathbb{Z}_{\ge 0}$ (testing $d a^2 \le 2^{2B}\bar{y}_i$) and $\widetilde{\sigma}_d := 2^{-B}\lfloor \sqrt{2^{2B} d}\rfloor \in 2^{-B}\mathbb{Z}_{\ge 0}$, and clarifying that the final norm guard $\|\hat{x}\|_2 > 3\sqrt{d}$ is evaluated in exact rational arithmetic as $\|\hat{x}\|_2^2 > 9d$.
    4. *Theorem 4 Step 3 (complex inner-product conjugation mismatch):* Section I and Section VI use $(Ax)_i = a_i^* x = \langle a_i, x \rangle$ ($\langle u, v \rangle := u^* v$), under which the scalar minimizing $\|D u - t z\|_2$ is $t = \langle z, D u \rangle / \|z\|_2^2$, not $\langle D u, z \rangle / \|z\|_2^2$. Fixed by defining $\langle u, v \rangle := u^* v$ explicitly in Section II and correcting $t = \langle z, D u \rangle / \|z\|_2^2$ in Theorem 4 Step 3.
    5. *Lemma 2(b) (`lem:chi-op`, packing vs.\ covering terminology):* A "minimal $1/2$-net" need not be $1/2$-separated (so $1/4$-balls can overlap). Replaced with "maximal $1/2$-separated subset" (which is automatically a $1/2$-net with pairwise disjoint open $1/4$-balls).
  - **Additional explicitness and layout polish:** Added explicit two-step chi-square conditioning notes ($\|x\|_2^2 \le 2d$, $\|Ax\|_2^2 / \|x\|_2^2 \sim \chi^2_d$ and $2\|Ax\|_2^2 / \|x\|_2^2 \sim \chi^2_{2d}$) in Theorems 2(b) and 3; noted $2 \le b \le m/2$ for all $m \ge 4$ in Theorem 1's slide-reduction invocation; clarified large-$d$ condition ($m \le 2\alpha d$, $\epsilon H \ge 1$, $C_4 \ge 1$) in Theorem 4 Step 3; removed stray 7th column specifier `c` in Table II (`{@{}cccccc@{}}`).
  - **Verified intact without gaps:** Lemma 1 (including $t \ge r$ via $m - 1 > k$, $\beta(d - 1) \ge 2 \iff q \ge 1$, $\psi(s) < \ln s$ for all $s > 0$, $\Gamma(p+1) > (p/e)^p$); Theorem 1 dyadic shell sum ($2 \cdot 4^{m-1} 2^{d-1} 7^k \le 28^m$), deterministic $\|\hat{x}\|_2 \le 3\sqrt{d}$ truncation for $\mathbb{E}[\mathcal{L}_{\mathbb{R}}] = O(m^{-1/2})$, and Lemma 5 perturbation constants ($3 m^4 \delta$, $4 m^5 \delta$, $10 m^6 \delta$); Theorem 2(a)--(b) finite-$d$ digamma bound (verified analytically and numerically for $d = 1, \dots, 1000$) and deterministic-coin reduction; Theorem 3 complex Jacobian, $\pi/2$ chord-to-arc constant, $\delta$-net size $\lceil \pi/\delta \rceil$, and exact scaling $c(R) = \frac{\tau^2}{4096 C_0^2 e^6} 16^{-R} = \Theta(16^{-R})$; Theorem 4 real-dimension-$2m$ covolume, three distance shells, and $H^{2m} = N^{2k}$ cancellation; Lemma 3 Gram--Schmidt determinant tails ($5/(4(2j-1)) \le 5/(4j)$ and $3/(2(2j-1)) \le 3/(2j)$ for $j \ge 2$).
- **Independent numerical audit:** Re-ran `attempts/phase-retrieval-computational-gap/code/verify_phase_retrieval_audit.py` (all 4 suites passed) plus an independent Python verification checking every row of Table II (confirming strict outward upward rounding on all 12 printed bounds and exact ratios), Monte Carlo means and exact finite-$d$ digamma expectations at $d = 40$ ($-0.1665$ vs.\ $-0.1684$ real; $+0.9837$ vs.\ $+0.9876$ complex), and strict validity of Theorem 2(a)'s lower bound for all $d \in \{1, \dots, 1000\}$.
- **Independent primary-source bibliographic audit:** Spot-checked all 14 entries in `references.bib` via web search against primary publisher/proceedings records (including confirming `AggarwalEtAl20` CRYPTO 2020 LNCS vol. 12171 pp. 274--295, `MicciancioVoulgaris13` SIAM J. Comput. vol. 42 no. 3 pp. 1364--1391, `AndoniHsuShiSun17` COLT 2017 PMLR vol. 65 pp. 105--126, `SongZadikBruna21` NeurIPS 2021 vol. 34 pp. 29602--29615, `BarbierEtAl19` PNAS vol. 116 no. 12 pp. 5451--5460, `MaillardEtAl20` NeurIPS 2020 vol. 33 pp. 11071--11082, `MondelliMontanari19`, `LuoAlghamdiLu19`, `GamaNguyen08`, `BalanCasazzaEdidin06`, `ConcaEdidinHeringVinzant15`, `CandesStrohmerVoroninski13`, `CandesLiSoltanolkotabi15`, `LenstraLenstraLovasz82`). Zero bibliographic errors and zero uncited entries.
- **Disposition:** Analytical mathematics, numerical reproducibility, bibliography, and standalone formatting now meet *IEEE T-IT* Full-Paper Preprint standards. Manuscript remains at `editorial_status: major-update` strictly pending Lean 4 formalization under §1.6.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking (per §1.6):** Lean 4 formalization of Lemmas 1--5, Proposition 1, and Theorems 1--4 has not yet been written. The paper must remain at `editorial_status: major-update` until Lean 4 kernel proofs pass `lake build`, `leanchecker`, and standard-axiom verification.
- **Open mathematical gaps (honestly disclosed in Sections I and VIII):** Real noisy / $O(\log d)$-bit threshold ($\alpha_{\mathrm{AMP}} \approx 1.13$), complex noiseless threshold in $(2, 2.027)$ beyond direct $\mathbb{Z}[i]^m$ SVP decoding, and exact conditional sign entropy at $m = d$ remain open.

## Concrete Next Steps

1. Formalize Lemma 1, Proposition 1, Theorems 1--4, and supporting Appendix lemmas in Lean 4 under `lean/InfoTheory/PaperProofs/` (with external lattice-reduction black-box hypotheses explicitly parameterized in Theorem 1).
2. Update the Paper-to-Lean Verification Map above, revise the verification remarks in `main.tex`, and run `lake build` and `lake env leanchecker` with standard-axiom guards.
3. Complete coordinator verification of the Lean proofs, register the slug in `build.py` upon promotion to `t-it-ready`, and stamp final publication dates.
