---
paper: spherical-code-entropy-barriers
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Self-contained, publication-grade Full-Paper Preprint whose analytical proofs, constants, boundary cases, and Table II outward rounding passed an independent fresh-context adversarial Pass 2 audit (with six minor rigor/citation/numerical refinements applied); held at major-update solely pending Lean 4 formalization (§1.6)."
next_steps: "Formalize Proposition 1, Lemmas 1-2, and Theorems 1-6 in Lean 4 with kernel replay and standard-axiom checks (§1.6), re-compile main.pdf with zero warnings/overfull hboxes, and run final coordinator verification before promoting to t-it-ready."
tags: [spherical-codes, entropy-coupling, wasserstein-distance, talagrand-inequality, large-deviations]
---

# Peer Review & Editorial Ledger: `spherical-code-entropy-barriers`

## Editorial Verdict

- **Status:** `In review/revision` (`editorial_status: major-update`)
- **Preprint category:** `Full-Paper Preprint` — justified by contribution depth: the manuscript develops a general reusable information-theoretic architecture (the universal Gaussian-mixture single-summand entropy coupling + $L^2$-upgraded non-asymptotic dichotomy + signed-square $W_2$ orbit coupling + radial Gaussianization $T_2$ barrier + Berbee mixing extension) synthesizing five cohesive analytical theorems plus an all-angle large-deviation counterexample with structural diagnosis.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 2 independent fresh-context adversarial audit):**
  - **Correctness & Rigor:** `4/5` (all analytical proofs, constants, boundary cases, exact Rademacher sharpness, and Table II outward rounding independently verified line-by-line and numerically with zero remaining gaps; held below `5/5` strictly because Lean 4 kernel verification per §1.6 is deferred)
  - **Originality & Technical Novelty:** `4.5/5` (universal Gaussian-mixture kernel factorization for arbitrary centered $L^2$ laws, $L^2$-upgraded cubic dichotomy, dimension-free signed-square $4\sqrt{2}\|a\|_\infty$ permutation-to-product $W_2$ coupling, radial Gaussianization KL converse, and all-angle collapse theorem)
  - **Significance & Scope:** `4/5` (quantitatively rules out every natural non-algebraic probabilistic ensemble—independent sums, arbitrary permutation/signed-permutation orbits, $o(n)$-R\'enyi mixtures, $o(n)$-KL spherical laws, $T_2$-conditioned linear maps, and $m_n$-dependent/$\beta$-mixing processes—at the exact Chabauty--Shannon--Wyner exponent $I(\cos\theta)$, while pinpointing the exact structural requirements of any hypothetical breakthrough code and diagnosing why naive large-deviation approaches fail)
  - **Clarity, Conciseness & Exposition:** `4.5/5` (clean *IEEE T-IT* narrative, quantitative Table I & Table II, complete self-contained proofs without proof-dump clutter, zero repository leakage)
- **Standalone compliance:** Zero codebase/catalog leakage verified (`scripts/check_papers.py --strict-bib`).
- **Build check:** `python3 scripts/stamp_paper_dates.py --check` and `python3 scripts/check_papers.py --strict-bib` run after drafting (see Round 1 log below).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE Transactions on Information Theory* Associate Editor could raise three serious objections:

1. **The main open problem remains unresolved:** Neither the unrestricted upper rate $\overline{R}_s(\theta)$ nor its equality with $I(\cos\theta)$ is proved, and any code beating $I(\cos\theta)$ is widely expected to be highly structured (e.g., algebraic or lattice-based), where $\DKL(P_n \| \sigma_{n-1}) = \Theta(n)$ and no independent-summand approximation exists. Thus the barriers rule out "pseudorandom" or weakly structured distributions rather than the hardest structured candidates.
2. **Counterexample targets a preprint formulation:** Theorem 6 refutes Theorem 3, (66)--(68) of the May 2018 preprint `arXiv:1706.04709v2` by Chang *et al.*, whose published June 2019 *IEEE T-IT* version is only seven pages (pp. 3751--3757) and may have revised or omitted the unbounded-tilting-variance step. If treated alone, a counterexample to an arXiv preprint theorem would be too narrow for a Full Paper.
3. **Reliance on standard external functional inequalities and deferred formalization:** Theorem 4 uses Talagrand's $T_2$ inequality and Theorem 5(b) uses Berbee's coupling lemma, and the main theorems still have open Lean 4 proof obligations (§1.6).

**Why these objections are overcome (or explicitly gated):**
- Objection (1) is directly answered by the breadth and sharpness of the structural dichotomy: prior work left open even basic non-product structured families such as arbitrary permutation orbits (constant-composition / permutation-modulation codes without alphabet or $\ell_\infty$ bounds), arbitrary $o(n)$-KL spherical tilts, unbounded $T_2$ linear images, and mixing processes. Moreover, Corollary 1 and Theorem 4(a) turn the barrier into explicit *quantitative lower bounds* ($\sigma^2 + 12\varepsilon = \Omega_s(\gamma^3)$ and $\DKL(P \| \sigma_{n-1}) \ge \Omega_s(\gamma^3) n$) that constrain every hypothetical code surpassing Chabauty--Shannon--Wyner.
- Objection (2) is addressed transparently: `main.tex` explicitly attributes Theorem 3, (66)--(68) to the May 2018 preprint `arXiv:1706.04709v2`, does not claim to refute the June 2019 journal pages without inspecting them, and uses Theorem 6 as one component of a much broader six-theorem theory—specifically to explain the exact analytical obstruction ($\Lambda_n''(\lambda) = n\Var_\lambda(B_n)$) that necessitates the entropy-coupling framework of Sections II--IV.
- Objection (3) remains a gate after the fresh-context Pass 2 audit. The unchecked parts are listed in the verification map.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition 1 (Conflict-Probability Identity) | `conflict_pos_of_unit` proves positivity for arbitrary sphere laws. The sharp lower bound and uniform-code attainment are open in Lean. | `WEAKER` |
| Theorem 1 (Universal Single-Summand Gaussian-Mixture Entropy Coupling) | `antipodal_entropy_coupling` and `antipodal_moments` verify the Gaussian rate bound and the correlation and marginal constraints for the centered Borel law on two equiprobable antipodes. The finite-support optimizer and the extension to arbitrary centered $L^2$ laws remain open in Lean. | `WEAKER` |
| Lemma 1 (Exact Variance Bound for Independent Coupled Summands) | The independent-coupling construction, KL tensorization for the sum, and covariance variance estimate remain open in Lean. | `NONE` |
| Theorem 2 (Non-Asymptotic $L^2$-Upgraded Rate Bound) | `inner_perturbation_probability` verifies the $12\varepsilon/\eta_2^2$ error probability for actual random vectors with the paper’s moments. The aggregation, optimized Chebyshev split, and final finite-rate inequalities remain open in Lean. | `WEAKER` |
| Corollary 1 (Quantitative Structural Dichotomy) | The full finite-rate inequality used to deduce the cubic lower bound remains open in Lean. | `NONE` |
| Lemma 2 (Universal Permutation-to-Product $W_2$ Coupling) | The sorted permutation coupling, binomial count estimate, and integrated transport bound remain open in Lean. | `NONE` |
| Theorem 3(a) (Unconditional Permutation-Orbit Barrier) | The permutation coupling and heavy-coordinate argument remain open in Lean. | `NONE` |
| Theorem 3(b) (Sublinear-R\'enyi-Mixture Barrier) | `spherical_mixture_barrier` verifies the result for countable mixtures of sphere laws in varying dimensions. The limsup conditions use their equivalent eventual uniform upper bounds. | `MATCH` |
| Theorem 4 (Sublinear-KL & Talagrand $T_2$-Perturbation Barrier) | `radial_klDiv_eq` gives the exact KL identity for any common positive independent radius. `normalization_cost` and `radial_cost_sq_le` verify the pointwise costs. Gaussian radial identification, the $T_2$ bound and the rate-barrier conclusions remain open in Lean. | `WEAKER` |
| Theorem 5 (Weakly Dependent Barrier: $m_n$-Dependent & $\beta$-Mixing) | The independent blocks and Berbee approximation remain open in Lean. | `NONE` |
| Theorem 6 (All-Angle Collapse of Large-Deviation Rate Functional) & Table II | The angular-code preservation and Chernoff bound remain open in Lean. The Table II script uses floating-point evaluations, so it does not supply a rigorous interval or exact certificate for §1.6. | `NONE` |

The entry `InfoTheory.PaperProofs.SphericalCodeEntropyBarriers` and its `EntropyCoupling`, `Transport`, and `CountableMixture` support modules passed the locked targeted build and kernel replay. The entry guard accepts only the three standard Lean axioms.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Chabauty (1953) | Published *C. R. Acad. Sci. Paris* vol. 236, pp. 1462--1464 (bibliographic & standard restatement verified) | Verified via web search / standard references | Classical lower bound $M(n,\theta) \ge \Omega(\sin^{-n}\theta)$ |
| Shannon (1959) | Published *Bell Syst. Tech. J.* vol. 38, no. 3, pp. 611--656, May 1959 (bibliographic & standard spherical-code lower bound verified) | Verified via web search | Spherical-code rate exponent $-\ln\sin\theta$ |
| Wyner (1965) | Published *Bell Syst. Tech. J.* vol. 44, no. 6, pp. 1061--1122, Jul.--Aug. 1965 (bibliographic & cap-covering bound verified) | Verified via web search | Spherical cap covering lower bound |
| Kabatiansky & Levenshtein (1978) | Published *Probl. Peredachi Inf.* vol. 14, no. 1, pp. 3--25 (English transl. pp. 1--17) | Verified via MathNet / web search | Spherical-code LP upper bound strictly exceeding $-\ln\sin\theta$ |
| Cohn & Zhao (2014) | Published *Duke Math. J.* vol. 163, no. 10, pp. 1965--2002 (arXiv:1212.5966) | `https://arxiv.org/abs/1212.5966` | Connection between spherical codes and Euclidean sphere-packing LP bounds |
| Jenssen, Joos & Perkins (2018) | Published *Adv. Math.* vol. 335, pp. 307--321 (arXiv:1803.02702) | `https://arxiv.org/abs/1803.02702` | Linear pre-exponential improvement over Chabauty--Shannon--Wyner |
| Chang, Chen, Tan, Wang & Han (2018/2019) | Preprint `arXiv:1706.04709v2` (May 2, 2018); journal bibliographic metadata verified (*IEEE Trans. Inf. Theory*, vol. 65, no. 6, pp. 3751--3757, Jun. 2019) | `https://arxiv.org/abs/1706.04709` | Preprint v2 Theorem 3, (66)--(68), and Appendix A tilting-variance argument (journal-version check of whether Theorem 3 was modified is noted as optional non-blocking check per §1.3 since `main.tex` explicitly cites v2) |
| Alon & Spencer (2016) | Published 4th ed., Wiley, Hoboken, NJ | Verified via publisher catalog & web search | Probabilistic Lens: Tur\'an's Theorem (following Ch. 6) — Caro--Wei independence number inequality |
| Csisz\'ar (1975) | Published *Ann. Probab.* vol. 3, no. 1, pp. 146--158 | Verified via Project Euclid | $I$-projection exponential-family characterization |
| Talagrand (1996) | Published *Geom. Funct. Anal.* vol. 6, no. 3, pp. 587--600 | Verified via EuDML / web search | Gaussian $T_2$ transportation cost inequality and tensorization |
| Gozlan & L\'eonard (2010) | Published *Markov Process. Related Fields* vol. 16, no. 4, pp. 635--736 (arXiv:1003.3852) | `https://arxiv.org/abs/1003.3852` | Tensorization and Lipschitz pushforward of $T_2(c)$ |
| Berbee (1979) | Published *Math. Centre Tracts* vol. 112, Amsterdam | Verified via CWI / Core | Sec. 4.2 coupling lemma for $\beta$-mixing blocks |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Drafting & Self-Audit Pass)
- **Mathematical correctness:** Every proof step, boundary case ($\Delta = 0$, $\sigma = 0$, $\varepsilon = 0$, $p_s(P) = 1$, $d = 0$, heavy-coordinate matching $1 - \alpha < (1 - s)/2$, and the uniform-over-$a \in S^{n-1}$ strengthening of Theorem 3(a)) was audited and tightened. Outward rounding in Table II was verified via Python so that every lower bound is strictly floored and every upper bound is strictly ceiled at the printed $\varepsilon_1, \varepsilon_2$ values.
- **Novelty & literature check:** All 12 references in `references.bib` were verified via web search for exact author lists, titles, journal abbreviations, volumes, pages, and years. Specifically clarified that Theorem 6 addresses `arXiv:1706.04709v2` Theorem 3, (66)--(68) while citing the June 2019 journal publication metadata cleanly.
- **Standalone & Agentic T-IT formatting check:** Confirmed zero repository leakage, single-paragraph abstract ($\approx 218$ words, zero displayed equations, zero `\ref`/`\cite`), `\IEEEkeywords`, native `IEEEtran` theorems (no `amsthm`), `\thispagestyle{plain}`, verbatim Alphabet Inc. personal-capacity disclaimer in `\section*{Acknowledgment}`, `\texorpdfstring` on all math in section headings, and zero uncited BibTeX entries.
- **Issues identified & resolved during drafting:**
  1. Handled degenerate boundary cases $\sigma = 0$, $\varepsilon = 0$, and $\Delta = 0$ explicitly in the proof of Theorem 2(a)--(b) to eliminate division-by-zero edge cases.
  2. Strengthened Theorem 3(a) to the *uniform* bound $\limsup_{n\to\infty} \sup_{a \in S^{n-1}} (-n^{-1}\ln p_s(P_a)) \le I(s)$ (observing that all constants in the heavy-light decomposition depend only on $n, s, \eta_0$), making the mixture consequence Theorem 3(b) completely airtight without extra uniformity hypotheses.
  3. Recomputed Table II using strictly outward-rounded 5-decimal bounds evaluated at the exact printed $\varepsilon_1, \varepsilon_2$ values.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Audit)
- **Scope of independent verification:** Conducted a complete line-by-line mathematical, constant, edge-case, numerical, and primary-source audit of `main.tex`, `references.bib`, and `README.md` against `paper/MANUSCRIPT_STANDARDS.md`, complemented by an independent Python test suite checking:
  1. **Proposition 1:** Verified Caro--Wei + Jensen, duplicate-point adjacency, compactness-forced $p_s(P) > 0$, and attainment by $\Unif(\mathcal{C})$. Caught and fixed an inaccurate textbook chapter citation (`Ch.~3` $\to$ `Probabilistic Lens: Tur\'an's Theorem`, following Ch.~6 in Alon & Spencer, 4th ed., plus a one-line self-contained random-ordering verification).
  2. **Theorem 1 & Remark 1:** Verified finite-support strict positivity of $Q^*$, affine-constraint KKT/Lagrange duality without requiring full-rank support, $\lambda > 0$, exact Gaussian-mixture density ratio $K(x,y) = \E_G[h_G(x)h_G(y)]$, Tonelli--Jensen $\int f\,d\mu \le 1$, exact $d I(r)$ bound (tested numerically on rank-deficient 1D-in-$\R^3$ laws across $r \in \{0.05, 0.50, 0.95\}$), conditional-expectation quantization $L^2$ convergence (made explicit via cube centers + dominated convergence), lifting DPI, tightness, uniform integrability of $x \cdot y$, and weak l.s.c. of $\DKL$.
  3. **Lemma 1, Theorem 2 & Corollary 1:** Verified all three terms of $\sigma^2 = 8 m^\top C m + 2\sum \E\|U_i\|^4 + 4\sum_{i<j}\tr(C_i C_j)$ analytically and across 60 randomized non-centered non-isotropic overlapping Monte Carlo trials; verified the quadratic perturbation union bound ($2/\alpha^2 \le (6+4\sqrt{2})/\eta_2^2 < 12/\eta_2^2$), all four boundary cases ($\sigma = 0$, $\varepsilon = 0$, $\Delta = 0$), binary DPI, explicit constants in Theorem 2(b) and Corollary 1, and high-precision optimization of Remark 2's finite-$n$ values ($1.313587 < 1.31359$, $0.594362 < 0.59437$, $0.440290 < 0.44029$, all outward-rounded upward). Tightened the final sentence of Corollary 1's proof to apply~\eqref{eq:dichotomy} at excess $\gamma/2$ for all sufficiently large $n \ge \frac{8\ln 2}{\gamma}$ to handle $\liminf$ approach from below cleanly.
  4. **Lemma 2 & Theorem 3:** Verified $(x-y)^2 \le 2|\psi(x)-\psi(y)|$ for both same-sign and opposite-sign pairs, the empirical CDF $L^1$ identity, exact constant $4\sqrt{2}\|a\|_\infty$, and the orbit-stabilizer equivalence for both $P_a$ and $\tilde{P}_a$. **Caught and fixed a noisy Monte Carlo figure in Remark 3:** replaced the 2000-sample estimate `0.0688` with the exact closed-form identity $W_2^2(P_a, \Law(Z_a)) = 2\binom{n}{n/2}2^{-n} = \sqrt{8/(\pi n)}(1 - O(n^{-1}))$, which equals $0.07133$ at $n = 500$ and proves order-sharpness analytically. Verified Theorem 3(a)'s uniform $\sup_{a \in S^{n-1}}$ argument including large coordinates ($\|a\|_\infty \not\to 0$, e.g., $a = e_1$) via heavy-coordinate matching at cost $n^{-\eta_0^{-2}}$, Case 1 vs.\ Case 2 dominance, the $n'/n$ scaling step (now explicitly noted), signed-permutation cost $(2n)^{-\eta_0^{-2}}$, and Theorem 3(b)'s R\'enyi-2 diagonal collision bound.
  5. **Theorem 4 & Remark 4 (Linear Maps):** Verified radial Gaussianization $\DKL(\Law(RX)\|\gamma_n) = \DKL(P\|\sigma_{n-1})$, Talagrand $T_2(1/n)$ scaling, $\E[(R-1)^2] \le 2/n$, exact converse constants $c_0(s,\gamma)/48$ and $9/8$ (clarified optimal $W_2$ attainment and the trivial $\DKL = \infty$ case), Part (b)'s $\|\hat{v}-v\| = |1 - \|v\||$ identity everywhere including $v=0$, and verified Remark 4's non-orthogonal cross-term bound $4\sum_{i<j}\tr(C_i C_j) \le 2\|C\|_{\mathrm{op}}\tr(C) = O(1/n)$.
  6. **Theorem 5:** Verified $m_n$-dependent blocking (including $m_n = 0$), Berbee's coupling lemma total-variation normalization ($\Prob(Y \neq \tilde{Y}) = d_{\mathrm{TV}}$ without missing factor of 2), and made the auxiliary-randomization induction step explicit so mutual independence of $(\tilde{U}_1, \dots, \tilde{U}_K)$ is completely transparent. **Caught and fixed a finite-$n$ rounding slip in the Markov-chain example:** changed $B_n = \lfloor\sqrt{n}\rfloor$ to $B_n = \lceil\sqrt{n}\rceil$ so $(n/B_n)\beta_n(m_n) \le C n^{-3/2}$ holds literally without a floor overshoot.
  7. **Theorem 6, Table II & Remark 5:** Independently verified all cap-volume asymptotics, exact Chernoff reduction, uniform collapse bound, the exact $\pi/4$ calculation, and **every entry of Table II to 10 decimal places** (confirming all lower bounds are strictly floored and all upper bounds—including the tight $60^\circ$ entry $0.79991\% \le 0.80\%$—are strictly ceiled). Independently verified Remark 5's claim that $e^{-t D(x,y)}$ has nonnegative Maclaurin coefficients in $x \cdot y$, is positive definite and $O(n)$-invariant so its energy is minimized at $\sigma_{n-1}$ by Haar-averaging convexity, and yields $\sup_P J_n(P) = I(\cos\theta) + o(1)$.
- **Strongest Case for Rejection (Pass 2 Re-Assessment):** Re-examined all three objections from Round 1. Added a fourth scrutiny point: whether the combination of Theorem 6 (counterexample to an arXiv preprint) with Sections II--IV (barriers for weakly structured ensembles) is genuinely unified rather than two papers bolted together. Verdict: the unification is genuine and well-motivated—Theorem 6 explains *why* the tempting large-deviation/Chernoff shortcut fails despite $e^{-tD}$ being energy-minimized at $\sigma_{n-1}$, directly motivating the entropy-coupling architecture of Sections II--IV. Contribution depth solidly supports **Full-Paper Preprint** (`Novelty 4.5`, `Significance 4`, `Exposition 4.5`).
- **Disposition:** All analytical, numerical, citation, and standalone-compliance checks pass cleanly (`check_papers.py --strict-bib`: 0 errors; `stamp_paper_dates.py --check`: exit 0; abstract 217 words; zero repository leakage; zero `\qedhere`). Status remains **`major-update`** solely pending Lean 4 formalization of the numbered results (§1.6) and final PDF compilation check.

## Known Limitations / Fatal Weaknesses (if any)

- **Lean 4 formalization pending (§1.6):** The checked clauses and remaining proof obligations are recorded in the verification map. Complete numbered coverage is required for promotion to `t-it-ready`.
- **Chang *et al.* journal-version text:** Only `arXiv:1706.04709v2` (May 2018) and the June 2019 *IEEE T-IT* bibliographic metadata were inspected; `main.tex` accordingly restricts Theorem 6 explicitly to `arXiv:1706.04709v2` Theorem 3, (66)--(68).
- **Source scope checked for the Lean pass:** Condition (2) of Chang et al. v2 requires the diagonal to attain the distance minimum. Equation (65) requires uniformly bounded normalized distances. These hypotheses allow the radial pullback distance in Theorem 6. The journal's institutional record provides metadata and no full text. [Chang et al., arXiv:1706.04709v2, (2) and (65)–(68)](https://arxiv.org/pdf/1706.04709v2) [NYCU journal record](https://ir.lib.nycu.edu.tw/handle/11536/152351)
- **Remaining open mathematical frontiers:** General isotropic log-concave laws with $\DKL = \Theta(n)$, continuous exchangeable mixtures with $H_2 = \Theta(n)$, and high-KL structured codes remain open as recorded in Section VI.

## Concrete Next Steps

1. Formalize Proposition 1, Lemmas 1--2, and Theorems 1--6 in Lean 4 under `lean/InfoTheory/PaperProofs/`, verify with `lake build`, `lake env leanchecker`, and standard-axiom guards, and update the §1.6 mapping table above.
2. Compile `main.pdf` via `python3 scripts/check_papers.py --compile spherical-code-entropy-barriers` and confirm 0 errors, 0 undefined references/citations, 0 bookmark warnings, and 0 overfull hboxes.
3. Run coordinator verification of the Lean-to-paper correspondence (§1.6) and site rebuild before promoting to `t-it-ready`.
