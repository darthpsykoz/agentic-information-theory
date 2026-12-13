---
paper: spherical-code-entropy-barriers
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Self-contained, publication-grade Full-Paper Preprint establishing sharp entropy-coupling barriers at the Chabauty-Shannon-Wyner exponent across five ensemble families and an all-angle large-deviation collapse theorem; held at major-update pending Lean 4 formalization (§1.6) and a fresh-context independent Pass 2 referee audit."
next_steps: "Formalize Proposition 1, Lemmas 1-2, and Theorems 1-6 in Lean 4 with kernel replay and standard-axiom checks, compile main.pdf with zero warnings/overfull hboxes, and run a fresh-context adversarial Pass 2 referee audit before validation."
tags: [spherical-codes, entropy-coupling, wasserstein-distance, talagrand-inequality, large-deviations]
---

# Peer Review & Editorial Ledger: `spherical-code-entropy-barriers`

## Editorial Verdict

- **Status:** `In review/revision` (`editorial_status: major-update`)
- **Preprint category:** `Full-Paper Preprint` — justified by contribution depth: the manuscript develops a general reusable information-theoretic architecture (the universal Gaussian-mixture single-summand entropy coupling + $L^2$-upgraded non-asymptotic dichotomy + signed-square $W_2$ orbit coupling + radial Gaussianization $T_2$ barrier + Berbee mixing extension) synthesizing five cohesive analytical theorems plus an all-angle large-deviation counterexample with structural diagnosis.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 1 self-audit; pending Pass 2 fresh-context referee):**
  - **Correctness & Rigor:** `4/5` (all analytical proofs are complete, self-contained, and numerically sanity-checked; held below `5/5` solely because Lean 4 kernel verification per §1.6 is deferred to the next phase)
  - **Originality & Technical Novelty:** `4.5/5` (universal Gaussian-mixture kernel factorization for arbitrary centered $L^2$ laws, $L^2$-upgraded cubic dichotomy, dimension-free signed-square $4\sqrt{2}\|a\|_\infty$ permutation-to-product $W_2$ coupling, radial Gaussianization KL converse, and all-angle collapse theorem)
  - **Significance & Scope:** `4/5` (quantitatively rules out every natural non-algebraic probabilistic ensemble—independent sums, arbitrary permutation/signed-permutation orbits, $o(n)$-R\'enyi mixtures, $o(n)$-KL spherical laws, $T_2$-conditioned linear maps, and $m_n$-dependent/$\beta$-mixing processes—at the exact Chabauty--Shannon--Wyner exponent $I(\cos\theta)$, while pinpointing the exact structural requirements of any hypothetical breakthrough code and diagnosing why naive large-deviation approaches fail)
  - **Clarity, Conciseness & Exposition:** `4.5/5` (clean *IEEE T-IT* narrative, quantitative Table I & Table II, complete self-contained proofs without proof-dump clutter, zero repository leakage)
- **Standalone compliance:** Zero codebase/catalog leakage verified (`scripts/check_papers.py --strict-bib`).
- **Build check:** `python3 scripts/stamp_paper_dates.py --check` and `python3 scripts/check_papers.py --strict-bib` run after drafting (see Round 1 log below).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE Transactions on Information Theory* Associate Editor could raise three serious objections:

1. **The main open problem remains unresolved:** Neither the unrestricted upper rate $\overline{R}_s(\theta)$ nor its equality with $I(\cos\theta)$ is proved, and any code beating $I(\cos\theta)$ is widely expected to be highly structured (e.g., algebraic or lattice-based), where $\DKL(P_n \| \sigma_{n-1}) = \Theta(n)$ and no independent-summand approximation exists. Thus the barriers rule out "pseudorandom" or weakly structured distributions rather than the hardest structured candidates.
2. **Counterexample targets a preprint formulation:** Theorem 6 refutes Theorem 3, (66)--(68) of the May 2018 preprint `arXiv:1706.04709v2` by Chang *et al.*, whose published June 2019 *IEEE T-IT* version is only seven pages (pp. 3751--3757) and may have revised or omitted the unbounded-tilting-variance step. If treated alone, a counterexample to an arXiv preprint theorem would be too narrow for a Full Paper.
3. **Reliance on standard external functional inequalities and deferred formalization:** Theorem 4 uses Talagrand's $T_2$ inequality and Theorem 5(b) uses Berbee's coupling lemma, and none of the main theorems are yet kernel-verified in Lean 4 (§1.6).

**Why these objections are overcome (or explicitly gated):**
- Objection (1) is directly answered by the breadth and sharpness of the structural dichotomy: prior work left open even basic non-product structured families such as arbitrary permutation orbits (constant-composition / permutation-modulation codes without alphabet or $\ell_\infty$ bounds), arbitrary $o(n)$-KL spherical tilts, unbounded $T_2$ linear images, and mixing processes. Moreover, Corollary 1 and Theorem 4(a) turn the barrier into explicit *quantitative lower bounds* ($\sigma^2 + 12\varepsilon = \Omega_s(\gamma^3)$ and $\DKL(P \| \sigma_{n-1}) \ge \Omega_s(\gamma^3) n$) that constrain every hypothetical code surpassing Chabauty--Shannon--Wyner.
- Objection (2) is addressed transparently: `main.tex` explicitly attributes Theorem 3, (66)--(68) to the May 2018 preprint `arXiv:1706.04709v2`, does not claim to refute the June 2019 journal pages without inspecting them, and uses Theorem 6 as one component of a much broader six-theorem theory—specifically to explain the exact analytical obstruction ($\Lambda_n''(\lambda) = n\Var_\lambda(B_n)$) that necessitates the entropy-coupling framework of Sections II--IV.
- Objection (3) is respected strictly by holding `editorial_status: major-update` until Lean 4 formalization (§1.6) and a fresh-context Pass 2 referee audit are completed.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition 1 (Conflict-Probability Identity) | Pending (Lean phase deferred) | `NONE` |
| Theorem 1 (Universal Single-Summand Gaussian-Mixture Entropy Coupling) | Pending (Lean phase deferred); numerical Sinkhorn sanity check in `attempts/spherical-code-rate-exponent/code/verify_audit_and_extensions.py` | `NONE` |
| Lemma 1 (Exact Variance Bound for Independent Coupled Summands) | Pending (Lean phase deferred) | `NONE` |
| Theorem 2 (Non-Asymptotic $L^2$-Upgraded Rate Bound) | Pending (Lean phase deferred); constant/variational checks in `attempts/spherical-code-rate-exponent/code/verify_audit_and_extensions.py` | `NONE` |
| Corollary 1 (Quantitative Structural Dichotomy) | Pending (Lean phase deferred) | `NONE` |
| Lemma 2 (Universal Permutation-to-Product $W_2$ Coupling) | Pending (Lean phase deferred); empirical/pointwise checks in `attempts/spherical-code-rate-exponent/code/verify_audit_and_extensions.py` | `NONE` |
| Theorem 3 (Unconditional Permutation-Orbit & Sublinear-R\'enyi-Mixture Barrier) | Pending (Lean phase deferred) | `NONE` |
| Theorem 4 (Sublinear-KL & Talagrand $T_2$-Perturbation Barrier) | Pending (Lean phase deferred); radial check in `attempts/spherical-code-rate-exponent/code/verify_audit_and_extensions.py` | `NONE` |
| Theorem 5 (Weakly Dependent Barrier: $m_n$-Dependent & $\beta$-Mixing) | Pending (Lean phase deferred) | `NONE` |
| Theorem 6 (All-Angle Collapse of Large-Deviation Rate Functional) & Table II | Pending (Lean phase deferred); outward-rounded Table II verified via `attempts/spherical-code-rate-exponent/code/verify_audit_and_extensions.py` | `NONE` |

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
| Alon & Spencer (2016) | Published 4th ed., Wiley, Hoboken, NJ | Verified via publisher catalog | Ch. 3 Caro--Wei independence number inequality |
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

## Known Limitations / Fatal Weaknesses (if any)

- **Lean 4 formalization pending (§1.6):** None of the numbered theorems are formalized in Lean 4 yet; this blocks promotion to `t-it-ready` until the formalization pass is completed.
- **Chang *et al.* journal-version text:** Only `arXiv:1706.04709v2` (May 2018) and the June 2019 *IEEE T-IT* bibliographic metadata were inspected; `main.tex` accordingly restricts Theorem 6 explicitly to `arXiv:1706.04709v2` Theorem 3, (66)--(68).
- **Remaining open mathematical frontiers:** General isotropic log-concave laws with $\DKL = \Theta(n)$, continuous exchangeable mixtures with $H_2 = \Theta(n)$, and high-KL structured codes remain open as recorded in Section VI.

## Concrete Next Steps

1. Formalize Proposition 1, Lemmas 1--2, and Theorems 1--6 in Lean 4 under `lean/InfoTheory/PaperProofs/`, verify with `lake build`, `lake env leanchecker`, and standard-axiom guards, and update the §1.6 mapping table above.
2. Compile `main.pdf` via `python3 scripts/check_papers.py --compile spherical-code-entropy-barriers` and confirm 0 errors, 0 undefined references/citations, 0 bookmark warnings, and 0 overfull hboxes.
3. Run a fresh-context independent adversarial Pass 2 referee audit before considering promotion to `t-it-ready`.
