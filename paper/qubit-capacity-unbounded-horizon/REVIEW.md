---
paper: qubit-capacity-unbounded-horizon
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: quantum-info
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Pass-2 independent adversarial review verified all proofs, constants, outward rounding, and primary-source citations (fixing a Leditzky et al. 2023 venue mismatch, Table I attribution, and Winter 2016 credit); held at major-update solely by the §1.6 Lean gate pending formalization of FamilyBounds and auxiliary lemmas."
next_steps: "1. Formalize Lemmas 2-3 and Theorem 1 (the remaining short-block premise for FamilyBounds), plus Proposition 1, Lemma 4, Theorem 4, and Proposition 2 in Lean 4 to obtain an unconditional kernel-checked disproof of InfoTheory.Problems.QuantumCapacitySingleLetter.Statement. 2. Coordinator re-verification of lake build, leanchecker, and standard-axiom guards before promotion to t-it-ready."
tags: [quantum-capacity, coherent-information, regularization-horizon, pauli-channels, superadditivity, log-determinant-expansion]
---

# Peer Review & Editorial Ledger: `qubit-capacity-unbounded-horizon`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`) — held strictly by the §1.6 Lean 4 verification gate while all mathematical, expository, formatting, and literature checks pass after Pass-2 fixes.
- **Preprint category:** `Full-Paper Preprint` — resolves the longstanding fixed-dimension uniform regularization question for quantum capacity across all dimension pairs $(d_1, d_2)$ (proving the complete dichotomy: a uniform finite exact horizon exists iff $\min(d_1, d_2) = 1$) via a new, reusable uniform log-determinant closed-walk converse paired with a purity-based mixing-penalty bound and posterior flip-probability vertex split, achieving the tight $\Theta(\delta^{-2})$ scaling on the biased qubit Pauli family and an explicit $\Omega(1/\eta)$ uniform approximate-horizon lower bound $K_{d_1,d_2}(\eta) > \frac{7}{500}\cdot 2^{-35}/\eta > 4.07\times 10^{-13}/\eta$.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 2 independent fresh-context adversarial review):**
  - **Correctness & Rigor:** `4/5` (every theorem, lemma, proposition, constant, outward-rounding step, and primary-source citation audited line by line with zero mathematical gaps; held below `5/5` strictly by the §1.6 Lean gate because the short-block converse in Lemmas 2–3 and Theorem 1 and auxiliary results Proposition 1, Lemma 4, Theorem 4, Proposition 2 still need full Lean proofs)
  - **Originality & Technical Novelty:** `5/5` (resolves fixed-dimension uniform regularization for qubit channels via a new uniform log-determinant closed-walk converse that avoids both $\min_x d_x$ dependence and $2^k$ truncation losses, paired with a purity-based mixing penalty and posterior flip-probability vertex split)
  - **Significance & Scope:** `5/5` (settles the complete fixed-dimension horizon dichotomy for all $(d_1, d_2)$, establishes an explicit $\Omega(1/\eta)$ lower bound on $K_{d_1,d_2}(\eta)$ and divergent superadditivity ratios at every fixed $k$, and diagnoses the exact pure-input slack obstruction $\Dnat(A\|D)>0$ to proving $Q^{(k)}=0$)
  - **Clarity, Conciseness & Exposition:** `5/5` (well-paced proof roadmap, accurate quantitative positioning table, routine operating-point arithmetic isolated in Appendix A, honest Lean scope in Remark 3, zero repository leakage, and clean 0-warning compilation after Pass-2 bibliographic and precision fixes)
- **Standalone compliance:** Zero repository/catalog leakage verified (`python3 scripts/check_papers.py --compile qubit-capacity-unbounded-horizon --strict-bib`).
- **Build check:** `python3 scripts/check_papers.py --compile qubit-capacity-unbounded-horizon --strict-bib` — 0 errors, 0 undefined refs/citations, 0 bookmark warnings, 0 overfull hboxes for `qubit-capacity-unbounded-horizon`; `python3 scripts/stamp_paper_dates.py --check` passes cleanly.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Adversarial objection:** A demanding *IEEE T-IT* Associate Editor could press four objections:
  1. *Incomplete Lean 4 formalization (blocking under §1.6):* Although the mixing-penalty inequality (`QubitMixingPenalty`) and the conditional quantitative deductions (`QubitUniformHorizon`, `QubitUniformHorizonSharp`) are kernel-verified, the mathematical heart of the paper—the two-matrix strong-subadditivity reduction (Lemma 2), the uniform log-determinant closed-walk expansion (Lemma 3), and the posterior vertex-split converse (Theorem 1)—still enters Lean as an unproved short-block estimate. The repetition-code achievability bound (Theorem 2) supplies the capacity component of `FamilyBounds` in the tuned family. Under §1.6, a manuscript with unformalized core theorems cannot be validated as `t-it-ready`.
  2. *Weaker separation than Cubitt et al. (2015) and no single-channel infinite-regularization witness:* Cubitt et al. achieved strict vanishing $Q^{(n)} = 0 < Q$ (albeit with dimension growing super-exponentially in $n$), whereas the present paper proves only a uniform scale separation $Q^{(k)} = O(z^2\ln(1/z)) \ll \delta^2 = \Theta(Q)$ and explicitly concedes via Proposition 2 that the two-matrix reduction has strictly positive slack $\Dnat(A\|D) > 0$ even on $|0^k\rangle$. Furthermore, the theorem constructs a family $\{\calN_{\delta_k,8}\}_{k\ge 1}$ rather than a single fixed-dimensional channel with $\frac{1}{k}Q^{(k)}(\calN) < Q(\calN)$ for all $k$, and does not settle algorithmic computability of $Q$.
  3. *Small explicit constant in $K_{d_1,d_2}(\eta)$:* Even after tuning to $\gamma=8$, the uniform approximate-horizon lower bound constant $\frac{7}{500}\cdot 2^{-35} \approx 4.07\times 10^{-13}$ is tiny because the credit condition forces $1/u \gtrsim e^{2\gamma}$.
  4. *Relatively elementary achievability side:* The repetition-code lower bound (Theorem 2) is classical/standard for biased Pauli channels; virtually all technical novelty resides in the short-block converse.
- **Assessment:** Objection 1 is **genuinely blocking** under §1.6 and requires holding the manuscript at `editorial_status: major-update` until `FamilyBounds` and the auxiliary propositions/lemmas are formally proved in Lean 4. Objections 2–4, however, are **mathematically overcome**:
  - Resolving whether a uniform finite regularization horizon exists at fixed dimension—especially for qubit-to-qubit channels $(2,2)$—has been open since DiVincenzo–Shor–Smolin (1998) and was explicitly left open by Cubitt et al. (2015).
  - Replacing exact vanishing $Q^{(k)}=0$ with a uniform $O(z^2\ln(1/z))$ short-block converse is precisely the conceptual mechanism that escapes the no-cloning / growing-shield barrier of Cubitt et al., and Proposition 2 adds genuine structural insight by explaining *why* $Z$-pinching prevents certifying $Q^{(k)}=0$.
  - The $\Omega(1/\eta)$ order of $K_{d_1,d_2}(\eta)$ is tight for the $\Theta(\delta^{-2})$ scaling of the biased Pauli family (Theorem 3(3)), and the tuned $\gamma=8$ constant improves by 45 orders of magnitude over the initial $\gamma=20$ baseline.
  - Once Lean 4 formalization clears Objection 1, the manuscript clearly merits `Verified Full-Paper Preprint` (`t-it-ready` / `full-paper`).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Unfolded core definitions verified (read-only audit on 2026-12-12): `InfoTheory.Core.Quantum` (`DensityMatrix`, `vonNeumannEntropy`, `QuantumChannel`, `coherentInfoN`, `coherentInfoRegN`, `quantumCapacity`) and `InfoTheory.Bridge.Quantum` (`pureState`) match Section II of `main.tex` identically (entropy in bits, $I_c$ via complementary-channel purification symmetry, $Q^{(n)}/n$ as `coherentInfoRegN`, $Q = \sup_{n\ge 1} Q^{(n)}/n$ as `quantumCapacity`).

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition 1 (`prop:approx-horizon-exists`, finiteness of $K_{d_1,d_2}(\eta)$) | Analytic (Dini's theorem + Leung–Smith 2009 / Winter 2016 / Shirokov 2017) | `NONE` |
| Lemma 1 (`lem:mixing-penalty`, $S(\tau) \ge \theta \log_2(1/u)$) | `InfoTheory.PaperProofs.QubitMixingPenalty.vonNeumannEntropy_ge_overlap_deficit` and `entropy_of_small_tail` (in `QubitMixingPenaltySupport/SpectralEntropy.lean`) | `MATCH` |
| Lemma 2 (`lem:two-matrix`, $I_{c,\mathrm{nat}} \le S_{\mathrm{nat}}(B) - S_{\mathrm{nat}}(A) - L$) | Analytic (tested numerically against Kraus $I_c$ in `attempts/quantum-capacity-single-letter/code/opus_review_2026_12_12.py`, Parts A1–A2) | `NONE` |
| Lemma 3 (`lem:logdet-expansion`, uniform log-det walk bound) | Analytic (tested numerically in `check_uniform_expansion.py` and `opus_review_2026_12_12.py`, Part A3) | `NONE` |
| Theorem 1 (`thm:converse`, uniform short-block converse) | Analytic; enters as upper-bound hypothesis in `InfoTheory.PaperProofs.QubitUniformHorizonSharp.FamilyBounds` (and `QubitUniformHorizon.FamilyBounds`) | `NONE` |
| Theorem 2 (`thm:achievability`, repetition-code lower bound) | `InfoTheory.PaperProofs.QubitUniformHorizonSharp.repetition_coherentInfo_lower`, `repetition_rate_lower`, `tuned_repetition_rate`, and `baseline_repetition_rate`. The declarations `biasedPauli_apply`, `constantXWord_apply`, and `xRepetitionState_mat` identify the channel and the X-basis repetition input. | `MATCH` |
| Theorem 3 (`thm:horizon-qubit`, operating-point bound, gap, $K(\eta)$, scaling, ratio) | Conditional on `FamilyBounds`: `InfoTheory.PaperProofs.QubitUniformHorizonSharp.converseBound_at_z₀`, `exists_gap`, `horizon_gt_inverse_error`, `not_statement` (and baseline $\gamma=20$ in `InfoTheory.PaperProofs.QubitUniformHorizon`); Part 1 for $1\le j<k$ and Parts 3–4 are analytic corollaries of monotonicity of $\Phi(z)/z$. In the tuned package, `familyBounds_of_tunedShortBlockBounds` discharges the capacity premise from Theorem 2(1). | `WEAKER` ($j=k$ gap, $K(\eta)$, and `not_statement` remain conditional on the short-block converse) |
| Lemma 4 (`lem:padding`, dimension padding) | Analytic (isometric embedding + strong subadditivity / convexity of $-S(R|B^n)$) | `NONE` |
| Theorem 4 (`thm:dimension-dichotomy`, complete $(d_1,d_2)$ dichotomy) | Analytic extension of Theorem 3 via Lemma 4 ($\min(d_1,d_2) = 1$ trivial; $\min(d_1,d_2) \ge 2$ via padding) | `NONE` |
| Proposition 2 (`prop:obstruction`, strict pure-input slack at $|0^k\rangle$) | Analytic (Klein's inequality on $\Dnat(A\|D)>0$; checked numerically in `opus_review_2026_12_12.py`, Part B) | `NONE` |

*Lean module audit:*
- `lean/InfoTheory/PaperProofs/QubitMixingPenalty.lean` (+ `QubitMixingPenaltySupport/SpectralEntropy.lean`): proves `vonNeumannEntropy_ge_overlap_deficit` and `entropy_of_small_tail` with standard-axiom `run_cmd` guard. Exact match to Lemma 1.
- `lean/InfoTheory/PaperProofs/QubitUniformHorizon.lean`: proves `exists_gap`, `horizon_gt_inverse_error`, `not_statement` conditional on `FamilyBounds` ($\gamma=20$, $z_0=e^{-128}$) with standard-axiom `run_cmd` guard. Matches Table II baseline and Appendix A.2.
- `lean/InfoTheory/PaperProofs/QubitUniformHorizonSharpSupport/RepetitionBounds.lean`: proves Theorem 2 for the physical biased Pauli channel and explicitly identifies the product of plus or minus kets. The tuned bound and the channel correspondence are guarded in the owning `QubitUniformHorizonSharp` entry module.
- `lean/InfoTheory/PaperProofs/QubitUniformHorizonSharp.lean`: proves `converseBound_at_z₀`, `exists_gap`, `horizon_gt_inverse_error`, `not_statement` conditional on `FamilyBounds` ($\gamma=8$, $u=2^{-24}$, $z_0=2^{-33}$) with standard-axiom `run_cmd` guard. Matches eq.~\eqref{eq:phi-z0}, Theorem 3(1) at $j=k$, Theorem 3(2), and nonexistence of a uniform qubit horizon.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Lloyd (1997); Shor (2002); Devetak (2005) | Published bibliographic metadata / standard LSD quantum capacity theorem | *Phys. Rev. A* 55, 1613; MSRI 2002; *IEEE Trans. Inf. Theory* 51, 44 | Regularized coherent information formula $Q = \lim_{n\to\infty} Q^{(n)}/n$ |
| DiVincenzo–Shor–Smolin (1998) | Published metadata (*Phys. Rev. A* 57, 830–839) | `https://doi.org/10.1103/PhysRevA.57.830` | $Q^{(5)}/5 > Q^{(1)}$ for qubit depolarizing channel |
| Devetak–Shor (2005) | Published metadata (*Commun. Math. Phys.* 256, 287–303) | `https://doi.org/10.1007/s00220-005-1317-6` | Additivity $Q = Q^{(1)}$ for degradable channels |
| Smith–Smolin (2007); Fern–Whaley (2008) | Published metadata (*Phys. Rev. Lett.* 98, 030501; *Phys. Rev. A* 78, 062335) | `https://doi.org/10.1103/PhysRevLett.98.030501` | Degenerate repetition codes for Pauli channels |
| Smith–Yard (2008); Hastings (2009) | Published metadata (*Science* 321, 1812; *Nature Phys.* 5, 255) | `https://doi.org/10.1126/science.1162242` | Superactivation of zero-capacity channels; classical Holevo superadditivity |
| Wolf–Pérez-García (2007) | Published metadata (*Phys. Rev. A* 75, 012303) | `https://doi.org/10.1103/PhysRevA.75.012303` | Quantum capacity computability and small-environment context |
| Leung–Smith (2009) | Published metadata (*Commun. Math. Phys.* 292, 201–215) + arXiv:0810.4931 (verified Pass 2, 2026-12-12) | `https://arxiv.org/abs/0810.4931` | Hybrid continuity method for $Q$ and $Q^{(n)}/n$ in diamond norm |
| Cubitt et al. (2015) | Published *Nature Commun.* 6, 6739 + arXiv:1408.5115 (verified Pass 2, 2026-12-12) | `https://doi.org/10.1038/ncomms7739` | Growing-dimension $Q^{(n)} = 0 < Q$ construction; fixed dimension open |
| Winter (2016) | Published metadata (*Commun. Math. Phys.* 347(1), 291–313) + arXiv:1507.07775 (verified Pass 2, 2026-12-12) | `https://doi.org/10.1007/s00220-016-2609-8` | Tight uniform conditional-entropy continuity bound $2\varepsilon\log_2 d_A + (1+\varepsilon)h_2(\varepsilon/(1+\varepsilon))$ |
| Shirokov (2017) | Published metadata (*J. Math. Phys.* 58(10), 102202) + arXiv:1512.09047 (verified Pass 2, 2026-12-12) | `https://doi.org/10.1063/1.4987135` | Tight uniform continuity bounds for QCMI and quantum channel capacities refining Leung–Smith |
| Leditzky–Leung–Smith (2018) | Published metadata (*Phys. Rev. Lett.* 121(16), 160501) + arXiv:1806.08327 (verified Pass 2, 2026-12-12) | `https://doi.org/10.1103/PhysRevLett.121.160501` | Qubit dephrasure channel $(2,3)$ showing $Q^{(2)}/2 > Q^{(1)}$ |
| Bausch–Leditzky (2021) | Published metadata (*SIAM J. Comput.* 50(4), 1410–1460) + arXiv:1910.00471 (verified Pass 2, 2026-12-12) | `https://doi.org/10.1137/20M1337375` | Error thresholds and graph-state codes for biased Pauli noise |
| Siddhu (2021) | Published metadata (*Nature Commun.* 12, 5750) + arXiv:2003.10367 (verified Pass 2, 2026-12-12) | `https://doi.org/10.1038/s41467-021-25954-0` | Entropic singularities and low-noise nonadditivity |
| Leditzky et al. (2023) | Published metadata (*Phys. Rev. Lett.* 130(20), 200801, May 2023) + arXiv:2202.08377 (corrected in Pass 2, 2026-12-12) | `https://doi.org/10.1103/PhysRevLett.130.200801` | Generic nonadditivity of quantum capacity in simple (platypus) channels |
| Bhattacharyya–Mehta–Zhao (2026) | arXiv:2601.22471v3 (Mar. 2026; verified Pass 2, 2026-12-12) | `https://arxiv.org/abs/2601.22471` | QMA-hardness of quantum capacity and uncomputability of restricted entanglement-assisted zero-error capacity |
| Lieb–Ruskai (1973); Hoeffding (1963); Cover–Thomas (2006) | Standard foundational references | *J. Math. Phys.* 14, 1938; *JASA* 58, 13; Wiley 2006 | Strong subadditivity, Hoeffding bound, binary Fano inequality |

## Round-by-Round Review Log

### Round 1 (2026-12-12, drafting & self-audit pass)
- **Mathematical correctness:** Synthesized the repaired uniform log-determinant short-block converse (`2026-12-11-codex-three.md`) and sharp-constant parameter retuning and pure-input obstruction (`2026-12-12-claude-opus-5-5-converse-review-sharp-constants.md`), omitting entirely the flawed Dec 6 pinching inference (and instead documenting why $S(\tau) \ge h_2(\theta)$ fails in Remark 1). Verified every proof step independently, noted the slightly sharper credit condition $\ln(1/u)(1-u) \ge 2\gamma$, verified strict monotonicity of $\Phi(z)/z$ to obtain the uniform gap simultaneously for all $1 \le j \le k$, and checked every outward-rounded constant in Python.
- **Novelty & literature check:** Confirmed author names and titles for primary sources and positioned quantitatively against Cubitt et al. (2015) and prior Pauli/low-dimensional nonadditivity literature in Table I.
- **Standalone & formatting check:** Audited `main.tex` and `references.bib` against `paper/MANUSCRIPT_STANDARDS.md`; wrapped math in Appendix A subsection titles using `\texorpdfstring`; documented Lean 4 verification scope honestly in Remark 3 and the verification map, holding status at `major-update`.

### Round 2 (2026-12-12, independent fresh-context adversarial referee pass)
- **Line-by-line mathematical audit:** Independently checked every proof step, domain hypothesis, sign, boundary case ($k=1$, $a_x=1$, $b_x=0$, $P_x=0$, $a=b$ in $W(a,b)$, pure inputs), and numerical inequality across Proposition 1, Lemmas 1–4, Theorems 1–4, Proposition 2, and Appendix A. Re-verified in Python:
  - $E = \frac{2}{3}e^{9/2} + \frac{1}{4}e^8 + \frac{1}{2}e^{25/2} + 1 = 134974.894\dots < 134975 < 1.35\times 10^5 < 10^6$;
  - Tuned operating point ($\gamma=8, A=2, u=2^{-24}, z_0=2^{-33}$): $h_2(e^{-4}) = 0.131876 < 0.1324$, $h_2((2+2^{-20})/8) = 0.811278 < 0.8113$, $(1-0.1324-0.8113)/(2+2^{-20}) = 0.028150 > 0.0281 > 7/250$, credit $24(\ln 2)(1-2^{-24}) = 16.6355 > 16.635 > 16$, $\Phi(z_0)/z_0 \le 0.0018274 < 0.00183 < 0.002426 < (\ln 2)\cdot 7/2000$, and $(7/500)\cdot 2^{-35} = 4.074536\dots\times 10^{-13} > 4.07\times 10^{-13}$ (outward-rounded down);
  - Baseline operating point ($\gamma=20, A=2, u=e^{-46}, z_0=e^{-128}$): $h_2(0.11)=0.499916 < 0.500$, $10^6\cdot 2^{-32} + 4\cdot 2^{-32}\cdot 209/160 = 0.0002328 \le 1/144 \le (\ln 2)/72$, and $e^{-128}/72 = 3.5725\dots\times 10^{-58} > 3.57\times 10^{-58}$;
  - Remark 2 minimum threshold check: $h_2(e^{-2A})+h_2(A/\gamma)<1$ indeed requires $\gamma > 6.8727$.
- **Paper-to-Lean audit (read-only):** Unfolded `InfoTheory.Core.Quantum` (`vonNeumannEntropy`, `QuantumChannel`, `coherentInfoN`, `coherentInfoRegN`, `quantumCapacity`), `InfoTheory.Bridge.Quantum` (`pureState`), `InfoTheory.Problems.QuantumCapacitySingleLetter.Statement`, and all three `PaperProofs` modules (`QubitMixingPenalty`, `QubitUniformHorizon`, `QubitUniformHorizonSharp`). Confirmed exact correspondence for Lemma 1 (`MATCH`) and conditional Theorem 3 declarations (`WEAKER` pending `FamilyBounds`), and confirmed Remark 3 accurately reports the exact formalization boundary.
- **Issues identified & fixed directly in `main.tex`, `references.bib`, and `REVIEW.md`:**
  1. **Critical bibliographic mismatch fixed (`LeditzkyEtAl2023`):** Round 1 paired the title *"Generic nonadditivity of quantum capacity in simple channels"* with the journal/volume/pages of its companion paper (*IEEE Trans. Inf. Theory* 69(6), 3825–3849, *"The Platypus of the Quantum Channel Zoo"*). Corrected `references.bib` and `REVIEW.md` to *Phys. Rev. Lett.* **130**, no. 20, 200801 (May 2023, DOI `10.1103/PhysRevLett.130.200801`).
  2. **Table I & Section I accuracy fixed:** Replaced the misleading Table I entry `"Leditzky et al. (2023) | Small fixed | Generic Q^{(n)}/n > Q^{(1)} | Finite k fails"` (which conflated two-channel platypus nonadditivity with single-channel finite-block failure) with `Bausch--Leditzky (2021)` (`(2,2)`, biased Pauli graph codes, $k(2,2)>1$), and refined the corresponding prose in Section I (including tightening the description of Bhattacharyya–Mehta–Zhao 2026).
  3. **Continuity-bound attribution fixed:** Proposition 1 previously attributed the tight conditional-entropy continuity bound solely to Shirokov (2017). Added `Winter2016` (*Commun. Math. Phys.* 347(1), 291–313, Oct. 2016) to `references.bib` and updated Section I and Proposition 1 to cite Leung–Smith (2009), Winter (2016), and Shirokov (2017) accurately.
  4. **Mathematical precision polish:** Clarified $U^j \coloneqq (U,\dots,U)$ in Theorem 2's proof; made $\frac{1}{j}Q^{(j)}$ explicit in Theorem 2(1)–(2) so Theorem 3(3)'s citation is immediate; tightened the purification-level retraction identity $(\id_R\otimes\calR^{\otimes n})(|\tilde{\psi}\rangle\langle\tilde{\psi}|)=|\psi\rangle\langle\psi|$ in Lemma 4's proof; added the $a/0\coloneqq+\infty$ convention explicitly in Theorem 4(2); changed baseline `approx 3.57e-58/eta` to outward-rounded `> 3.57e-58/eta` in Table II and Appendix A.2; and corrected the stale "Lemma 5" mention in `REVIEW.md` `next_steps`.
- **Disposition:** All mathematical, bibliographic, formatting, and standalone checks pass cleanly. Held at `editorial_status: major-update` strictly per §1.6 Lean gate until `FamilyBounds` and the remaining auxiliary results are formalized in Lean 4.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for `t-it-ready`:** The short-block converse (Lemmas 2–3 and Theorem 1) and auxiliary results (Proposition 1, Lemma 4, Theorem 4, Proposition 2) still need full Lean proofs.
- **Mathematical limitations (explicitly disclosed in Section V):** Does not establish strict vanishing $Q^{(k)} = 0 < Q$ at fixed dimension (and Proposition 2 explains why the two-matrix reduction cannot), does not exhibit a single channel requiring infinite regularization, and does not resolve algorithmic computability of $Q$.

## Concrete Next Steps

1. Formalize the short-block converse (Lemmas 2–3 and Theorem 1) plus Proposition 1, Lemma 4, Theorem 4, and Proposition 2 in Lean 4 so that `not_statement` becomes an unconditional kernel-verified disproof in `lean/InfoTheory/Solutions/QuantumCapacitySingleLetter.lean`.
2. Coordinator re-verifies every backing Lean module (`lake build`, `lake env leanchecker`, standard-axiom checks), promotes `REVIEW.md` to `t-it-ready` / `full-paper`, runs `python3 scripts/stamp_paper_dates.py --compile` and `python3 scripts/check_papers.py --compile qubit-capacity-unbounded-horizon --strict-bib`, registers the slug in `build.py`, and rebuilds the publication site.
