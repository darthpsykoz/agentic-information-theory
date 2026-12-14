---
paper: strict-linear-iip-undecidability
title: "Undecidability of Strict Linear Information Inequalities, Exact Matroid-Face Penalties, and Uniform Hierarchy-Collapse Equivalences"
editorial_status: major-update
target_venue: "Full-Paper Preprint"
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Pass-2 mathematical, literature, and standalone-compliance referee sign-off complete (remains major-update solely per §1.6 Lean Gate awaiting StrictLinearIipUndecidability): all theorems, proofs, conditional-vs-unconditional boundaries, exact integer V_8 certificate, and primary-source citations verified clean."
next_steps: "Complete Lean 4 kernel verification (InfoTheory.PaperProofs.StrictLinearIipUndecidability), align every numbered result 1-to-1 with Lean declarations, and run coordinator verification (lake build, leanchecker, #print axioms, check_papers.py, stamp_paper_dates.py) before promotion to t-it-ready."
tags: [information-inequalities, entropy-cone, undecidability, matroids, vamos-matroid, zhang-yeung, arithmetical-hierarchy]
human_contributors: []
---

# Peer Review & Editorial Ledger: `strict-linear-iip-undecidability`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — Pass-2 mathematical, literature, and standalone-compliance referee sign-off **PASSED**; held at `major-update` under §1.6 pending the remaining coverage in the table)
- **Preprint category:** `Full-Paper Preprint` — delivers four interconnected, cohesive analytical advances: (i) the explicit purely Shannon-type matroid-face functional $P_M$ with dimension-free Hoffman stability $\|h - v_M\|_\infty \le r P_M(h)$; (ii) the exact disjoint-sum support-function identity $\mu_N(\sum_i P_i) = \min_i \mu_{n_i}(P_i)$ and unconditional computable reduction from rank-at-most-$3$ matroid almost-entropic non-membership conjunctions to $\mathsf{SIIP}_{\mathrm{Sh}} = \mathsf{UPP}$ (yielding undecidability conditioned transparently on Yashfe 2025); (iii) a uniform six-way arithmetical-hierarchy collapse equivalence via an explicit Boolean-lattice Möbius interior ball of radius $(2^n-1)^{-2}$; and (iv) an exact 208-term integer non-Shannon dual certificate proving $12 P_{V_8}(h) - H([8]) \ge 0$.
- **4-Axis *IEEE T-IT* Referee Scores (Round 2 Fresh-Context Adversarial Audit):**
  - **Correctness & Rigor:** `Pending Lean (§1.6)` — **Mathematical, exact-arithmetic, and primary-source audit PASSED (`5/5` on prose/math; held below `5/5` formal-validation bar solely pending Lean 4 kernel replay)**.
  - **Originality & Technical Novelty:** `5/5`
  - **Significance & Scope:** `4/5`
  - **Clarity, Conciseness & Exposition:** `4/5`
- **Standalone compliance:** Zero codebase/catalog leakage verified in Round 2 (abstract tightened to 231 words; supplementary-archive wording cleaned; zero forbidden internal paths or repo references).
- **Build check:** `python3 scripts/check_papers.py --compile strict-linear-iip-undecidability --strict-bib` — `0 errors, 0 undefined refs/citations, 0 overfull hboxes` in Round 2.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could advance three objections: (1) the weak Linear Information Inequality Problem ($\mathsf{IIP}$) itself remains open; (2) the headline undecidability of $\mathsf{SIIP}$, $\mathsf{UPP}$, and $\mathsf{Tight}_{\mathrm{Sh}}$ in Corollary 1 relies on Yashfe (2025, `arXiv:2509.06302`), an unrefereed preprint rather than a published journal theorem; and (3) parts of the six-way equivalence in Theorem 3(b) generalize standard convex-duality/computability equivalences to the uniform-in-$n$ setting.

**Why the manuscript overcomes these objections:** First, Theorems 1, 2(a)–(b), 3, and 4 and Lemmas 1–2 are **100% unconditional**, and the manuscript enforces crystal-clear separation between unconditional theorems and the explicitly conditioned Corollary 1 (including in Abstract, Introduction, Table I, and Corollary 1). Second, the dimension-free Hoffman stability bound $\|h - v_M\|_\infty \le r P_M(h)$ (Theorem 1), the exact disjoint-sum identity $\mu_N(\sum_i P_i) = \min_i \mu_{n_i}(P_i)$ (Theorem 2(a)), the explicit Möbius interior ball $r_0(n) = (2^n-1)^{-2}$ powering uniformity across all $n \ge 1$ (Lemma 2 and Theorem 3), the structural explanation of the sofic-group barrier to refuting weak $\mathsf{IIP}$ (Section VII-A), and the exact 208-term integer certificate for $12 P_{V_8}(h) - H([8]) \ge 0$ (Theorem 4) constitute genuine, standalone mathematical advances even independently of Yashfe (2025). The manuscript therefore comfortably clears the Full-Paper Preprint bar once Lean 4 formalization lands.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1 (`lem:trichotomy`, dual-cone trichotomy) | `dualCone_trichotomy` matches all three alternatives and the positive integral multiplier. | `MATCH` |
| Theorem 1 (`thm:face`, integer matroid penalty and Hoffman stability) | `pairing_integerMatroidPenalty`, `pairing_matroidPenalty`, `matroidPenalty_shannon`, `matroidPenalty_coeffL1_lower`, `pairing_matroidPenalty_rank`, `matroid_stability`, `matroidPenalty_zero_face`, `matroid_distance_bounds`, `matroidRank_not_almostEntropic_iff_support_pos`, `matroidRank_not_almostEntropic_iff_interior`, `matroidRank_not_almostEntropic_iff_penalty`, and `matroid_penalty_valid_not_shannon`. The results hold for every valid flat-basis selector, including the lexicographically first bases in the paper. | `MATCH` |
| Theorem 2(a) (`thm:disjoint`, disjoint-sum identity) | `support_disjointCoeffs`, `interior_disjointCoeffs`, `disjointCoeffs_shannon`, and `pairing_disjointCoeffs` for a finite disjoint partition. | `MATCH` |
| Theorem 2(b) (`thm:disjoint`, unconditional rank-at-most-three matroid reduction) | `zero_rank_almostEntropic` verifies the zero-rank branch. `compileTerms`, `prim_compileTerms`, `familyPenalty_spec`, `encodedDowlingTarget`, `joinCodes_shannon`, `joinCodes_strict`, and `SIIPSh_eq_UPP` verify the finite compiler and its decision equivalences when supplied with the simplified tables and their rank and penalty witnesses. The extraction of those tables from arbitrary input matroids and the low-rank and disconnected representability branches remain open. | `WEAKER` |
| Corollary 1 (`cor:undecidable`, conditional undecidability and unbounded penalties) | `encoded_dowling_manyOne`, `encoded_dowling_undecidability`, `encoded_dowling_not_decidable`, `encoded_dowling_no_computable_bound`, and `encoded_dowling_no_computable_arity_bound` prove the consequences for `DowlingFamilies` with its explicit source equivalence, computable simplification, and typed encoding witnesses. The passage from the unrefereed Yashfe source to this typed family remains open in Lean. Part (3) also explicitly assumes the published weak-validity co-r.e. result. | `WEAKER` (encoded conditional result) |
| Lemma 2 (`lem:mobius`, explicit Möbius interior ball) | `entropic_fairBitRay`, `entropyBarycenter_mem_slice`, `entropyBarycenter_closedBall_mem_convexHull`, and `fairBitVertices_convexHull_subset_slice`. The radius is $(2^n-1)^{-2}$, with the empty coordinate fixed to zero in Lean. | `MATCH` |
| Theorem 3(a) (`thm:collapse`, ACII penalty reductions) | `ACII_iff_manuscript_penalties` and `ConditionalCode.evaluate_combine` give the two equivalences on the Shannon-antecedent domain, with $m\ge1$, $\lambda\ge0$, and added coefficient $e_{[n]}$. | `MATCH` |
| Theorem 3(b), conditions (1)–(4) and (6), hierarchy bound, and two oracle jumps | `strict_hierarchy_six_way_of_ICALP2020`, `strict_sigmaTwo_of_ICALP2020`, `strict_exists_weak_query`, and `weak_forall_strict_query`. Those five conditions and the $\Sigma_2^0$ bound take `AboKhamisWeakValidity`, the single-atom consequence of the published ICALP 2020 Theorem 7. The two oracle jumps are unconditional. | `MATCH` (equivalences and $\Sigma_2^0$ bound conditional on `CITED` Abo Khamis–Kolaitis–Ngo–Suciu, 2020, Thm. 7) |
| Theorem 3(b)–(c), full hierarchy assertions and auxiliary covering cutoffs | `six_way_collapse_of_weak_computable` verifies that weak validity decidability implies the five matched properties and existence of ambient rational Hausdorff approximations. `acii_piTwo_of_effective_valid_antecedents` and `weak_undecidable_of_conditional_not_piTwo` give the complexity comparison for any computable family with valid antecedents. The global decidable Shannon-domain filter needed for the unpromised `ACII` predicate remains open in Lean. The checked Hausdorff approximation allows ambient rational output points. The printed condition (5) additionally requires every output point to belong to the normalized almost-entropic slice and states finite-law and finite-group cutoff equivalences. | `WEAKER` |
| Theorem 4(a) (`thm:vamos`, exact Vamós certificate) | `vamosCertificate_size_and_weight`, `vamosCertificate_rows_elemental`, `vamos_certificate_identity`, `vamos_coeffL1`, `vamos_inequality_rank`, `vamos_penalty_twelve`, `vamos_penalty_twelve_not_shannon`, `vamos_support_lower`, `vamos_ceiling_penalty_bound`, and `vamos_distance_lower`. The 207 elemental terms, Shannon multiplier sum $12{,}664$, exact integer functional, value $-4$, norm $465$, and distance $1/5580$ are kernel-verified. | `MATCH` |
| Theorem 4(b) (`thm:vamos`, Fano and non-Fano boundary witnesses) | `fano_entropic`, `nonFano_entropic`, `fano_certificate_counts`, `fano_normalized_mem_slice`, `fano_support_zero`, and `fano_coefficients_frontier` verify the finite-field witnesses and zero margins for both cases. | `MATCH` |

All declarations are under `InfoTheory.PaperProofs.StrictLinearIipUndecidability`. The entry and the touched `Matroid`, `EntropyInterior`, and `ManuscriptAlignment` support modules passed the locked targeted build and kernel replay. The entry checks all imported public theorems in the package namespace for standard axioms. The exact integer script `attempts/linear-information-inequality-decidability/code/verify_strict_iip_and_penalties.py` remains a separate reproducibility check. The published source for `AboKhamisWeakValidity` was checked in the proceedings PDF. Yashfe's arXiv v1 §7.2 confirms the source family consists of rank-three geometries, with a rank-four lift internal to the proof. The preprint remains an explicit mathematical dependency and does not enter the package as a discharged citation. [Abo Khamis et al., ICALP 2020, Theorem 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol168-icalp2020/LIPIcs.ICALP.2020.106/LIPIcs.ICALP.2020.106.pdf) [Yashfe, arXiv:2509.06302v1, §7.2](https://arxiv.org/html/2509.06302#S7.SS2)

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Yeung (1997) | Published *IEEE T-IT* 43(6):1924–1934 | Standard primary source | Linear information inequality framework, $\Gamma_n, \Gamma^*_n$ |
| Zhang & Yeung (1998) | Published *IEEE T-IT* 44(4):1440–1452 (cross-checked against Lean `Bridge.zhang_yeung_almostEntropic`) | Standard primary source + local Lean proof | Thm. 1: $2I(C;D) \le I(A;B) + I(A;CD) + 3I(C;D\mid A) + I(C;D\mid B)$ |
| Chan & Yeung (2002) | Published *IEEE T-IT* 48(7):1992–1995 | Standard primary source | Finite-group subgroup-index density in $\overline{\Gamma^*_n}$ |
| Matúš (2007) | Published *Proc. IEEE ISIT 2007*, Nice, pp. 41–44 | Verified primary metadata (`@inproceedings`) | Non-polyhedrality of $\overline{\Gamma^*_n}$ for $n \ge 4$ |
| Dougherty, Freiling & Zeger (2011) | Preprint `arXiv:1104.3602` | `https://arxiv.org/abs/1104.3602` | Non-Shannon inequalities in 4 variables |
| Abo Khamis, Kolaitis, Ngo & Suciu (2020) | Published *ICALP 2020*, LIPIcs 168:106:1–106:20 (`arXiv:2004.08783`) | Verified via Dagstuhl LIPIcs / arXiv record | Thm. 7 ($\mathrm{EBIC}(\mathcal{F}) \in \Pi_1^0$, hence $\mathsf{IIP} \in \Pi_1^0$), tight conditional constraints $\in \Pi_3^0$ |
| Li (2023) | Published *IEEE T-IT* 69(6):3493–3510 | Verified via IEEE/CUHK record (`10.1109/TIT.2023.3247570`) | Undecidability of conditional information inequalities & CI implication |
| Kühne & Yashfe (2026) | Published *Duke Math. J.* 175(8):1363–1451 | Verified via Project Euclid / HUJI record (`10.1215/00127094-2025-0047`) | Exact title (*On entropic and almost multilinear representability of matroids*), Thm. 2.11 (torsion-free sofic group with undecidable word problem) |
| Yashfe (2025) | Unrefereed preprint `arXiv:2509.06302` (Sep. 2025) | `https://arxiv.org/abs/2509.06302` | Exact title (*On the recognition problem for limits of entropy functions*), Thm. 1 & Sec. 7.2 (rank-3 partial Dowling geometries); explicitly conditioned throughout |

## Round-by-Round Review Log

### Round 1 (2026-12-07, Adversarial Audit + Pre-Drafting)
- **Mathematical correctness:** Audited Lemmas 1–2, Theorems 1–4, and Corollary 1; re-executed `verify_strict_iip_and_penalties.py` (exit 0, `0/255` integer residuals).
- **Issues resolved:** Separated unconditional Theorem 2(b) from conditional Corollary 1; fixed linear-representability scaling by $\log_2 q$; fixed Möbius cancellation display in Lemma 2; added explicit $\tilde h_i \in H_n$ normalization and closed-interval trisection boundary handling in Theorem 3; corrected Li (2023) start page to 3493.

### Round 2 (2026-12-12, Independent Fresh-Context Adversarial Referee)
- **Independent re-verification:**
  - Audited every theorem, lemma, proof step, quantifier, edge case ($r=1$, $r=0$, $n=1$, $c=0$, $S_m = \emptyset$), and algebraic identity line by line.
  - Independently hand-verified $\|P_{V_8}\|_1 = 65 + 260 + 130 + 5 + 5 = 465$, $\mathrm{ZY}(\operatorname{rank}_{V_8}) = -1$, $12 \cdot 465 = 5580$, and the Zhang–Yeung coefficients against `InfoTheory.Bridge.zhang_yeung_almostEntropic`.
  - Independently re-executed `attempts/linear-information-inequality-decidability/code/verify_strict_iip_and_penalties.py` (exit 0: `0/255` integer errors, `4 * ZY + 207` elemental Shannon terms with sum `12664`, total multiplier sum `12668`, Möbius inverse exact for $n=2,3,4,5$, $F_7/F_7^-$ realizations exact, disjoint-sum identity exact).
  - Checked recent Dec 8–12 attempts in `attempts/entropy-region-decidability/` (integer Ingleton frontier $R^* \in [8,14]$) and `attempts/linear-information-inequality-decidability/` (negative-coefficient fragments $\nu \le 2$): both are orthogonal to and fully consistent with this manuscript.
- **Critical & minor issues identified and fixed in Round 2:**
  1. **Removed fabricated citation (`Hannula2024`):** Primary-source verification revealed that M. Hannula did not publish "Entropic independence implication is undecidable" at PODS 2024; removed `Hannula2024` from `references.bib` and Section I.
  2. **Corrected two scrambled paper titles in `references.bib` & Section I:** Fixed `KuhneYashfe2026` title to *"On entropic and almost multilinear representability of matroids"* (and aligned Section I prose) and fixed `Yashfe2025` title to *"On the recognition problem for limits of entropy functions"*; also fixed BibTeX types for `Matus2007` (`@inproceedings`) and `DoughertyFreilingZeger2011` (`@misc`).
  3. **Fixed logical wording error in Abstract:** Changed "non-membership disjunctions" to "rank-at-most-$3$ matroid almost-entropic non-membership conjunctions" (matching $\forall i, \operatorname{rank}_{M_i} \notin \overline{\Gamma^*_{n_i}}$ in Theorem 2(b)), and trimmed the abstract from 258 to 231 words ($\le 250$-word §1.1 limit).
  4. **Explicit conditioning in Table I:** Annotated Rows 5 and 6 of Table I with `(cond. [Yashfe2025])` so conditional dependence is never visually omitted.
  5. **Fixed type mismatch in Theorem 3(a):** Changed `P \in C_n` to `P \in \Gamma_n^* \cap \Z^{2^n-1}` to match the definition of $\mathsf{ACII}$ and integer inputs of $\mathsf{IIP}/\mathsf{SIIP}$ (noting the semantic equivalence holds for any $P \in C_n \cap \Z^{2^n-1}$), and added the decidable LP check $P \in \Gamma_n^*$ for $\mathsf{ACII} \in \Pi_2^0$.
  6. **Fixed typo in Theorem 3(b) Test A prose:** Corrected `$\hat h(p_i) + \frac{1-\theta_i}{\theta_i}(\tilde h_i - \hat h(p_i))$` to `$h_{\mathrm{int},n} + \frac{1-\theta_i}{\theta_i}(\tilde h_i - \hat h(p_i))$` (matching the displayed equation directly below it), clarified the Hahn–Banach $+\varepsilon e_{[n]}$ perturbation in `(4) => (3)`, clarified inward pulling for $N_{\mathrm{law}}/N_{\mathrm{grp}}$ in `(2) => (5)`, and noted denominator clearing in `(6) => (4)`.
  7. **Polished edge cases in Theorem 2(b) and Corollary 1(3):** Handled $\operatorname{rank}(M_i) = 0$ prior to simplification (avoiding $\overline{\Gamma^*_0}$), required prime power $q \ge \max(2, n'_i)$, and clarified Corollary 1(3) on connected simple simplifications with $B(M) \in \mathbb{N}_{\ge 1}$.
  8. **Date stamp & standalone wording:** Updated `% PAPER-DATE` to `Draft of December~12, 2026`, replaced "companion repository" with "supplementary archive", and updated Acknowledgment.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for promotion (sole remaining gate):** The raw rank-at-most-three reduction and the remaining uniform hierarchy statements are listed as `WEAKER`. Corollary 1 has a checked encoded consequence with the additional source and encoding premises listed above.
- **Conditional dependence of Corollary 1:** Undecidability in Corollary 1 relies on Yashfe (2025, `arXiv:2509.06302`, unrefereed preprint); this is stated explicitly as a conditional assumption throughout.

## Concrete Next Steps

1. Formalize the remaining raw-matroid reduction and the inner rational Hausdorff approximations, uniform cutoffs, and global `ACII` domain filter described above.
2. Resolve the stated source and encoding dependencies in Corollary 1 before any promotion.
3. Re-run coordinator verification (`check_papers.py --compile`, `stamp_paper_dates.py --check`, `verify_proof.py`) before promoting to `t-it-ready` (`paper_type: full-paper`).
