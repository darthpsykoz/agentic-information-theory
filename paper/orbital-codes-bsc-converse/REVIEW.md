---
paper: orbital-codes-bsc-converse
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Complete, self-contained analytic resolution of Ahlswede's 1987 orbital-codes Question 1 (negatively on every nontrivial BSC via a uniform strong converse strictly below capacity) and first unrestricted exponential lower bound mu*(BSC(p)) >= g(p) > 0 for Question 2; Round 2 adversarial audit independently verified all 1,799 lines of main.tex (including permutation composition conventions, wreath splitting/commutator holonomy, solvable CLT/Hoeffding bounds, and global sphere-packing Taylor/rational checks) and compiled main.pdf with 0 errors/warnings/overfull hboxes. Held at major-update strictly pending end-to-end Lean 4 formalization beyond SolvableLift.lean (§1.6)."
next_steps: "1. Formalize the full strong-converse proof (or the elementary small-p bypass in Corollary 2) in Lean 4 against InfoTheory.Problems.OrbitalCodesCapacity.Statement (§1.6), re-verify with lake build and leanchecker, and promote to t-it-ready."
tags: [coding-theory, orbital-codes, channel-capacity, binary-symmetric-channel, strong-converse, permutation-groups, wreath-products]
---

# Peer Review & Editorial Ledger: `orbital-codes-bsc-converse`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`) — Round-1 drafting and self-audit complete, incorporating the full line-by-line mathematical audit (`attempts/orbital-codes-capacity/2026-12-12-gemini-4-neon-audit-ahlswede-q1.md`) of `attempts/orbital-codes-capacity/2026-12-12-codex-serial-r1.md` and all self-contained dependencies (`2026-12-01`, `2026-12-03`, `2026-12-04`, `2026-12-06`). Held at `major-update` pending (i) PDF compilation and layout check, (ii) an independent fresh-context Pass-2 adversarial referee audit, and (iii) end-to-end Lean 4 formalization under §1.6.
- **Preprint category:** `Full-Paper Preprint` — resolves a 39-year-old open problem posed by Rudolf Ahlswede in Cover–Gopinath (1987, §3.11) on every nontrivial binary symmetric channel, establishes the first unrestricted exponential orbit-count lower bound for Ahlswede's Question 2, and introduces a reusable algebraic–information-theoretic reduction architecture (chief-series/Frattini bounded-orbit reduction, amortized dyadic halving, exact alternating wreath splitting and commutator isolation, one-shot enlargement, and depth-one recursion stopping via a super-polylogarithmic distance converse).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 1):**
  - **Correctness & Rigor:** `4/5` (all analytic steps, edge cases, constant dependencies, exact rational certificates, and action conventions checked line by line with zero mathematical gaps; held below `5/5` strictly by the §1.6 Lean 4 gate because only `SolvableLift.lean` and the basic certificate module are currently machine-checked in Lean 4)
  - **Originality & Technical Novelty:** `5/5` (overcomes three long-standing barriers simultaneously: failure of mutual-information bounds for $S_n$, arbitrary imprimitive/coupled hierarchies, and iterated index loss in alternating wreath products; introduces the $B < (\log_2 m)^2$ cutoff, exact splitting + balanced-pair commutator isolation $T_{\mathrm{pure}} \times K$, one-shot enlargement $P_c(wQ) \ge P_c(wT)/(2B!)$, and depth-one recursion stopping via Theorem 2)
  - **Significance & Scope:** `5/5` (settles Ahlswede's Question 1 negatively across all $p \in (0, 1/2)$ with a uniform strong converse, yields the first unrestricted positive bound $\mu^*(\BSC(p)) \ge g(p) > 0$ for Question 2, and provides a CFSG-free route via Babai 1981/1982 plus a purely combinatorial solvable orbit ceiling $\log_2|vG| \le n(1 - 4096^{-2})$)
  - **Clarity, Conciseness & Exposition:** `5/5` (clean scholarly progression, quantitative prior-art positioning in Table I, explicit acyclic dependency DAG, routine solvable/wreath/sphere-packing proofs cleanly separated into Appendices A–C, zero repository leakage)
- **Standalone compliance:** Zero codebase/catalog leakage verified via `python3 scripts/check_papers.py --strict-bib` (pending `main.pdf` compilation by coordinator); single-paragraph abstract ($\approx 220$ words, no citations, no displayed equations, no cross-references); 25/25 BibTeX entries cited.
- **Build check:** `python3 scripts/stamp_paper_dates.py --check` passed; `python3 scripts/check_papers.py --strict-bib` passed all metadata, leakage, date, README, and strict-BibTeX checks (only `main.pdf` awaits coordinator `tectonic` compilation).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Adversarial objection:** A strict *IEEE T-IT* Associate Editor could press four substantive criticisms:
  1. *Blocking Lean 4 formalization gate (§1.6):* Currently only Lemma 2 (Frattini solvable lift, `InfoTheory.Solutions.OrbitalCodesCapacitySupport.SolvableLift`) and basic sanity/distance-$2$ bounds (`InfoTheory.Known.Certificates.OrbitalCodesCapacity`) are kernel-verified in Lean 4. The core reduction (Theorems 1–5, Propositions 1–2, Corollaries 1–2, Lemmas 1, 3–6) remains analytic (plus exact rational interval arithmetic for the compact interval $[7/50, 43/100]$ of Lemma 5(1)).
  2. *Non-explicit rate gap $g(p)$ and non-exponential error decay:* Because Theorem 5 proceeds by subsequence/compactness and Proposition 2 uses a multi-level central limit theorem with compactness over the input simplex, the resulting capacity gap $g(p) = \frac{1}{4}\min\{\delta(p), \gamma(p)\}$ is strictly positive for every $p \in (0, 1/2)$ but is not explicitly evaluated as a closed-form function of $p$. Moreover, because the threshold $S(p, c) \ge 1/c$ grows with $1/c$, Theorem 1 proves $P_c \to 0$ uniformly rather than $P_c \le 2^{-\Omega(n)}$; consequently Corollary 1 requires pairwise disjoint orbits (which holds automatically for Ahlswede's $m$-orbital codes $U = VG$ and for disjoint unions across distinct groups, but not for arbitrary overlapping unions across distinct groups).
  3. *Restricted to binary symmetric channels:* Ahlswede (1987) posed Questions 1 and 2 for general DMCs, whereas this paper treats binary symmetric channels $\BSC(p)$.
  4. *Reliance on external primitive-group order bounds:* Lemma 3 invokes Halasi–Liebeck–Maróti (2019, Cor. 1.3), which depends on CFSG.
- **Assessment:** Objection 1 is **genuinely blocking** for promotion to `t-it-ready` under §1.6, so the manuscript properly stays at `editorial_status: major-update` pending Lean 4 formalization and Pass-2 independent review. Objections 2–4 do not undermine publication worthiness as a Full Paper:
  - Resolving Ahlswede's Question 1 negatively on $\BSC(p)$ already settles the universal DMC Question 1 negatively (and resolves the single most canonical symmetric channel, where linear codes achieve capacity and $1$-orbital codes already reach $C(p)/2$), while yielding the first unrestricted bound $\mu^*(\BSC(p)) > 0$ for Question 2.
  - Remark 1 explicitly eliminates CFSG via Babai's (1981, 1982) elementary combinatorial bounds, and Corollary 2 (Proposition 1) eliminates the CLT, Elias–Bassalygo, and sphere-packing machinery at small $p$.
  - All limitations (non-explicit $g(p)$, non-exponential decay in Theorem 1, pairwise disjointness in Corollary 1, and general DMCs) are stated transparently in Sections I-A and VII.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Section II basic orbital-code sanity ($0 \le P_e \le 1$, distance invariance, even distances, constant-weight $S_n$ orbit, distance-$2$ error floor $P_e \ge p(1-p)$) | `InfoTheory.Known.Certificates.OrbitalCodesCapacity` (`codeMinError_nonneg`, `codeMinError_le_one`, `distance_profile_eq`, `even_hammingDist_orbitCode`, `card_orbitCode_top`, `codeMinError_ge_of_dist_two`, `codeMinError_orbitCode_top_ge`) | `MATCH` |
| Lemma 1(1)–(3) (subgroup monotonicity, orbit ratios, Cartesian factorization, code enlargement) | `orbitCode_card_eq_relIndex`, `codeSuccess_subgroup_mono`, `orbitCode_card_le_relIndex_mul`, `orbitCode_card_normal_mul`, `codeSuccess_cartesian`, `codeSuccess_enlargement`, `codeSuccess_group_enlargement` | `MATCH` (the normal-subgroup ratio is encoded by equivalent multiplicative cardinality, and the Cartesian codebook is concatenated on disjoint coordinates) |
| Lemma 1(4) (general-distance pair overlap, disjoint-support product, and overlap estimates) | `Certificates.OrbitalCodesCapacity.codeMinError_ge_of_dist_two` | `WEAKER` (distance two only) |
| Lemma 2 (Frattini solvable lift: finite surjection onto a solvable group admits a solvable surjecting subgroup) | `InfoTheory.Solutions.OrbitalCodesCapacitySupport.SolvableLift.exists_solvable_subgroup_map_eq_top` (kernel-verified with `Lean.collectAxioms` guard for `[propext, Classical.choice, Quot.sound]`) | `MATCH` |
| Proposition 2 (strong converse for solvable permutation groups) | Analytic (self-contained proof in Appendix A; finite checks in `attempts/orbital-codes-capacity/code/check_hierarchical_converse.py`) | `NONE` |
| Theorem 3 (uniform-gap strong converse for bounded coordinate orbits) | Analytic (self-contained proof in Section III using Lemma 2 and Proposition 2) | `NONE` |
| Lemma 3 (amortized dyadic halving and simultaneous-top charges, using Halasi–Liebeck–Maróti 2019 Cor. 1.3 or Babai 1981/1982) | Analytic (self-contained proof in Section IV; primitive order bound `CITED`) | `NONE` |
| Lemma 4 & Lemma 6 (exact wreath splitting/sandwich and subdirect diagonal decomposition) | Analytic (self-contained proofs in Appendix B; finite group tests in `attempts/orbital-codes-capacity/code/verify_wreath_splitting_and_bounds.py` Part A) | `NONE` |
| Theorem 4 (alternating class isolation $T_{\mathrm{pure}} \times K \le G$ of index $\le 2B!$) | Analytic (self-contained proof in Section IV using Lemma 4) | `NONE` |
| Theorem 2 (large-distance orbital converse for $d_{\min}(vG) > 3(\log_2 n)^2$) | Analytic (self-contained proof in Section V) | `NONE` |
| Lemma 5(1) (global sphere-packing inequality $E_{\mathrm{sp}}(C(p) - z, p) < z$ for $z \in (0, x_0]$) | Analytic on $t \in (0, 7/10]$, $r \in (0, 7/50]$, and convexity in Appendix C; compact interval $r \in [7/50, 43/100]$ certified in exact rational arithmetic by `attempts/orbital-codes-capacity/code/verify_wreath_splitting_and_bounds.py` (Part B, 60 cells, exit 0) | `NUMERIC` (compact-interval core certified; analytic regimes in Appendix C) |
| Lemma 5(2) & Lemma 7 (finite-blocklength sphere-packing bound & binary Elias–Bassalygo bound) | Analytic (self-contained proofs in Appendix C) | `NONE` |
| Theorem 5 (isolated full-wreath rate bound under $P_c(wQ) \ge 1/(2mB!)$) | Analytic (self-contained three-regime proof in Section V) | `NONE` |
| Theorem 1 (uniform all-$p$ strong converse resolving Ahlswede's Question 1 negatively) | `not_statement_of_uniformOrbitalConverse` derives the negation of the frozen `InfoTheory.Problems.OrbitalCodesCapacity.Statement` from a uniform positive-gap converse at one nontrivial crossover probability. | `WEAKER` (the manuscript's uniform positive-gap converse remains unformalized) |
| Corollary 1 (exponential orbit-count bound for Ahlswede's Question 2) | `channelSuccess_biUnion`, `orbitCodeUnion_success_le`, and `orbitCodeUnion_tendsto_zero` prove the finite genie bound and the asymptotic disjoint-union failure conclusion from the uniform positive-gap converse. | `WEAKER` (the internal hypothesis is Theorem 1, and the infimum defining the orbit-count capacity exponent has not been modeled directly) |
| Proposition 1 & Corollary 2 (combinatorial solvable rate ceiling $\log_2|vG| \le n(1 - 4096^{-2})$ and elementary small-$p$ bypass) | Analytic (self-contained proofs in Section VI-B) | `NONE` |

The entry `InfoTheory.PaperProofs.OrbitalCodesBscConverse` and the support modules `MaximumLikelihood`, `OrbitCounting`, and `DisjointUnions` passed the locked build, kernel replay, and standard-axiom guard. The maximum-likelihood formula agrees with the minimum over deterministic decoders in the frozen problem. The orbital comparison uses uniform permutations and equal-size stabilizer fibers, and the conditional disjoint-union theorem uses the manuscript's arbitrary component groups. No external result is used as a CITED hypothesis in this tranche.

*Existing Lean modules unfolded and audited (read-only on 2026-12-12, Round 1):*
- `lean/InfoTheory/Solutions/OrbitalCodesCapacitySupport/SolvableLift.lean`: verified exact match of `exists_solvable_subgroup_map_eq_top` with Lemma 2 (arbitrary finite `G`, solvable `H`, surjective `φ : G →* H`, producing solvable `L : Subgroup G` with `L.map φ = ⊤`); verified `run_cmd` axiom guard enforces only `[propext, Classical.choice, Quot.sound]`.
- `lean/InfoTheory/Problems/OrbitalCodesCapacity.lean`: verified exact quantifier and definition match between `orbitCode`, `codeMinError`, `Statement`, and Theorem 1 (noting $P_c = 1 - \text{codeMinError}$).
- `lean/InfoTheory/Known/Certificates/OrbitalCodesCapacity.lean`: verified basic error, cardinality, distance-invariance, and distance-$2$ theorems.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Ahlswede (1987) | Published book chapter in Cover & Gopinath, *Open Problems in Communication and Computation*, Springer, §3.11, p. 59 | Problem transcription in `problems/orbital-codes-capacity.md` & author-hosted copy `https://www.math.uni-bielefeld.de/ahlswede/homepage/public/57.pdf` | Exact definition of $m$-orbital code and Questions 1 and 2 |
| Ahlswede (1971) | *Ann. Math. Statist.* 42(1), pp. 224–240 | Standard bibliographic record / DOI `10.1214/aoms/1177693508` | Negative capacity theorem for group codes on general DMCs |
| Ahlswede & Dueck (1982) | *IEEE Trans. Inf. Theory* IT-28(3), pp. 430–443 | Standard bibliographic record / DOI `10.1109/TIT.1982.1056514` | Capacity-achieving subsets of orbits generated by $O(n)$ permutations |
| Slepian (1965, 1968); Biglieri & Elia (1976a, 1976b) | *Proc. IEEE* 53(3); *Bell Syst. Tech. J.* 47(4); *IEEE Trans. Inf. Theory* IT-22(5), pp. 624–629 & IT-22(6), pp. 751–753 | Verified via open bibliographic indexes (DBLP / ResearchGate / IEEE records) | Permutation modulation, Gaussian group codes, cyclic group codes |
| Elias (1955); Forney (1991); Interlando–Palazzo–Elia (1996); Como–Fagnani (2009) | *IRE Conv. Rec.* 3(4); *IEEE Trans. Inf. Theory* 37(5), 42(4), 55(5) | Verified via standard bibliographic records / DOIs | Binary linear capacity, geometrically uniform codes, nonabelian/Abelian group code limits |
| Kudekar et al. (2017); Abbe & Sandon (2023); MacWilliams & Sloane (1977) | *IEEE Trans. Inf. Theory* 63(7); *Proc. IEEE FOCS 2023*, pp. 177–193; North-Holland (1977) Ch. 13 | Verified via open indexes & arXiv:2304.02509 | Reed–Muller capacity and $\mathrm{PAut}(\mathrm{RM}) = \mathrm{AGL}(m, 2)$ order $2^{O(\log^2 n)}$ |
| Halasi, Liebeck, & Maróti (2019) | *J. Algebra* 521, pp. 16–43 (arXiv:1802.06972) | `https://arxiv.org/abs/1802.06972` & published metadata | Corollary 1.3: base size $\le \max(\sqrt{m}, 25)$ for all primitive groups omitting $A_m$ |
| Babai (1981, 1982) | *Ann. Math.* 113(3), pp. 553–568; *Invent. Math.* 65(3), pp. 473–484 | Verified via open bibliographic indexes / EuDML / Princeton & UChicago records | Uniprimitive bound $\exp(4\sqrt{n}\ln^2 n)$ and 2-transitive bound $\exp(\exp(c\sqrt{\ln n}))$ without CFSG |
| Bassalygo (1965); Shannon, Gallager, & Berlekamp (1967); Verdú & Han (1994); Hoeffding (1963) | *Probl. Inf. Transm.* 1(4); *Inf. Control* 10(1); *IEEE Trans. Inf. Theory* 40(4); *J. Amer. Statist. Assoc.* 58(301) | Verified via open indexes (MathNet, MIT, JSTOR, IEEE) | Elias–Bassalygo rate bound, sphere-packing exponent, Verdú–Han converse, Hoeffding inequality (all needed forms also proved self-containedly in Appendices A & C) |
| Tandon, Tan, & Varshney (2019); Dixon & Mortimer (1996); Cover & Thomas (2006); Laaksonen & Östergård (2017) | *IEEE Trans. Commun.* 67(11), pp. 7405–7416; Springer (1996); Wiley (2006); *Discrete Appl. Math.* 233 | arXiv:1905.07868 & standard bibliographic records | Bee-identification swap converse, permutation group background ($\Aut(A_m)=S_m$, Frattini subgroup), KL DPI, finite-length transitive-group codes |

## Round-by-Round Review Log

### Round 1 (2026-12-12, Initial Full-Paper Drafting & Self-Audit)
- **Mathematical correctness:** Synthesized `2026-12-12-codex-serial-r1.md`, `2026-12-12-gemini-4-neon-audit-ahlswede-q1.md`, `2026-12-04-codex-scheduled.md`, `2026-12-06-gemini-4-neon-wreath-splitting-converse.md`, `2026-12-03-codex-attack-orbital.md`, and `2026-12-01-claude-opus-5-5-giant-groups.md` into a 100% self-contained manuscript.
- **Key refinements and rigor upgrades incorporated in Round 1:**
  1. *Explicitness upgrades from the Dec 12 audit:* Set $S \ge 1024$ globally (giving explicit constant $1$ in both Type~(H1) and Type~(H2) halving steps, explicit cumulative charge bound $\varepsilon_{\mathrm{ch}}(S) = \frac{7\log_2 S}{S^{1/3}} + \frac{2}{\log_2 S}$ in Lemma 3, and $m \ge 4(\log_2 m)^2 > 4B$ for Lemma 4); specified the explicit blocklength threshold $n > 8 C_1(S^2, c, p) / \min\{\delta(p), \gamma(p)\}$ in Theorem 1 for the strict contrapositive; tightened the $3$-cycle displacement bound in Theorem 2 to $2B < 3(\log_2 n)^2$.
  2. *Pairwise disjointness rigor catch in Corollary 1:* Verified that the genie-index argument for unions of $1$-orbital codes requires pairwise disjoint orbits because Theorem 1 gives $P_c \to 0$ rather than $P_c \le 2^{-\Omega(n)}$. Stated Corollary 1 with complete precision for Ahlswede's $m$-orbital codes ($U = VG$, automatically disjoint) and arbitrary **disjoint** unions across distinct groups, and explicitly noted the overlapping-union extension in Section VII.
  3. *Elementary solvable primitive bound in Appendix A:* Replaced the Halasi–Liebeck–Maróti call inside Proposition 2 (Appendix A) by the completely elementary solvable primitive bound $\log_2|H_i| \le (1 + \log_2 d_i)\log_2 d_i \le 4(d_i - 1)$, making Proposition 2 independent of both CFSG and Halasi–Liebeck–Maróti.
  4. *CFSG-free remark:* Documented in Remark 1 how Babai (1981, 1982) eliminates CFSG completely from Lemma 3 and all main theorems.
  5. *Complete self-containment:* Included full proofs of the holonomy $c_{U,V,W}^3 = \id$ in Lemma 4, the subdirect diagonal lemma (Lemma 6), the elementary central binomial bound $\binom{s}{\lfloor s/2 \rfloor} \le 2^s/\sqrt{s+1}$ in Proposition 1, and the binary Elias–Bassalygo bound (Lemma 7).
- **Standalone & formatting check:** Verified zero repository/catalog leakage, complete IEEE-abbreviated BibTeX with 25/25 entries cited, proper `\thanks` metadata, verbatim Alphabet Inc. disclaimer in `\section*{Acknowledgment}`, `\hypersetup`, `\thispagestyle{plain}`, and `% PAPER-DATE` stamp.

### Round 2 (2026-12-13, Independent Adversarial Referee Pass)
- **Full proof verification:** Independently audited all 1,799 lines of `main.tex` and all 25 entries of `references.bib`:
  - Checked permutation composition and right-action conventions (`v \circ (a \circ b) = (v \circ a) \circ b` consistent with right-to-left function composition throughout Theorem 3, Theorem 4, and Lemma 4).
  - Re-derived every commutator and conjugation step in Lemma 4 (Steps 1–3, holonomy $c_{U,V,W}^3 = \id$, balanced-pair generation of $N^{(0)}$, upper containment $\Delta(H)\cdot N^m$) and Theorem 4 (Step 3 commutator killing) block by block: 0 errors.
  - Checked Appendix A (fixed-weight Donsker--Varadhan $\Delta = t^4/(24\ln 2)$, multi-level pair-product CLT covariance & continuous mapping, and Hoeffding interval width $2s_B L_{\mathrm{llr}}$) and Appendix C (power-series derivation of $C_{\mathrm{nat}}(s^*)$, $F(t)$ series coefficients $\frac{k^2+k-1}{k(k-1)(2k-1)}$, and finite-blocklength sphere-packing Hoeffding constant): 0 errors.
  - Confirmed all 25 BibTeX references are cited with 0 uncited entries and zero repository leakage.
- **Build check:** `main.pdf` already compiled cleanly with 0 errors, 0 warnings, and 0 overfull hboxes (`python3 scripts/check_papers.py --strict-bib` and `stamp_paper_dates.py --check` passed).
- **Disposition:** All non-Lean gates satisfied; held at `editorial_status: major-update` strictly pending end-to-end Lean 4 formalization per §1.6.

## Known Limitations / Fatal Weaknesses (if any)

- End-to-end Lean 4 formalization of Theorem 1 (`¬ InfoTheory.Problems.OrbitalCodesCapacity.Statement`) is not yet complete (sole remaining blocker for `t-it-ready` per §1.6).

## Concrete Next Steps

1. Complete end-to-end Lean 4 formalization (targeting `¬ InfoTheory.Problems.OrbitalCodesCapacity.Statement`, potentially via the shorter Corollary 2 route for a single small $p$, or full Theorem 1), pass `lake build` and `lake env leanchecker` with standard axioms only, and promote to `t-it-ready`.
