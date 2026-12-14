---
paper: fix-free-kraft-extensions
title: "Two-Layer Exact 3/4-Kraft Extensions of Arbitrary Fix-Free Codes and an Arbitrarily Late Gap-Three Obstruction"
editorial_status: major-update
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Round 2 passed. The Lean package matches Theorems 1–5, Lemmas 1–3, and Proposition 1. Corollary 1 is verified from realized seeds and for the binary four-length family."
next_steps: "Complete the seed existence and spacing scope in the Corollary 1 verification map, then run the coordinator checks before promotion to t-it-ready."
tags: [fix-free-codes, three-quarters-conjecture, kraft-inequality, de-bruijn-graphs, variable-length-codes]
human_contributors: []
---

# Peer Review & Editorial Ledger: `fix-free-kraft-extensions`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` pending the full Lean scope of Corollary 1)
- **Preprint category:** `Full-Paper Preprint` — unites two distinct analytical engines (deterministic prefix--suffix overlap-matrix greedy block filling with exact quadratic minimization + $2 \times 2$ affine interpolation, and cyclic minimum-substring shifted windows paired with a de Bruijn shift-deficit bound), proves a sharp $q$-ary fixed-gap dichotomy isolating $K(C) = 1/2$, proves a matching arbitrarily late gap-three obstruction strictly below $3/4$ for every $k \ge 12$, and establishes unconditional exact-$3/4$ iterated families with four and arbitrarily many occupied lengths.
- **4-Axis *IEEE T-IT* Referee Scores (Round 2 Fresh-Context Adversarial Audit):**
  - **Correctness & Rigor:** `5/5` in the prose and mathematical audit. Formal validation of Corollary 1 remains partial under §1.6.
  - **Originality & Technical Novelty:** `4/5`
  - **Significance & Scope:** `4/5`
  - **Clarity, Conciseness & Exposition:** `4/5`
- **Standalone compliance:** Zero codebase/catalog leakage verified in Round 2 (abstract tightened from 303 to 247 words; supplementary-archive wording cleaned; zero forbidden internal paths or repo references).
- **Build check:** `python3 scripts/check_papers.py --compile fix-free-kraft-extensions --strict-bib` — `0 errors, 0 undefined refs/citations, 0 overfull hboxes` in Round 2.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could argue three weaknesses: (1) the unrestricted Ahlswede--Balkenhol--Khachatrian $3/4$-conjecture remains open; (2) Theorem 3's explicit binary adjacent-layer threshold $2m + 2 + 2^{14} m^4 (1 + \lceil\log_2 m\rceil)$ is large for small $m$ (e.g., $> 10^7$ at $m=4$), so concrete small instances like $(2,4,8,9)$ are not directly covered by Theorem 3's formula; and (3) two natural sub-regimes of two-layer extension remain open: intermediate overlap $1 < b < m$ ($2k - m < L < 2k - 1$) and binary gap $d = 2$ at $K(C) = 1/2$.

**Why the manuscript overcomes these objections:** Prior published exact-$3/4$ existence theorems cover at most three distinct codeword lengths (Congero--Zeger 2023) or require restrictive multiplicity/initial-mass or balanced-code assumptions. Here, Theorems 1–4 resolve arbitrary-code two-layer extension across both the broad $q$-ary shared-block window $3k/2 \le L \le 2k-m$ (no threshold growth beyond $k \ge 2m$), binary one-bit overlap $L = 2k-1$ ($k \ge 2m$), binary adjacent layers $L = k+1$ (explicit polynomial threshold even on the critical boundary $K(C) = 1/2$), and every off-critical fixed gap ($K(C) \neq 1/2$, including all odd $q \ge 3$). Crucially, Theorem 5 explains *structurally* why naive fixed-prefix induction cannot solve the full $3/4$-conjecture by constructing an explicit $32$-word length-$6$ code of Kraft sum $1/2$ that blocks $(k, k+3)$ below $3/4$ for *every* $k \ge 12$—directly complementing the positive dichotomy of Theorem 4. Combined with the unconditional multi-length families of Corollary 1, the contribution has genuine Full-Paper depth and lasting structural value.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1 (Residual-density and overlap-matrix identities) | `density_residual`, `density_residual_threeQuarters`, `exists_secondLayer_of_overlap`, `exists_secondLayer_of_half_le`, `density_overlap` | `MATCH` |
| Lemma 2 (Symmetric-matrix balanced selection) | `exists_balanced_capacity_matrix` | `MATCH` |
| Theorem 1 ($q$-ary $3k/2 \le L \le 2k-m$ extension) | `extendsBy_twoLayer` | `MATCH` |
| Theorem 2 (Binary one-bit overlap $L = 2k-1$) | `binary_oneBit_extension` | `MATCH` |
| Lemma 3 (Shift deficit and binary favorable density) | `transition_deficit_product`, `adjacentDeficit_product_le_favorable`, `binary_favorableEnds_bound` | `MATCH` |
| Proposition 1 (Cyclic shifted-window bound) | `cyclic_shifted_window_bound` | `MATCH` |
| Theorem 3 (Explicit binary adjacent-layer $L = k+1$) | `adjacentWindow`, `binary_adjacent_extension` | `MATCH` |
| Theorem 4 ($q$-ary fixed-gap dichotomy) | (a) `extendsBy_fixedGap_offCritical`, `extendsBy_fixedGap_of_odd_card`; (b) `extendsBy_fixedGap_of_half_kraft` | `MATCH` |
| Theorem 5 (32-word gap-three obstruction for all $k \ge 12$) | `binary_gapThree_obstruction`, `gapThreeCode_kraft` | `MATCH` |
| Corollary 1(a) (Binary iterated chains) | `binaryChain_realizable` proves the full iteration from the named hypothesis `CongeroZegerThreeLengthSeed`. `binaryChain_twoLength_realizable` proves the specialization to at most two seed lengths directly. | `MATCH (conditional on CITED Congero–Zeger 2023, Theorem 4.2.1 in the author reprint)` |
| Corollary 1(b) ($q$-ary four-length and iterated chains) | `finQaryChain_realizable`, `finQaryFourLength_realizable`. The two-length seed is proved directly by `twoLength_seed` and `twoLengthProfile_realizable`. A coordinatewise lower set of the prescribed cardinality has prefix–suffix overlap at least the square of its density by the four-functions theorem. | `MATCH` |

Lean declarations are in `InfoTheory.PaperProofs.FixFreeKraftExtensions` and its support modules. `ProfileChains` checks spacing against the maximum occupied length in the current profile. For example, starting with length $2$, the pair $(4,6)$ with counts $(1,0)$ leaves maximum $4$ and permits the next pair $(8,12)$. The empty profile uses the least positive length bound in the binary extension rules and starts directly with the two-length seed in the $q$-ary rules. The cited hypothesis of part (a) is the only remaining external premise for the whole corollary. The entry module, `ProfileChains`, and `TwoLengthSeed` passed locked build and kernel replay.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Ahlswede, Balkenhol & Khachatrian (1996) | Published *Proc. 1st INTAS Seminar*, pp. 20–33 | Verified bibliographic metadata | 3/4 conjecture & $1/2$ threshold |
| Harada & Kobayashi (1999) | Published *IEICE Trans. Fundamentals* E82-A(10):2121–2128 | [Publisher abstract](https://globals.ieice.org/en_transactions/fundamentals/10.1587/e82-a_10_2121/_p) | $\le 2$ distinct lengths over all $q \ge 2$ |
| Ye & Yeung (2001) | Published *IEEE T-IT* 47(1):72–87 | Verified primary metadata | Basic properties of fix-free codes |
| Yekhanin (2001, 2004) | Published *ISIT 2001* p. 284; *IEEE T-IT* 50(11):2815–2818 | Verified primary metadata | Multiplicity sufficient condition & universal $5/8$ bound |
| Kukorelly & Zeger (2005) | Published *IEEE T-IT* 51(10):3433–3444 | Verified primary metadata | Sufficient conditions for binary fix-free codes |
| Deppe & Schnettler (2005, 2006); Schnettler (2007) | Published *DMTCS Proc.* AE:111–116; *ISIT 2006* pp. 1482–1485 (`10.1109/ISIT.2006.262114`); `arXiv:0709.2598` | Verified via HAL/arXiv/IEEE records | Regular de Bruijn subgraphs & nearby-depth obstructions |
| Savari (2009); Savari, Tabatabaei Yazdi, Abedini & Khatri (2012) | Published *DCC 2009* pp. 3–12; *IEEE T-IT* 58(8):5112–5129 | Verified via DBLP/eScholarship record (corrected 2012 author order: Savari first) | Minimum-redundancy and optimal/achievable fix-free codes |
| Khosravifard, Halabian & Gulliver (2010) | Published *IEEE T-IT* 56(6):2920–2927 | Verified via DBLP record | $D$-ary Kraft-type sufficient condition |
| Aghajan & Khosravifard (2013) | Published *IEEE T-IT* 59(12):8182–8194 | Verified via IEEE/ResearchGate record (repositioned under exact-$3/4$ Yekhanin-constraint coverage) | 93.8% exact-$3/4$ coverage of Yekhanin's constraint |
| Congero & Zeger (2023) | Published *IEEE T-IT* 69(3):1452–1485, read in the author’s Chapter 4 reprint | [Congero’s UC San Diego dissertation](https://escholarship.org/content/qt7933q81d/qt7933q81d.pdf) | Theorem 4.2.1 in the reprint, binary $\le 3$ distinct lengths at $3/4$ |
| Gao & Shan (2026) | Unrefereed preprint `arXiv:2609.18237v2` (Sep. 2026) | `https://arxiv.org/abs/2609.18237` (not relied on for any theorem) | $q$-ary $\le 3$ lengths & overlap-matrix identity |

## Round-by-Round Review Log

### Round 1 (2026-12-07, Adversarial Audit + Pre-Drafting)
- **Mathematical correctness:** Audited all algebraic cases, boundary conditions, quadratic sign check, shifted-window rotation invariance, and gap-3 singleton shadow formula; re-ran `verify_shared_block_extension.py` and `verify_adjacent_pair_extension.py` (both exit 0).
- **Enhancements & fixes:** Added $K(C) \neq 1/2$ fixed-gap dichotomy (Theorem 4(a)), streamlined Proposition 1 via one-sided $\mathbb{P}(I=1, J=0) \le (d+w-1)/h$, made Corollary 1(b) 100% unconditional on published literature, corrected author name in ABK 1996 and DCC 2009 venue for Savari.

### Round 2 (2026-12-12, Independent Fresh-Context Adversarial Referee)
- **Independent re-verification:**
  - Audited every lemma, proposition, theorem, corollary, range constraint, and arithmetic step by hand:
    - Verified $3k/2 \le L \le 2k-m \iff m \le b \le k/2$ (forcing $k \ge 2m, d \ge m$), boundary cases $p=0$ and $M < 4$ ($b=m=1$), quadratic discriminant identity $4(1-3p)(1/2-p)^2(1-4p) - (-1+6p-7p^2)^2 = p((1-2p)(1-4p) - p^3) \ge 617p/27000 > 0$ on $(0, 7/30)$, and all coefficients $\ge 0$ on $[7/30, 1/4)$.
    - Verified Theorem 2 ($L = 2k-1$, $k \ge 2m$): integrality and positivity of $c_{ij} 2^k \ge 1$, affinity of $R_0 T_0 + R_1 T_1$ on $[B, u^2]$, and endpoint bound $J(U) \ge 2eu^2 \ge 2eu^2 - e^2$.
    - Verified Remark 1 numbers by hand ($\mathbb{E}[J(D)] = 1/18 < 1/16$).
    - Verified Lemma 3, Proposition 1 (exact disjointness $m+2d+h \le k-m$, cyclic tie-breaking uniformity of $P_1$, inclusion--exclusion identity), Theorem 3 constants ($\eta \le 1/(256m^4)$, $(3/4)^4/256 = (9/256)^2$), and Theorem 4 ($e^2 \ge 1/(4q^{2m})$ for $K(C) \neq 1/2$, odd $q$ impossibility, and $\eta \le q^{-2m}/j^2$ at $K(C) = 1/2$).
    - Verified Theorem 5 for all $k \ge 12$ across all $k \bmod 3$: period-3 forces both length-6 ends $x = (a_1, a_1)$ and $y = (b_2, b_2)$ to be diagonal pairs in $A$, forcing $a_1, b_2 \in \{4,5\}$ and blocking $6 + 6 - 1 = 11 > 10$ words, while non-period-3 blocks $\ge 5 + 5 = 10$ words, leaving $\le 2^{k+1} - 10 < 2^{k+1} - 9$.
  - Independently re-executed `attempts/fix-free-codes-three-quarters/code/verify_shared_block_extension.py` and `verify_adjacent_pair_extension.py` (both exit 0, reproducing every count cited in Remark 2).
  - Checked Dec 8–12 attempts in `attempts/fix-free-codes-three-quarters/` (exhaustive $L \le 11$ verification and universal $5/8 + 1/8192$ threshold): orthogonal to and consistent with this manuscript (both cite Theorem 5's obstruction as motivation).
- **Issues identified and fixed in Round 2:**
  1. **Tightened Abstract to §1.1 word limit:** Reduced abstract from 303 words to 247 words ($\le 250$-word limit) while preserving every quantitative bound and caveat.
  2. **Clarified asymptotic vs. finite-script scope for $(2,4,8,9)$:** Clarified in Section I and Section VI that Corollary 1 / Theorem 3 unconditionally realize the family $(h_0, h_0+2, k, k+1)$ for all $k$ above~\eqref{eq:adj-threshold}, while the concrete small instance $(2,4,8,9)$ is verified directly by the supplementary script (preventing any misreading that Theorem 3's explicit threshold covers $k = 8$).
  3. **Corrected bibliography author order & positioning:** Fixed `TabatabaeiYazdiEtAl2012` author order in `references.bib` to list `S. A. Savari` as first author (matching *IEEE T-IT* 58(8):5112–5129), and repositioned the citation to `AghajanKhosravifard2013` in Section I from sub-$3/4$ thresholds to exact-$3/4$ Yekhanin-constraint coverage.
  4. **Exposition & standalone cleanup:** Simplified $M q^L = q^b q^{2k-b} = q^{2k}$ in Theorem 1, replaced "companion repository" with "supplementary archive", updated `% PAPER-DATE` to `Draft of December~12, 2026`, and updated Acknowledgment.

## Known Limitations / Fatal Weaknesses (if any)

- The coordinator still needs to replay the Corollary 1 modules and check the scope of the Congero–Zeger premise for part (a).

## Concrete Next Steps

1. Link the corollary’s seed-existence results and verify the remaining iteration scope in the Lean package. If the seed results remain outside the package, word the verified corollary for already realized seeds and state the published seed consequences separately. For the present iteration definitions, specify that the next spacing bound is the second declared length of the preceding pair, including when its count is zero.
2. Re-run the coordinator checks (`check_papers.py --compile`, `stamp_paper_dates.py --check`, `verify_proof.py`) before promoting to `t-it-ready` (`paper_type: full-paper`).
