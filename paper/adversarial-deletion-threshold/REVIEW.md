---
paper: adversarial-deletion-threshold
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 4
last_reviewed: 2026-12-13
verdict_summary: "Round 4 fresh-context referee audited Section VI (Lemma 7, Proposition 3, Lemmas 8-11, Proposition 4, proof of Theorem 2) and Appendix B line by line with independent 60-digit arithmetic and found no mathematical gap; the two-ended pair bound delta* <= (165+4sqrt5)/356 < 0.488608 and the q-ary bound 1-(191-4sqrt5)/(178q) stand; a strong Full-Paper advance held at major-update solely for the Lean 4 gate (no numbered result is Lean-backed)."
next_steps: "(1) Formalize in Lean 4 under lean/InfoTheory/PaperProofs/ with standard-axiom guards and leanchecker, starting with the finite/combinatorial statements (Lemmas 1, 2, 7, the identities inside Lemmas 9-11, Lemma 12), then Propositions 1-4 and Theorems 1-4. (2) Optional exposition: make c_circ in Lemma 11 explicit and consider trimming Sections IV-V now that the j=2 clock is only a remark. (3) Final paper-to-Lean correspondence pass and coordinator kernel re-run before any t-it-ready promotion."
tags: [coding-theory, deletion-codes, edit-distance, list-decoding, zero-rate-threshold, two-ended-matching]
---

# Peer Review & Editorial Ledger: `adversarial-deletion-threshold`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`). Round 3 (2026-12-13) folded in the two-ended pair bound; Round 4 (2026-12-13, fresh-context referee) audited Section VI and Appendix B line by line and found no gap. Held at `major-update` solely for Lean 4 formalization per §1.6.
- **Preprint category:** `Full-Paper Preprint`. Contribution-depth justification: a cohesive analytic framework (multi-progression token-demand regularity for sliding deficits — now in a middle-interval form and an all-subinterval multi-threshold form with a $\sqrt{\rho}$ density potential; maximal-scale deficit cutoff with variable reservations; a deterministic leader-rotating clock for $j \ge 3$ words; and a two-ended matching for pairs) that widens the binary unique-decoding gap below $1/2$ from $10^{-36}/900 \approx 1.11 \times 10^{-39}$ to $(13-4\sqrt5)/356 > 0.01139$ (more than 36 orders of magnitude), gives explicit fixed-list thresholds below $1/2$ and $1-1/q$ for every fixed $L$, and answers the Guruswami–He–Li list-size divergence question.
- **4-Axis Scores (`1–5`, Round 4, fresh-context referee; Round-3 self-scores were 4/5/5/4):**
  - **Correctness & Rigor:** `4/5` (Round 4 found no mathematical gap in Section VI, Appendix B, or the revised Theorems 3–4/Corollary 1; capped below 5 only because no numbered result is Lean-backed, §1.6)
  - **Originality & Technical Novelty:** `4/5` (the two-ended matching and the $\sqrt{\rho}$ density potential are new; the regularity engine is an adaptation of the Guruswami–He–Li entropy-telescoping/Pinsker paradigm, and the $q$-ary step is their projection)
  - **Significance & Scope:** `5/5` (binary gap enlarged by a further factor 8.57 to $>0.0114$; $q$-ary unique-decoding thresholds $0.659072$ ($q=3$) and $0.744304$ ($q=4$); fixed-list thresholds for all $L$)
  - **Clarity, Conciseness & Exposition:** `4/5` (Section VI has a good roadmap and an explicit order of limits, and every error term can be re-derived from the text; but 42 single-column pages, $O_\circ(\cdot)$ hides the constant $c_\circ$ of Lemma 11, and Sections IV–V now serve only $j \ge 3$)
- **Standalone compliance:** zero repository leakage (keyword scan of `main.tex` in Round 3: only the standard `\thanks`/Acknowledgment agent disclosure and "supplementary script" wording).
- **Build check (Round 4, re-run):** `check_papers.py --compile adversarial-deletion-threshold` — 0 errors, 0 undefined refs/citations, 0 overfull hboxes (42 pp.); `stamp_paper_dates.py --check` exit 0. **Build check (Round 3):** `python3 scripts/check_papers.py --compile adversarial-deletion-threshold` (and with `--strict-bib`) — 0 errors for this paper (0 undefined refs/citations, 0 overfull hboxes); `python3 scripts/stamp_paper_dates.py --check` — exit 0.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could press five concrete objections:
1. **Unfulfilled Lean 4 formalization gate (blocking here):** none of the 4 theorems, 1 corollary, 5 propositions, or 12 lemmas is formalized in Lean 4; under §1.6 the manuscript cannot be validated as `t-it-ready`.
2. **Unrefereed new core argument (resolved in Round 4):** Theorem 2 rests on Section VI. The Round-4 fresh-context referee audited the manuscript text line by line (log below) and found no gap. A residual objection is that $A(\varepsilon)$ and $n_0(\varepsilon)$ are not explicit: they pass through the compactness constant $\chi_l$, an enumeration of the rationals, and an unspecified $c_\circ$. This is legitimate for a zero-rate statement but less explicit than Theorem 1.
3. **Wide remaining gap to $\sqrt{2}-1$:** the open interval is now $(\sqrt2-1, 0.488608)$. Both alignments use one deficit scale per block, and a float scan (Remark 2, not a proof) suggests that the two-ended argument cannot go much beyond $r \approx 0.0228$ by retuning the cutoff alone.
4. **Quasipolynomial code-size bounds:** like Guruswami–He–Li, the entropy telescoping produces $2^{(\log n)^{A}}$ bounds, and for $L=1$ the exponent $A(\delta)$ blows up as $\delta \downarrow \delta_1$ (the bound is stated for $\delta > \delta_1$ only).
5. **Slow list-size growth and borrowed $q$-ary reduction:** the list-size lower bound is sub-logarithmic in $1/\varepsilon$, the two-ended trick does not extend to $j \ge 3$ (open problem 2), and the $q$-ary extension reuses the GHL two-symbol projection.

**Assessment (Round 4):** Only objection 1 is blocking; it keeps the paper at `major-update`. Objection 2 is resolved. Objections 3–5 are candidly stated in the manuscript (Section VIII, Remark 2) and do not undermine a Full Paper: the two-ended matching is a new, reusable mechanism that removes the follower-drift barrier quantified by Proposition 5, and it improves the best explicit unique-decoding bound by a further factor of about 8.5.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

The declarations use `InfoTheory.PaperProofs.AdversarialDeletionThreshold`, with supporting proofs in `AdversarialDeletionThresholdSupport.TwoEndedScalars`, `AdversarialDeletionThresholdSupport.SlidingDeficit`, `AdversarialDeletionThresholdSupport.PrefixShortening`, `AdversarialDeletionThresholdSupport.NestedPairing`, `AdversarialDeletionThresholdSupport.OperationalRate`, `AdversarialDeletionThresholdSupport.PairTraversal`, `AdversarialDeletionThresholdSupport.PairExtraction`, `AdversarialDeletionThresholdSupport.RegularityPotentials`, `AdversarialDeletionThresholdSupport.SubintervalDeficit`, `AdversarialDeletionThresholdSupport.PairSignature`, `AdversarialDeletionThresholdSupport.PairSignatureCount`, `AdversarialDeletionThresholdSupport.PairSignaturePigeonhole`, `AdversarialDeletionThresholdSupport.PhaseExcess`, `AdversarialDeletionThresholdSupport.PairDirect`, `AdversarialDeletionThresholdSupport.PairRegularWord`, `AdversarialDeletionThresholdSupport.PairSignatureActual`, `AdversarialDeletionThresholdSupport.PairSignatureClassActual`, `AdversarialDeletionThresholdSupport.PairMain`, `AdversarialDeletionThresholdSupport.PairUniqueShortening`, `AdversarialDeletionThresholdSupport.MultiDirectMean`, `AdversarialDeletionThresholdSupport.MultiDirectActual`, `AdversarialDeletionThresholdSupport.MultiSchedule`, and `AdversarialDeletionThresholdSupport.MultiClock`. The entry and support modules build and pass kernel replay. The standard-axiom guard in the entry module covers the listed declarations. The preceding Round-4 assessment predates these ledger updates. Whole numbered unconditional coverage is 13 of 22. Theorem 3 still requires the fixed-list-size assertions.

| Stated result in `main.tex` (Round-3 numbering) | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Parametric multi-word LCS bound, single-ended clock) | Pending Lean formalization; local inequalities and finite virtual-clock checks in `attempts/edit-distance-code-capacity/code/scheduled_1212_windows.py` | `NONE` |
| Theorem 2 (Two-ended pair bound, $r_2 = (13-4\sqrt5)/178$) | `adversarial_deletion_twoEnded_pair` proves the printed lower bound on the actual finite binary LCS for every real $\varepsilon>0$ and all sufficiently large lengths. `adversarial_deletion_twoEnded_witness` gives the actual common subsequence. `pairWord_exists_regular_depth` and `pairActualSignature_depthSlots` construct and count the signatures on normalized, padded binary words. `pairActualSignature_common_header`, `pairActualBlockRecord_common`, and `pairWordBadWidth_le` identify the equal word and block fields and give the exceptional low-density plus remainder width bound $4M/l$. `pairDistinct_of_actual_signatureClass` puts these estimates and Proposition 4 together on the actual signature class and reverses the majority flip. | `MATCH` |
| Theorem 2, selection of the largest-class witness | `exists_pairSignatureClass_eventually` | `MATCH` (assuming the block lists satisfy the manuscript’s depth bound, Lean finds a class of at least $l$ words in each family above $2^{(\log n)^{2l^6 2^l+3}}$, uniformly for all sufficiently large lengths.) |
| Theorem 2, final concatenation and extraction of two distinct words | `pairDistinct_of_regular_signature` uses Proposition 4 to supply all actual good-block expectations, then invokes `pairSignatureClass_mean_bound` and `pairDistinct_of_paper_stage_mean` on the selected regular signature class. | `MATCH` (conditional only on the class and its recorded block data satisfying the paper’s regularity and total exceptional-width estimates. The combined expectation and diagonal removal use the actual binary subwords, with $\theta=\varepsilon/4$ and $l\ge 8/\varepsilon$.) |
| Theorem 3 (Admissibility of the explicit parameters for every $j\ge 3$) | `listParameters` | `MATCH` |
| Theorem 3(1) for $L=1$ and Theorem 3(2) (Binary unique decoding) | `adversarial_deletion_binary_unique_threshold` proves the printed eventual quasipolynomial bound for every $\delta \in (\delta_1,1]$, zero rate, $\delta^*\le \delta_1=(165+4\sqrt 5)/356<0.488608$, and $\gamma_2=(13-4\sqrt 5)/356>0.01139$. The exact integer rounding and the rate limit apply to the actual maximum deletion code size. | `MATCH` |
| Theorem 3(1) for $L\ge2$ (Fixed list size) | `binaryFixedList_operationalConsequence` proves the quasipolynomial bound with a single exponent and blocklength threshold for all $\delta\in[\delta_L,1]$, zero rate on that interval, and $\delta_L^*\le\delta_L<1/2$, from `FixedListCommonSubsequenceBound`. `binaryList_operationalZeroRate` combines this implication with the unconditional unique-decoding bound. | `WEAKER` (The exact single-ended multiletter common-subsequence statement in Theorem 1 remains open in Lean.) |
| Theorem 3(1), rounding and zero-rate transfer | `nat_sub_floor_le_of_common_length`, `commonSubsequence_card_le_of_listDecodable`, `maxDeletionListSize_le_of_commonSubsequence`, `zeroDeletionListRate_of_quasipolynomial`. The exact integer-floor and list-size reductions, including the closed endpoint when the LCS premise holds, and the limiting rate of a quasipolynomial bound are proved directly. | `MATCH` (reduction only) |
| Theorem 3 item 3 (Exact scalar margin limit) | `listMarginAsymptotic` proves $j^2\gamma_j^{1/j}\to 1/2$ for the paper’s explicit sequence at $j\ge3$. | `MATCH` |
| Theorem 3 item 3 (Operational list-size divergence) | `positiveBinaryRate_listSizeLowerBound` proves the printed asymptotic inequality for every fixed positive coefficient below $1/2$ from the exact zero-rate premise above $1/2-\gamma_{L+1}$. | `WEAKER` (the operational threshold from the manuscript's common-subsequence assertions remains open) |
| Theorem 3 item 3 (Logarithmic inversion) | `logDeletionMarginAsymptotic` and `listSizeLowerBound_of_margin` prove the logarithmic asymptotic and the exact eventual lower bound from $\gamma_j\le\varepsilon$, uniformly over integer $j\ge2$. Finite small indices use the positive minimum of the exact margins. | `MATCH` (scalar inversion only) |
| Corollary 1 for $L=1$ (Binary prefix-shortening rate upper bound) | `adversarial_deletion_binary_unique_shortening` proves $R_1(\delta)\le 1-\delta/\delta_1$ on the whole closed interval $[0,\delta_1]$, using the checked binary unique-decoding consequence. | `MATCH` |
| Corollary 1 for $L\ge2$ (Prefix-shortening rate upper bound) | `removeCommonPrefix`, `maxDeletionListSize_le_prefix_factor`, `deletionListRate_le_prefix`, and `deletionListRate_le_threshold_line`. The finite prefix count, code-size inequality, normalization, and limit from above at the threshold are checked for any finite alphabet. | `WEAKER` (The zero-rate premise at fixed list sizes at least two requires Theorem 1.) |
| Theorem 4 ($q$-ary thresholds, shortening, and list-size asymptotics) | `pairCutoffBounds` gives the exact $q=3,4$ scalar bounds. `deletionListRate_le_threshold_line` gives the shortening factor $\log_2 q$ over the entire interval given the suffix-rate premise. | `WEAKER` (binary-to-$q$-ary operational transfer and list-size asymptotics remain pending) |
| Lemma 1 (Nested token-demand invariance) | `nestedTokenDemandCount`, `nestedTokenDemandSandwich`, and `mem_observedResidual_iff_label` prove the per-cell count and the uniform-translation probability sandwich with one demand per position. | `MATCH` |
| Lemma 2 (Lipschitz estimate for every threshold $c>0$ and all $1\le w\le v$) | `integerIntervalDeficitLipschitz` gives the printed bound for integer gap counts. `slidingDeficit_eq_total` verifies the original normalization of $F_{c,v}$. | `MATCH` |
| Proposition 1 (Middle-interval sliding-deficit regularity) | Pending Lean formalization | `NONE` |
| Lemma 3 (Fine-cell accounting) | Finite cases in `scheduled_1212_windows.py`; pending Lean | `NONE` |
| Lemma 4 (Signature cardinality) | Pending Lean formalization | `NONE` |
| Proposition 2 (Direct-matching bound, clock) | `multiDirect_signature_bound` proves the printed strict bound on $L/M$ for actual words with the common ordered gap pieces, exact recorded capped credits, and aggregate capacity bound $mkM$. `multiDirect_cell_witness` constructs actual common subwords in phase cells, zero-scale units, and uncovered pieces. `multiDirect_phase_capacity` verifies the capacity of the literal complete phase cells, and `multiDirect_zeroScale_capacity` gives the exact zero-scale block capacity. | `WEAKER` (The construction of the ordered gap pieces and aggregation of their capacities from the actual single-ended signature are still open in Lean.) |
| Proposition 2, expectation and repeated-draw correction | `multiDirect_product_mean`, `multiDirect_weighted_power`, `multiDirect_collision_card`, and `multiDirect_mean_lt_of_injective` prove the independent finite draw identity, weighted Jensen lower bound, and at most $\binom{j}{2} K^{j-1}$ repeated tuples among the $K^j$ draws. `multiDirect_truncatedTotal_bound` yields the strict printed exponent from these estimates. | `MATCH` |
| Lemma 5 (Spread, reservations and global net excess) | `Rotation.schedule_bounds` proves all three estimates with the printed floor, coefficient $C_1$ and $N_{\mathrm{blk}}=\lfloor M/B\rfloor$. `Rotation.leader_min` implements smallest-index tie breaking. `Rotation.scan_net` includes a partially funded last cell. | `WEAKER` (the local and global accounting conclusions of Lemma 3 are explicit internal premises. Deriving them from the common word signature and LCS hypothesis is open.) |
| Lemma 5(1), uniform spread | `Rotation.schedule_spread` bounds the difference for every ordered word pair at every prefix of the actual greedy schedule, for arbitrary excess arrays. | `MATCH` |
| Lemma 5(2), reservation count | `Rotation.schedule_reservation` proves both inequalities using just the complete cell widths per block and total surviving width. | `MATCH` |
| Lemma 6 (Virtual clock validity) | `Rotation.virtual_clock`, `Rotation.schedule_valid`, `Rotation.clock_word` prove all three parts for every allowed shift, including no events. `Fits` requires ordered complete cells with integer margin at least $T+\lfloor SB\rfloor$, implied by $t+S\le b$. `Valid` checks both endpoints, event order and the stopping time. The constructed Boolean sublist of each expanded gap word has length plus the sum of actual shortfalls equal to the minimum stopping time. | `MATCH` |
| Lemma 7 (Threshold token-demand invariance) | `thresholdTokenDemandCount`, `thresholdTokenDemandSandwich`, and `mem_observedResidual_iff_label` verify both clauses for $c=p/q$. The recursion pairs the earliest remaining demands against the available token count and uses a zero-based demand index. | `MATCH` |
| Proposition 3 (All-subinterval multi-threshold regularity) | `pair_allSubinterval_regularity` verifies the exact statement for actual padded gap arrays of dyadic length $P=2^T$, with the positive `densityLossConstant` and the printed $R(P)$ formula. `regularityDepthBudget_fits` proves the eventual padded-stage condition, and `exists_actual_regularity_depth` selects the actual level and bounds its total exceptional width by $P/l$. `regularityChildRun_geometry`, `regularity_zeroCount`, and `regularityLocal_bounds` verify the literal child run and both all-subinterval inequalities with the printed constants, using `regularityIntervalLabelLaw_tail_eq`, `regularity_inner_progression_width`, and `regularity_allWidth_deficit`. The explicit positive density-loss constant is a uniform lower bound on the manuscript’s minimum. | `MATCH` |
| Proposition 3, local density potential and interval boundary | `densityLossConstant_pos` gives an explicit positive lower bound in terms of $l$ for the loss from a child with discrepant density. `slidingDeficit_progression_of_inner` proves the printed progression-width bound $c(5B/l+2w)$ from the inner-union deficit estimate, including intervals shorter than one window. | `MATCH` |
| Lemma 8 (Pair signature count) | `pairDeficitNumerator_eq`, `pairDeficitNumerator_le`, `pairDeficitSignatureDigit_eq_iff`, `encodePairSignature_injOn`, and `pairSignatureRecordsCount_eventually`. For each fixed stage, the number of permitted records is at most $2^{(\log n)^{2l^6 2^l+2}}$ for all sufficiently large $n$. The encoding preserves the rational deficit coordinates exactly and pads varying block counts with absent markers. The common slot bound uses $P\le 2n$. | `MATCH` (the count applies to signatures with the depth bound from Proposition 3, as in the manuscript.) |
| Lemma 9 (Phase-averaged excess) | `pairPhaseAveragedExcess` gives the exact error $(34+5\beta)B/l+(8+4\beta)v$, monotonicity, the $1$-Lipschitz bound, the two bounds on $\mathcal H_0$, and the strict width cutoff. `mem_phaseWindowStarts`, `sum_phaseWindowStarts`, and `pairPhaseExcess_window_identity` enumerate the literal complete cells and include intervals shorter than the cell width. | `MATCH` |
| Lemma 10 (Direct matching within a block) | `pairDirect_mean` proves the printed quadratic gain for independent uniform draws from the finite signature class. `pairDirect_phase_bound` concatenates the actual common subsequences of the cell pieces with the unused one positions. `pairNormalizedExcess_eq_of_signature` identifies the common normalized excess from the recorded integer deficit fields. The proof uses $\min(s,t)\ge st/(kv)$ and finite Cauchy–Schwarz. | `MATCH` |
| Lemma 11 (Two-ended matching) | `pairTwoEnded_block` proves the displayed pointwise LCS bound for every pair of actual block words with the class's common exact selected width, density, and deficit-derived profile coordinates. The single stage constant depends only on $k,\beta,\tau,\nu$ and appears in both the stage condition and residual error. The proof constructs the balanced prefix and its actual marked-cell Bernoulli product law, proves the exact means and tail, mirrors the second traversal, and joins disjoint leader-follower ranges. `pairTraversal_skip_mean_lower` and `pairTwoEnded_actual_averaging` yield the stated $D_l$ and coefficient $384/(\nu\tau^2)$. `pairBlockLocalEstimates` is the exact pair of inequalities supplied to this lemma by Proposition 3. | `MATCH` |
| Proposition 4 (Block lemma) | `pairBlock_mean` proves the exact $(1+r+\alpha x_I-\theta)B$ lower bound on the actual two-word LCS mean, for every rational accuracy in the stated interval. It chooses a uniform stage for the fixed rational slope grid and uses the recorded common width, density, and profiles of a good block. `pairBlock_zeroWidth_mean` uses the actual nonempty gap indicators for the $9/16$ gain. `pairBlock_profile_lower` and `pairBlock_twoEnded_gain` establish the printed positive-width fallback; `pairBlock_mean_of_stage` combines it with the quadratic direct-matching branch, and `pairBlock_stage_setup` verifies all the uniform error inequalities. The eventual inclusion assumption for rational thresholds is supplied by the manuscript's increasing enumeration. | `MATCH` |
| Proposition 5 (Ceiling of the single-ended clock for pairs) | `singleEndedCeiling` | `MATCH` |
| Lemma 12 (Scalar constants, all four items) | `pairGain_exact`, `pairAlpha_exact`, `pairCost_at_gain`, `pairCost_deriv_at_gain`, `pairScalarBounds`, `pairCost_concave`, `pairCost_tangent`, `pairCutoffBounds` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Guruswami, He, and Li (2023) | IEEE Trans. Inf. Theory vol. 69, no. 4, pp. 2218–2239 (metadata & abstract/results cross-checked via arXiv:2106.05250v2 & DBLP); **Round 4 re-read arXiv v2 (rev. 15 Nov 2022) full text** | `https://arxiv.org/abs/2106.05250v2` | Binary threshold $< 1/2 - \varepsilon_0$ ($\varepsilon_0 = 10^{-36}/900 \approx 1.11 \times 10^{-39}$ in author version), $q$-ary corollary $1 - (1 + 2\varepsilon_0)/q$, Section IX list-size open question. Round 4: Thm 1.2 (p. 2, two-most-frequent-symbol restriction to length $\lceil 2N/q\rceil$, $p^{\rm thr}_{\rm del}(q) \le 1-(1+2\delta_0)/q$); Thm 8.5 $\delta = \varepsilon^6/900$ with $\varepsilon = 10^{-6}$ fixed in Sec. 3 ('Constants'); Sec. 9 item 5 (list-size question) — all match the manuscript |
| Bukh, Guruswami, and Håstad (2017) | IEEE Trans. Inf. Theory vol. 63, no. 1, pp. 93–103 (arXiv:1507.01719v2) | `https://arxiv.org/abs/1507.01719` | Achievability $\delta^* \ge \sqrt{2}-1$ and $q$-ary $1 - 2/(q+\sqrt{q})$ |
| Bukh and Ma (2014) | SIAM J. Discrete Math. vol. 28, no. 4, pp. 2042–2049 (arXiv:1406.7017v2) | `https://arxiv.org/abs/1406.7017` | Theorem 1: $r+q+2$ words over $q$-ary alphabet force pair with LCS $\ge n/q + c n^{1-1/r}$ |
| Guruswami, Haeupler, and Shahrasbi (2021) | IEEE Trans. Inf. Theory vol. 67, no. 12, pp. 7837–7856 (arXiv:1909.10683) | `https://arxiv.org/abs/1909.10683` | Large-alphabet list-decoding resilience |
| Haeupler and Shahrasbi (2021) | J. ACM vol. 68, no. 5, art. 36, pp. 1–39 | Metadata via DBLP | Synchronization strings approaching Singleton bound $1 - \delta$ |
| Con, Shpilka, and Tamo (2022) | IEEE Trans. Inf. Theory vol. 68, no. 10, pp. 6516–6526 | Metadata via arXiv/IEEE | Explicit linear binary deletion codes |
| Con, Doron, and Ribeiro (2026) | arXiv:2607.03989v2 (Nov. 2026) | `https://arxiv.org/abs/2607.03989` | Exact insertion list-decoding capacity $(1+\delta)(1 - h(\delta/(1+\delta)))$ and $1 - h(\delta) + o(\delta)$ deletion list-decoding upper bound |
| Kiah, Wei, and Zeng (2026) | arXiv:2609.21395v2 (Nov. 2026) | `https://arxiv.org/abs/2609.21395` | Constant-list insdel bounds and strict improvement of Levenshtein's lower bound |
| Schulman and Zuckerman (1999) | IEEE Trans. Inf. Theory vol. 45, no. 7, pp. 2552–2557 | Metadata via DBLP | First asymptotically good binary deletion codes |
| Kash, Mitzenmacher, Thaler, and Ullman (2011) | Proc. 49th Allerton Conf., pp. 1111–1118 (arXiv:1102.0040) | `https://arxiv.org/abs/1102.0040` | Random-code lower bound $\delta^* > 0.17$ |

## Round-by-Round Review Log

### Round 1 (2026-12-12, `gemini-4-neon`)
- **Mathematical correctness:** Conducted a full line-by-line audit of sliding-window deficit regularity, nested token-demand matching, fine-cell deficit accounting, continuous-level Jensen direct matching, deterministic leader-rotating event schedule, virtual clock validity, expected shortfall bound, $q$-ary two-symbol projection, prefix-shortening corollary, and exact rational parameter inequalities. Re-ran `scheduled_1212_windows.py` and `check_deletion_list_threshold.py` plus numerical optimization confirming $0.49867$ is optimal to five decimal places within Theorem 1. Made all $O(\eta)$ terms explicit ($C_1 = 2mD + 8mr/D + 4m + 7$) and sharpened Proposition 3 to $(3 - 2\sqrt{2})n/8$.
- **Standalone & formatting check:** Drafted clean standalone *IEEEtran* manuscript with zero repository leakage and exact outward rounding.

### Round 2 (2026-12-12, independent fresh-context adversarial referee)
- **Line-by-line mathematical audit:** Independently checked every definition, lemma, proposition, theorem, corollary, quantifier, boundary case, and Appendix A derivation from scratch; independently re-verified exact rational inequalities for $2 \le j \le 100$ (Python `fractions.Fraction`), numerical optimization of Remark 2, and re-ran both `scheduled_1212_windows.py` and `check_deletion_list_threshold.py`.
- **Substantive bugs caught & fixed in `main.tex` / `README.md`:**
  1. **Reversed contradiction implication in Section V & Proof of Theorem 1:** The draft assumed "no $j$ distinct words in $\mathcal{C}'$ share a common subsequence of length at least $(1+r)M$ (hence at least $(1+r)n/2$)". Because $M \ge n/2$ gives $(1+r)M \ge (1+r)n/2$, that implication was backwards—and the weaker $(1+r)M$ hypothesis does not satisfy Lemma 3(1), which requires no LCS $\ge (1+r)n/2$ to establish $U < rn \le 2rM$. Fixed both Section V and Proof of Theorem 1 to assume the true contradiction hypothesis "no $j$ distinct words share LCS $\ge (1+r)n/2$ (which, since $M \ge n/2$, also implies no $j$ distinct words share LCS $\ge (1+r)M$)", and to conclude $> (1+r)M \ge (1+r)n/2$.
  2. **Broken $j \ge 4$ inequality chains in Proof of Theorem 2 & Appendix A:** Theorem 2 wrote "$(2j+3)j \le 27 < 324 \le (2j^2)^2 \le (2j^2)^{j-1}$" (false for $j \ge 4$, where $(2j+3)j > 27$), and Appendix A wrote "$(2j+3)(2j^2)^{1-j} \le 9/324 < 1/6 \le 1/(2j)$ for $j = 3$ and monotone decay in $j \ge 3$" (false since $1/(2j) < 1/6$ for $j \ge 4$). Replaced both with clean elementary bounds valid for all $j \ge 3$: $(2j+3)j \le 3j^2 < 4j^4 = (2j^2)^2 \le (2j^2)^{j-1}$ in Theorem 2, and $(2j+3)(2j^2)^{1-j} \le \frac{3j}{(2j^2)^2} = \frac{3}{4j^3} < \frac{1}{2j}$ in Appendix A. Also tightened the $C_1$ bound in Appendix A using $m \le 1/4$ and $D < 1$ ($C_1 < 9$, $\eta = \frac{mD}{8j(9+j)}$) so every step is transparent by inspection.
  3. **Internal inconsistency in Table I & order-of-magnitude precision:** Table I listed Guruswami–He–Li's $q$-ary bound as $\delta_q^* \le 1 - (1+\varepsilon_0)/q$, contradicting Section I and arXiv:2106.05250 ($1 - (1+2\varepsilon_0)/q$). Corrected Table I to $1 - (1+2\varepsilon_0)/q$. Corrected "order $10^{-40}$" for $10^{-36}/900 \approx 1.11 \times 10^{-39}$ to "order $10^{-39}$" across `main.tex` and `README.md` (preserving "more than $35$ orders of magnitude", as $0.00133 / (10^{-36}/900) \approx 1.2 \times 10^{36}$).
  4. **Edge-case and notation polish:** Explicitly defined $\delta_q^* := \delta_{q,1}^*$ in Section II and $\TV(Q, P) := \frac{1}{2}\|Q - P\|_1 = \sup_E |Q(E) - P(E)|$ in Proposition 1; replaced vague "since $P$ is large, $K \le P$" in Proposition 1 with the explicit deduction $K < 8/\eta \le P$ from (eq:dmax-def); explicitly handled the $N = 0$ case in Lemma 6(3).
- **Remaining core proofs verified sound:** Nested token-demand invariance (Lemma 1), Lipschitz estimate (Lemma 2), entropy-telescoping Pinsker regularity (Proposition 1), fine-cell accounting & phase averaging (Lemma 3), signature count $2^{(\log n)^{A_0}}$ (Lemma 4), continuous-measure Jensen direct matching (Proposition 2), deterministic leader-rotating spread invariant $\le \lfloor SB \rfloor$ and block net-excess accounting (Lemma 5), virtual clock block containment & nonnegative inter-event intervals & linearity of expectation without re-conditioning (Lemma 6 & Theorem 1), exact rational $j=2$ and $j\ge 3$ checks, asymptotic $\lim_{j\to\infty} j^2 \gamma_j^{1/j} = 1/2$, prefix shortening (Corollary 1), $q$-ary projection (Theorem 3), and shifted-alignment ceiling $\frac{3-2\sqrt{2}}{8}n$ (Proposition 3) all passed completely.
- **Standalone & BibTeX verification:** Zero repository leakage, 242-word single-paragraph abstract, 12/12 cited BibTeX entries complete and IEEE-abbreviated, clean `check_papers.py --compile adversarial-deletion-threshold --strict-bib` and `stamp_paper_dates.py --check`.

### Round 3 (2026-12-13, revision agent `claude-opus-5-5`) — revision (two-ended pair bound)

**Source of the change.** An argument recorded in the internal attempt log (qary-adversarial-deletion-threshold, 2026-12-12, Claim 1; building on the edit-distance-code-capacity attempts of 2026-12-11 and 2026-12-12) strengthens the binary pair constant to $r = z_*^2/(1+2z_*^2) = (13-4\sqrt5)/178$, $z_* = (\sqrt5-1)/8$. A fresh-context referee report (2026-12-13, with `attempts/qary-adversarial-deletion-threshold/code/referee_r1e_check.py`) confirmed it and asked for a second independent pass on the all-subinterval regularity step and the order of limits. Per §1.2 the manuscript presents the argument as its own and credits no repository agent.

**Independent second check (done before any edit; not anchored on the referee report).** I re-derived the argument from the attempt text with explicit error terms, and I report the result as **no gap found**. Details:
1. *All-subinterval regularity (now Proposition 3).* Labels: for each threshold $c = p/q$ in a set $\Gamma$ of at most $l$ rationals and each progression $a \le 2l$, run the nested greedy pairing with $p$ demands per position and $q$ tokens per zero (integer version of "demand $c$ per unit"), and label a uniform (position, demand-copy) pair by its first pairing level. The invariance (unpaired demands in a width-$w$ cell $= q(cw-z)_+$) and the sandwich $F_{c,w}(U) \le c|U|\,\Pr(Y>\ell) \le F_{c,w}(U)+2cw$ hold exactly (Lemma 7). Two potentials telescope in steps of $l$ levels: the label entropy $H(X \mid D_d) \le 2l^2\log(2+\log P)$ (Pinsker: each TV-distant child costs $2\eta^2 2^{-l}$) and $\Psi_d = \sum_I (B/P)\sqrt{\rho_I} \in [0,1]$ (strict-concavity gap $\chi_l>0$ by compactness of $\{x \in [0,2^{l+1}]^{2^l}: \bar x \le 2, \max|x_i-\bar x| \ge \eta\}$; children of a block with $\rho \le 2$ have density $\le 2^{l+1}$). Hence a depth with exceptional width $\le P/l$ exists within $l(R(P)+1)$, $R(P)=O_l(\log\log P)$, so blocks number $(\log n)^{O_l(1)}$ and $B \to \infty$. On a non-exceptional block with $\rho\le2$ and any subinterval $J$: the union $U$ of whole children inside $J$ has a label law that is a mixture of child laws (TV $\le \eta$), and $|J\setminus U| < 2B/l$; this gives $|z(J)-\rho|J|| \le 7B/l$ and, at progression widths, $|F_{c,w}(J)-(|J|/B)F_{c,w}(I)| \le c(5B/l+2w)$; rounding $h$ down to a progression width with mantissa in $[l,2l)$ and the threshold-$c$ Lipschitz bound $c(h-w)+2(h-w)z/h$ (I checked it also holds when $h > |U|$) give $(5c+8)B/l + 3ch$, uniformly in $J \subseteq I$ and $1 \le h \le B$. I re-checked each constant.
2. *Points I tightened relative to the attempt.* (a) The block statement is proved with explicit class-common finite quantities $\mathcal H_\beta = \rho-1-\beta+F_{1+\beta,v}(I)/B$ (no subsequence extraction): $|X_\beta(w;Q) - |Q|\mathcal H_\beta| \le (34+5\beta)B/l + (8+4\beta)v$ for every $Q \subseteq I$, and $v < 110B/l$ whenever $x > -0.181$. (b) Concentration is needed only for the marked excess (Chebyshev over $\nu$ pieces), and on the failure event we output nothing; independence of the left/right randomness gives $\mathbb E[\mathrm{Len}_1 1_{G_1\cap G_2}] \ge \mathbb E[\mathrm{Len}_1 1_{G_1}] - B\Pr(G_2^c)$. (c) Reservations lie in $I$ for every skip on $G_1$, so the exact identity $\mathbb E[\Delta_C\mid\text{marks}] = h_C F_{1,h_C}(J_C)/(T+1)$ and the cutoff $F_{1,h}(I) < B/4$ ($h>v$) give shortfall $\le (1/4 + 1361/(\tau l))h_C$; $h_C < 337B/l$. (d) The closing step uses a finite grid of $k$ values (spacing $\xi=\theta/4$), $\beta=\theta/4$, $\tau=\theta/40$, $\nu \ge 1536/(\theta\tau^2)$, the reference point $y_2 = y-\theta/2$ with $k_2 = 1/(1-2y_2)$, and the tangent inequality at $y_2$; the margins are $1.73\theta$ available versus $0.84\theta$ needed. (e) The summation uses the remainder block explicitly and the exceptional loss $r$ per unit (not $1+r$).
3. *Order of limits (verified).* $\theta$ (target slack) $\to$ finite parameter set $(\xi,\beta,\tau,\nu,\mathcal K)$ $\to$ stage $l \ge \max(l_0(\theta), 8/\varepsilon)$, which fixes $\Gamma_l$, $\eta=1/l$, $2^l$ children, the class-count exponent $A_l^\circ = 2l^6 2^l+2$ and hence $A = A_l^\circ+1$ $\to$ $n$ (large enough for $P \ge P_0(l,\Gamma_l)$, $B \ge l$, and class size $\ge l$). The skip fraction $\tau$ is fixed before $l\to\infty$, which is what makes the $O(B/(\tau l))$ shortfall error vanish. Every $o(1)$ in the attempt corresponds to an explicit $O_{k,\beta,\tau,\nu}(1/l)$ or $O(1/(\nu\tau^2))$ term.
4. *Scope.* The two-ended trick is valid for pairs only; the clock (Theorem 1) is retained for $j \ge 3$. The $L=1$ size bound holds for $\delta > \delta_1$ with $A(\delta)$; I adjusted Theorems 3–4 and Corollary 1 accordingly (the corollary now passes to the limit $\delta' \downarrow \delta_L$, which also covers the endpoint).

**Changes to `main.tex`.**
- New Theorem 2 (two-ended pair bound) and definition $r_2 = (13-4\sqrt5)/178$ in Section II; new Section VI (Lemma 7, Proposition 3, Lemmas 8–11, Proposition 4, proof of Theorem 2) with a roadmap paragraph and an explicit order-of-limits sentence; new Appendix B (Lemma 12, scalar constants, analytic proof plus script).
- $F_{c,v}$ defined in Section II; Lemma 2 generalized to every threshold $c>0$ and all $w \le v$.
- Theorem 3 (formerly 2): $j \ge 3$ from Theorem 1; $L=1$ from Theorem 2, giving $\delta^* \le (165+4\sqrt5)/356 < 0.488608$, $\gamma_2 > 0.01139$; Table II row $L=1$ updated. Corollary 1 and Theorem 4 (formerly 3) revised; Theorem 4 now gives $\delta_q^* \le 1-(191-4\sqrt5)/(178q)$, $\delta_3^* < 0.659072$, $\delta_4^* < 0.744304$.
- The old $j=2$ instantiation of Theorem 1 ($r=133/50000$, $\delta^* \le 0.49867$) moved to Remark 2; the "optimal to five decimal places" remark was replaced by Remark 2 (single-ended vs two-ended; the cutoff scan is labelled as non-proof). Proposition 5 (formerly 3) retitled "Ceiling of the Single-Ended Clock for Pairs" and reframed as the barrier the two-ended matching removes; open problems rewritten (gap now $[\sqrt2-1, 0.488608]$; new open problem on two-ended matching for $j\ge3$).
- Abstract (235 words), Section I barriers (new barrier 3: follower drift), ingredients (new item 4), contributions, Table I, organization, Remark 1 updated; appendices switched to `\appendices` (A: exponents, now labelled for the single-ended pair parameters and $j\ge3$; B: scalars). Date line set to December 13, 2026.
- `README.md` plain-language summary updated; new `code/two_ended_constants.py` (exact $\mathbb Q(\sqrt5)$ identities, outward rounding with a $10^{-30}$ bracket of $\sqrt5$, scalar side conditions, exhaustive threshold-Lipschitz check (913,240 cases), threshold token-demand check (216,300 cells), two-ended traversal mechanics on 400 random blocks, exact shortfall identity, informational cutoff scan). Runs in about 15 s; all checks pass.

**Ledger.** The Paper-to-Lean map above is renumbered for Round 3. New results (Theorem 2, Lemmas 7–11, Propositions 3–4) are `NONE`; Lemma 12 items 2 and 4 are `NUMERIC` via `code/two_ended_constants.py`. No numbered result is `MATCH`.

**Literature.** No citation added or removed. The projection reduction is the one already logged for Guruswami–He–Li (arXiv:2106.05250v2, §1.1, Theorem 1.2); the Round-3 constants $0.659072$ and $0.744304$ are new consequences of it, not literature claims. Novelty relative to prior work rests on the Round-2 literature log and the referee's search; I did not run new literature searches in this round.

### Round 4 — fresh-context referee (Section VI) (2026-12-13, independent fresh-context adversarial referee, `claude-opus-5-5`)

**Protocol.** I read §1.2–§3 of the standards, the review template, and the full manuscript, and I audited Section VI and Appendix B line by line before reading the attempt files that motivated them. I consulted `attempts/qary-adversarial-deletion-threshold/` only afterwards, to compare. I did no Lean work.

**Verdict on Section VI: no gap found.** I checked each step as follows.
1. *Lemma 7.* The cell count $pw - m'$ against $qz(C) - m'$ leaves $q(cw - z)_+$ unpaired demands. The expected count is $p|U|\Pr$. The two boundary cells give fewer than $2pw$ demands, and dividing by $q$ gives (eq. token-sandwich-c). Correct.
2. *Proposition 3.*
   - The entropy drop per TV-bad block is at least $2\eta^2 2^{-l}B/P$ (Pinsker in bits).
   - $\Psi_d$ is non-increasing by concavity, and $\Psi_l \le 1$.
   - $\chi_l$ is a minimum over a compact, nonempty set on which the vectors are non-constant, so $\chi_l > 0$. Children of a block with $\rho \le 2$ have density at most $2^{l+1}$.
   - The step counts are: type 1 below $2l^5 2^l\log(2+\log P)$, from $H(X) \le 2l^2\log(2+\log P)$ and a drop per step above $1/(l^3 2^l)$; type 2 below $2l/\chi_l$.
   - $|J\setminus U| < 2^{1-l}B \le 2B/l$. Each child holds at most $3B/l$ zeros (since $2.5\cdot 2^{-l} \le 3/l$), which gives $7B/l$.
   - Progression widths: the triangle inequality gives $c(3B/l + 2w)$, so the printed $c(5B/l + 2w)$ is a valid looser bound.
   - General widths: the Lipschitz step gives $ch/l + 4B/l$ per side, using $z(J) \le z(I) \le 2B$. The final collapse uses $2ch/l \le ch$ and $2cw \le 2ch$. All correct.
3. *Lemma 8.* The bound $2^{(R+1)l} \le C_l(2+\log 2n)^{2l^6 2^l}$ holds with $C_l = 2^{l + 2l^2/\chi_l}$. Each record $qvF_{c,v}$ is an integer in $[0, pn^2]$. Correct.
4. *Lemma 9.* The decomposition $X_\beta = (\text{linear part}) + F_{1+\beta,v}(Q)$ holds. The three error terms are $(4v + 14B/l + (1+\beta)v)$, $7B/l$ and $((13+5\beta)B/l + 3(1+\beta)v)$, and they sum exactly to $E_\beta$. The slope of $c \mapsto F_{c,v}(I)$ lies in $[0, B]$. For the cutoff: $(-x)_+ + 7/110 < 0.181 + 0.0637 < 1/4$. Correct.
5. *Lemma 10.* The gain is at least $\min(s_1,s_2)$ cell by cell. Then $\int\pi^2$, Cauchy–Schwarz with $\sum_C kv \le kB$, Jensen over $\phi$, and $\min(e,kv) = e - (e-kv)_+$ complete the proof. Correct.
6. *Lemma 11.* I re-derived each of the following.
   - $vp(C) = [(e-kv)_+ - (e-(k+\beta)v)_+]/\beta$.
   - $0 \le (e-kv)_+(1-p) \le \beta v$ (in fact $\le \beta v/4$), which gives (eq. marks-mean) with $\Lambda = \nu(1 + 2(1+k)/\beta)E$.
   - Chebyshev: $16\nu(B/\nu + 9B/l)^2/(\tau B)^2 \le 32/(\nu\tau^2) + 2592\nu/(\tau^2 l^2)$, using $|Q_i| \le B/(2\nu) + 1$ and $B \ge l$.
   - Bookkeeping: $\mathrm{Len}_1 = \lfloor uB\rfloor + E_m - \sum\Delta_C$, and the follower uses $s_1 + \lfloor uB\rfloor + E_m$ units.
   - No crossing: with $\lfloor uB\rfloor S \le uBS + 4$ when $S < 0$, the total is at most $(1 - 3\tau/4)B + \Lambda + 4 \le B$. Also $J_C \subseteq I$ on $G_1$ alone.
   - $c_C$ is marks-measurable, so the $T+1$ reservations are exactly the width-$h_C$ windows of $J_C$.
   - $h_C = z(C) \le 2v + 7B/l < 337B/l$.
   - Shortfall: $[(T+h_C)/4 + 13B/l + 3h_C]/(T+1) \le 1/4 + (13B/l + 4h_C)/(\tau B)$, which gives $1361/(\tau l)$.
   - $|Z| \le 5B$, and independence of the two sides gives $\mathrm{Len}_1\Ind_{G_1} \in [0,B]$.
   - The constants $12 \cdot 32 = 384$ and $2 \cdot 5 + 2 \cdot 1 = 12$ check. Correct.
7. *Proposition 4.* I checked the case split ($y \le \theta$; $x \ge y - \theta$; $y < y_{\max}$; $x > -r/\alpha > -0.181$), the $v_I = 0$ branch ($9/16$), and the direct branch. In the two-ended branch:
   - $\sqrt{ky_2} \le z_2 + 0.0808\xi$.
   - The coefficient is $1/(2\alpha) - 1/4 - 0.09/4 = 3.6993 > 3.69$.
   - $S \le 2 + 1.0625 \le 3.07$ and $4\tau \cdot 3.3025 \le 13.3\tau$.
   - The reduction to $(1/2 - y_2)S - V/2 \ge 2y_2 + 1.5\beta + 13.3\tau$ is exact.
   - The available margin is $0.47 \times 3.69 = 1.734\theta$ (exactly $\ge 1.753\theta$), against $0.8325\theta$ needed.
   - $\nu \ge 1536/(\theta\tau^2)$ gives $384/(\nu\tau^2) \le \theta/4$.
   All correct.
8. *Proof of Theorem 2.*
   - For blocks with $\rho > 2$: $(1-\alpha)x > r$. For exceptional blocks and the remainder: $\max(1, 1+x) \ge 1 + \alpha x$, with total width at most $P/l + B \le 4M/l$ (as $B \le P/2^l$).
   - The summation identity gives $(M - n/2)(1 + r - 2\alpha) + (1-\alpha)g_{\rm lead} \ge 0$.
   - $\Pr(W_1 = W_2) \le 1/l$, and $\theta + 2/l \le \varepsilon/2$. Correct.
9. *Order of limits.* The chain is $\theta \to (\xi, \beta, \tau, \nu, \mathcal K) \to c_\circ(k,\beta,\tau,\nu)$ for each $k$ in the finite set $\mathcal K$ $\to l_0 \to l \ge \max(l_0, 8/\varepsilon) \to A = A_l^\circ + 1 \to n$. $\tau$ is fixed before $l$, so the $O(1/(\tau l))$ shortfall error vanishes. No circularity.
10. *Theorems 3 and 4 and Corollary 1.*
    - For $L = 1$, $\varepsilon = (\delta - \delta_1)/2$ works. The $q$-ary $\rho_2 = r_2 - 2\varepsilon$ gives threshold $(\delta + \delta_{q,1})/2 < \delta$.
    - The projection with $n' = \lceil 2n/q\rceil$ and $(1+\rho)n'/2 \ge (1+\rho)n/q$ is correct. It matches GHL arXiv v2 Thm 1.2.
    - Corollary 1, with the limit $\delta' \downarrow \delta_L$, is correct.
    - The integer rounding $\lceil x\rceil = n - \lfloor n - x\rfloor$ is correct.

**Appendix B / constants (independent 60-digit `decimal` check, private scratch, not committed).**
- $r = 0.0227849892\ldots = (13-4\sqrt5)/178$.
- $\alpha = 0.1258883510\ldots$
- $r/\alpha = 0.1809936 < 0.181$ (tight but valid).
- $y_{\max} = 0.0260665 < 0.02607$.
- $1/(2\alpha) = 3.97177$.
- $\delta_1 = 0.4886075054 < 0.488608$ and $\gamma_2 = 0.0113925 > 0.01139$, which is 8.566 times $0.00133$.
- $\delta_3^* \le 0.6590716702 < 0.659072$ and $\delta_4^* \le 0.7443037527 < 0.744304$.
- Concavity: $-1 + 6(0.18)^2 + 64(0.18)^3 = -0.43235$, and $z(y_{\max})^2 = 0.02750 < 0.0324$.
- The closed form of $\alpha$, $f(r) = 1/4$, $f'(r) = 1/\alpha$ and the $d/dz\ln f'$ numerator were re-derived by hand.

All outward roundings point in the right direction. I re-ran `code/two_ended_constants.py`: all 7 parts pass in about 12 s.

**Consistency, format and leakage.**
- Abstract, Tables I–II, contributions, Remark 2, Section VIII and README agree with Theorems 2–4: $0.488608$, $0.01139$, $8.5\times$, more than 36 orders, $0.659072$, $0.744304$.
- Leakage scan is clean. Only the standard `\thanks`/Acknowledgment AI disclosure appears.
- 12/12 bib entries are cited.
- `check_papers.py --compile` reports 0 errors, 0 undefined, 0 overfull; `stamp_paper_dates.py --check` returns 0; the PDF has 42 pp.

**Fixes applied.** In `code/two_ended_constants.py`, I corrected stale cross-references in the docstring: "(Remark 4)" became "(Remark 2)". The list of non-established asymptotic statements now reads "Proposition 3, Lemmas 8–11, Proposition 4, Theorem 2" instead of "Proposition 4, Proposition 5, Theorem 2". The runtime note now says about 15 s. `main.tex` needed no change.

**Non-blocking suggestions.**
1. In Lemma 11, note $h_C = z(C) \le 2v + 7B/l$ (the text's $3v$ is loose but valid), and make $c_\circ$ explicit.
2. In Proposition 3, the bound $c(5B/l + 2w)$ can be tightened to $c(3B/l + 2w)$.
3. Shorten Sections IV–V, since the $j = 2$ clock is now only Remark 2.

**Scores (Round 4).**
- Correctness: 4/5, capped by the Lean gate only.
- Novelty: 4/5.
- Significance: 5/5.
- Exposition: 4/5.

**Disposition.** Full Paper by contribution depth. Remains `major-update` solely for the Lean gate (§1.6).

**Comparison with the attempt files (read after the audit).** The manuscript tightens the source argument (r1-e) and its referee report as follows:
- It uses explicit finite error terms where the source passes to limits.
- It uses class-common $\mathcal H_\beta$ instead of subsequence extraction.
- It uses a finite $k$-grid.

The argument is the same. Neither source flagged a gap that the manuscript omits.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for `t-it-ready`:** all numbered results (Theorems 1–4, Corollary 1, Propositions 1–5, Lemmas 1–12) are analytic proofs backed by exact arithmetic and finite regression tests; none is formalized in Lean 4 (§1.6).
- **Resolved in Round 4:** fresh-context referee pass on Section VI and the revised Theorems 3–4/Corollary 1 found no gap.
- **Primary-source journal check (non-blocking):** for Guruswami–He–Li (2023), the constant $10^{-36}/900$ is attributed to the author version; cross-check the journal PDF if it becomes accessible.

## Concrete Next Steps

1. ~~Fresh-context adversarial referee pass on Section VI~~ — done in Round 4 (no gap; constants $110$, $337$, $1361$, $384$, the $\mathcal K$-grid, and endpoint handling all verified).
2. Formalize in Lean 4 under `lean/InfoTheory/PaperProofs/` with standard-axiom guards (`lake build`, `lake env leanchecker`), starting with the finite statements (Lemmas 1, 2, 7, the identities inside Lemmas 9–11, Lemma 12), then Propositions 1–4 and Theorems 1–4.
3. Final Paper-to-Lean correspondence pass before considering promotion to `t-it-ready`.
