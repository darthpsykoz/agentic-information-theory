---
paper: deletion-substitution-loss
editorial_status: major-update
human_contributors: []
authors: ["Gökhan Mergen"]
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 4
last_reviewed: 2026-12-15
verdict_summary: "Independent review found no unresolved analytic gap in the joint limit or enclosure. The full-paper draft still requires Lean verification."
next_steps: "Formalize the discrete sampling, conditional bridge, Gaussian comparisons, profile limits and enclosure, then obtain independent kernel and axiom checks."
tags: [channel-capacity, deletion-channel, synchronization, substitution-errors, asymptotics]
---

# Peer Review & Editorial Ledger for deletion-substitution-loss

## Editorial Verdict

In review/revision. The Full-Paper Preprint target rests on the joint two-parameter limit, the converse for unrestricted inputs and a matching construction with an explicit variational approximation. There is no formal validation.

### Four-axis IEEE T-IT scores

- **Correctness & Rigor 4/5.** The analytic arguments cover both extremes of survival, including arbitrarily small survival and vanishing deletion under the divergence condition. The independent analytic review is complete. Formal certification remains outstanding.
- **Originality & Technical Novelty 5/5.** The key candidate advance is identifying one coefficient by two Gaussian experiments with different conditioning. The alignment comparison extracts a geometric statistic without bounding the number of input transitions.
- **Significance & Scope 4/5.** The result gives the leading equivalent and the first loss term in a joint regime including fixed deletion rates and the high-deletion endpoint. Global monotonicity, practical evaluation of the coefficient and the transition at bounded displacement remain unresolved.
- **Clarity, Conciseness & Exposition 4/5.** The physical-time scaling and separate output and alignment charges are visible throughout. The profile optimization and multiple limit orders still require care.

Standalone text and bibliography checked. The manuscript uses the pending-verification disclosure. Tectonic compiled the PDF. The command `python3 -B scripts/check_papers.py --compile deletion-substitution-loss --strict-bib` reported 0 errors and 0 warnings, with no undefined references, uncited entries, overfull boxes or bookmark errors. These are typesetting checks only.

## Strongest Case for Rejection

An editor could view this as an impractically large implicit optimization, with a factor exceeding three between the numerical bounds and no explicit optimizer or interior capacity formula. The leading equivalence alone might warrant a shorter treatment. The full-paper case relies on the matching second term across different deletion regimes, with explicit errors and a converse independent of restrictions on the input law. Losing the profile-information subtraction, the conditional independence of the auxiliary bridges, or the uniformity in the number of blocks would undermine this case. Round 2 checked these points independently. At small deletion rates even an elementary entropy estimate can give the leading equivalent. Its error exceeds the scale of the correction by a divergent factor throughout the joint regime with vanishing deletion. The common coefficient and unrestricted converse therefore justify the full-paper target, subject to formalization.

## Paper-to-Lean Verification Map

| Stated result in main.tex | Backing Lean declaration or source | Verdict |
|---|---|---|
| Section I, mask entropy benchmark | Pending proof by revealing the mask for independent fair inputs | NONE |
| Section IV, profile optimization | Pending compactness and finite approximation estimates | NONE |
| Theorem 1, joint limit, variational budgets and enclosure | Pending formalization of both bounds and both coefficient estimates | NONE |
| Corollary 1, diagonal high-deletion result and strict interior gap | Pending formalization of thinning, the diagonal choice and two-site bound | NONE |
| Lemma 1, conditional count bridge and coupling | Pending formalization of the hypergeometric limit and averaged coupling | NONE |
| Lemma 2, Gaussian comparison and binary replacement | Pending formalization including finite lists, projections and side information | NONE |
| Lemma 3, joint conditional quadratic statistics | Pending formalization of uniform replacement and Gaussian quadratic form limit | NONE |
| Lemma 4, agreement and translation estimate | Pending formalization of the offset coupling and transfer to the input | NONE |
| Appendix A, symmetric density expansion | Pending formalization of the uniform fourth moment and remainder | NONE |
| Appendix B, moment integral and inequalities | Pending formalization of the analytic bound, with finite arithmetic cross-checks below | NONE |
| Table I prior bounds and Section I context | Rahmati–Duman (2013) (23), Rahmati–Duman (2015) (13), Aghajan–Duman (13)–(14), Huang–Niesen–Gupta | CITED |
| Gaussian derivative attribution in Lemma 2 | Guo–Shamai–Verdú, finite-input case also proved in the text | CITED |

The problem has pending Lean status. A filename and content search found no corresponding frozen statement. The subject is the information capacity defined by the normalized block maximum, with independent substitutions conditional on survival. No equivalence to a separate operational coding theorem is assumed. The finite regression scripts do not establish an analytic theorem. No Lean build or kernel replay was performed.

## Primary-Source Literature Verification Log

| Reference | Version inspected | Source | Locators and comparison |
|---|---|---|---|
| M. Rahmati and T. M. Duman | Published IEEE Trans. Inf. Theory 61(1), 146–156, Jan. 2015 | [Bilkent journal PDF](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf), [DOI](https://doi.org/10.1109/TIT.2014.2368553) | Page 150, Sec. III-C, text preceding (13) and (13). Their conditional crossover is our p, with unconditional substitution probability qp. The normalized ordering is theirs and is rederived in Section II. |
| A. Aghajan and T. M. Duman | arXiv:2611.36585v1, Nov. 26, 2026, preprint | [PDF](https://arxiv.org/pdf/2611.36585v1) | Page 7, Cor. 8, (13) and (14), and proof on p. 14. The universal displayed formula normalizes to a bound tending to −0.4043. The rate-specific formula differs. No inference depends on the preprint. No journal version located. |
| Y.-C. Huang, U. Niesen and P. Gupta | arXiv:1301.6589v3, Aug. 24, 2015, author version of IEEE Trans. Inf. Theory 61(11), 6131–6144 | [PDF](https://arxiv.org/pdf/1301.6589v3), [DOI](https://doi.org/10.1109/TIT.2015.2476793) | Sec. III, pp. 6–7, Thms. 1 and 3. Gaussian energy efficiency depends on mean multiplicity. The discrete achievability assumes a zero-cost symbol. Numbers here refer to the author version. |
| D. Guo, S. Shamai (Shitz) and S. Verdú | arXiv:cs/0412108v1, Dec. 23, 2004, author version of IEEE Trans. Inf. Theory 51(4), 1261–1282, Apr. 2005 | [PDF](https://arxiv.org/pdf/cs/0412108), [DOI](https://doi.org/10.1109/TIT.2005.844072) | Sec. II, Thms. 1–2, (15) and (22), also (65). Information derivative in nats and the energy-minus-divergence identity. Only the finite-input derivative is needed and is rederived. |

Searches included “deletion substitution channel high deletion high substitution asymptotics high noise limit deletion capacity 2026”, “binary deletion substitution low SNR regime loss capacity high noise Gaussian bridge” and “capacity synchronization errors limit high noise substitution channel 2026 Aghajan Duman”. I found no external formula for the common coefficient in this regime. This is a limited novelty check. Final journal pagination comparison for the two author versions is optional.

## Round-by-Round Review Log

### Round 1 (2026-12-14, GPT-6, drafting and analytic review)

Read the problem and all four attempts in attempts/substitution-deletion-channel. The main ingredients come from 2026-12-12-codex-new-r1-d.md (strict gap and leading behavior), 2026-12-12-codex-scheduled.md (offset coupling and scales), 2026-12-14-codex-scheduled.md (profile experiment, window estimate and matching construction) and 2026-12-14-codex-audit-and-sharpening.md (discrete joint limit and stronger constants). No opted-in contributor's work was used.

- Rechecked the conditioning in the loss decomposition and normalized thinning. The proof treats the ordinary discrete channel at every stage. The uniform sampling point per site belongs to the randomized encoder, and the converse uses site-constant inputs.
- Established bounded near-optimal block loss by the explicit low-frequency trial profile and the achievability argument before applying the compactness estimate. This avoids importing a separate repetition estimate. The trial bound follows solely from the definition of the optimization.
- Counted both retained and missing sites in the conditional local limit, including the endpoint rounding errors. Short-window variance keeps the factor d. Replacing the surviving signs by the input in the output test is done after integrating the unit steps.
- Checked that only the residual error in the pair inequality is maximized over a fixed list. The cell approximation uses one error per draw. The Gaussian contraction for lag tapering acts into a common space allowing discontinuities.
- Conditioned on locations only in the positive term of the output divergence identity. Omitted pairs from a common site have zero sampling intensity. Conditional independence of the auxiliary bridges follows after first fixing every block count. Rounding is cumulative and charged uniformly per block, with exact total already visible.
- Rechecked the offset averaging, the direction of the affinity inequality, the positive part before squaring, the posterior precision and the scalar lower bound. The Appendix B rational bound on pi exceeds 3.1415, sufficient for the strict upper endpoint. The weaker square of 1.772 alone would not suffice for that upper endpoint.
- Rebuilt the draft with Tectonic and removed an overfull line in the corollary. The single-paragraph abstract, scholarly metadata, bibliography, date and acknowledgment follow the draft convention.

Reran with assertions enabled from the repository root.

~~~sh
python3 -B attempts/substitution-deletion-channel/code/check_shift_and_likelihood.py
python3 -B attempts/substitution-deletion-channel/code/high_noise_checks.py
python3 -B attempts/substitution-deletion-channel/code/verify_subdel_audit.py
~~~

All passed. These include the finite offset tests, 403,804 trace pairs, 13,044 phase and lag cases, 16 quadratic cases, budgets through T = 1000, 4,543 bridge covariance entries, 900 shifted partitions, 375 lattice intervals and the rational lower certificate 2526575/10513552. The scripts are cross-checks only. Some test separate rare-deletion material that the paper does not use.

### Round 2 (2026-12-14, GPT-6, independent fresh-context adversarial referee)

**Disposition.** Retain the full-paper target and major-update status. Correctness 4/5 pending Lean, novelty 5/5, significance 4/5 and exposition 4/5. No fatal analytic or source issue emerged. The primary objection is the gap between an asymptotically exact characterization and a practicable value. The paper addresses a substantive joint limit without assuming a restricted class of encoders, so this objection limits its practical scope but does not defeat the contribution.

**Independent proof checks and changes.**

- Checked the normalized capacities, site sampling as a randomized encoder, revealing splits with arbitrary block correlations, and the two opposite block inequalities. The high-deletion diagonal incurs an error at most $\rho^3$ in bits per survivor before division by $\rho^{12/5}$. At two sites the one-survivor and two-survivor probabilities have the required weights. The argument excludes strict decrease and constancy only. Added the elementary entropy comparison to delimit the leading-order claim when deletion tends to zero.
- For the conditional bridge, $nq$ and $nd$ both diverge since $dM=w^2\to\infty$ and $q\le1$. Checked the scaling of conditional hypergeometric variances and the Stirling remainder against the smaller of $k,n-k$, including vanishing survival. Rounding a cell boundary perturbs both its count and its conditional mean by at most one. The coupling only requires a mean error after averaging the actual count law.
- The inference from finite signal span to Gaussian observations on infinitely many coordinates needed explanation. Added the finite-projection argument for each finite list and chose coordinate bases separately by cell to make the product structure explicit. Checked the posterior-draw factor $1/4$, binary replacement including deterministic signs, weak convergence of finite-list laws and bounded-shift divergence continuity. Added attainment for general profile laws and an explicit finite-net perturbation bound. No finite-support minimizer is assumed.
- Checked uniform conditional quadratic replacement, including zero variance, same-site exclusion and vanishing shared-site covariance. Verified sign symmetry of each restarted chunk conditional on its locations, the Walsh remainder including empty chunks and the exponential tail after summing. The projected test loses the chunk factor $1-v/D_0$ until the chunk size tends to infinity. The information subtraction is evaluated without observing sample positions, preserving the divergence after mixing.
- Made the entropy inequality for rounded counts explicit. Its bound uses subadditivity, so it requires no independence of rounded increments. The Gaussian bridge marginals are conditionally independent because their product law is the same for every vector of exact counts. Only cumulative endpoints are rounded, and the total is already visible. Conditional on input, even jumps at cuts and empty blocks satisfy the displacement inequality. All local errors are averaged per block before letting the number of blocks increase.
- Checked the maximal-lag coupling, Hellinger factor, shift chaining, signed averaging and clipping. In the sliding-window comparison, only site-constant inputs are used and $\sqrt{dsm+2}/w\to0$. The list size stays fixed through the channel limit and all list entries share one profile, now explicit. The residual maximum is taken only over terms vanishing in mean. For the output tests the shift modulus must be taken after averaging cells at the same physical shift. Added this inequality and removed an unnecessary taper error. Both tapered functions are affine within a lag bin, giving the sharper normalized error $2000Bs^{1/5}$. The stated budget is unchanged.
- Checked the trial profile independently of the converse to exclude circular dependence. The covariance precision for the rescaled coordinates is the Dirichlet matrix divided by $\delta^2$. The two improper sums give $x/\pi$ and $2/(\pi x)$. The lower bound uses nonnegative triangular projections, positive parts before squaring, a lower bound on affinity by the exponential of negative information, clipped intensities and offset averaging. Recomputed the Taylor coefficients, beta integrals and quadratic minimum. The alternating series bound exceeds $31415/10000$ and the resulting endpoints are rounded outwards.

**Sources and reproducibility.** Independently reopened all four versions and locators in the primary-source log, including the proof of Aghajan–Duman Corollary 8 and the parameter conversion at Rahmati–Duman (13). Confirmed version histories on arXiv and journal citation data. The two latest author versions suffice for the Gaussian comparisons. Further searches used “deletion substitution high noise capacity low SNR synchronization error asymptotic BSC”, “capacity high substitution noise channel alignment capacity near 1/2” and “deletion substitution synchronization capacity Brownian high noise BSC 2026”. As an additional scope check, Rahmati–Duman [arXiv:1101.1310v4](https://arxiv.org/pdf/1101.1310v4), pp. 6–7, (23), subtracts the survivor flip entropy from deletion capacity. It does not give a matching small-bias loss coefficient. No competing coefficient surfaced in this search.

Reran all three commands from Round 1 with assertions enabled and obtained the same counts and rational minimum. The grid script checks the previous, larger interpolation budget, which also covers the tightened one. All analytic entries remain NONE. Rebuilt with Tectonic and the strict bibliography checker. It reported zero errors and zero warnings. Checked PDF metadata and references. The disclosure records independent AI review, pending Lean verification and no separate human review.

### Round 3 (2026-12-15, GPT-6 editorial revision)

- Reworked the opening and closing sections around the two distinct loss terms. Explained their conditioning, the scope of the joint and iterated limits, and why the elementary rare-deletion benchmark misses the first correction. All formalization items remain pending.
- Added Rahmati and Duman (2013), [author version on the Bilkent server](https://yoksis.bilkent.edu.tr/pdf/files/10.1109-TIT.2013.2262019.pdf), identical version stamp to [arXiv:1101.1310v4](https://arxiv.org/pdf/1101.1310v4), pp. 6–7 Eq. (23) and Appendix A. The bound subtracts the survivor flip entropy. The citation uses author-version numbering and [journal metadata](https://doi.org/10.1109/TIT.2013.2262019).
- Rechecked the [published 2015 fragmentation inequality](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf) p. 150 Eq. (13), [Aghajan and Duman v1](https://arxiv.org/pdf/2611.36585v1) p. 7 Cor. 8 and p. 14, and [Huang, Niesen and Gupta v3](https://arxiv.org/pdf/1301.6589v3) pp. 6–7 Thms. 1 and 3. All comparisons use the indicated cost and survivor conventions. The preprint supplies context only.

### Round 4 (2026-12-15, GPT-6 independent fresh-context adversarial review)

- Rechecked the joint limit from the subadditive block inequalities through the two enclosure arguments. In particular the small-lag comparison takes the maximum over fixed finite lists only for the vanishing residual, and the coefficient of the separate per-draw error stays independent of list size. Conditional on exact block counts the auxiliary bridge law is a fixed product, which survives coarser conditioning. The quadratic tests recover the profile information only in the successive limits with the restart duration sent to infinity. The lower estimate clips the intensity and takes the positive part before squaring. The rational bounds on both endpoints round outwards. The high-deletion diagonal error divided by the correction is of order at most $\rho^{3/5}$.
- Reopened the versions linked in the source log and Round 3. Checked Rahmati–Duman (2013) v4 p. 6 (23), their 2015 journal paper p. 150 (13), Aghajan–Duman v1 pp. 7 and 14 (13)–(14) and proof, Huang–Niesen–Gupta v3 pp. 6–7 Theorems 1 and 3, and Guo–Shamai–Verdú v1 Theorem 2 and (65). Revised the abstract to specify positive survival, expected-survivor units and unknown alignment without implying compulsory estimation. Clarified the Gaussian comparison assumptions and the exact information penalty for averaging divergences. No internal references in scholarly prose. Reran all three Round 1 scripts with matching counts and rational minimum. All analytic map entries remain NONE.
- **Strongest Case for Rejection.** The finite grids grow too rapidly to select useful run lengths for a given channel, and the enclosure leaves considerable uncertainty even in the limiting coefficient. The matching converse and construction across unrestricted joint paths still establish a second term beyond what entropy subtraction can identify. This supports the Full-Paper Preprint target. Correctness 4/5 pending Lean, novelty 5/5, significance 4/5, exposition 4/5. Retain major-update.

### Exposition Polish (2026-12-15)

Elevated the Abstract, Section I (Introduction), and Section VIII (Conclusion and Open Problems) to strengthen synchronization-channel lineage and motivation, quantitative prior-art positioning (full-width Table I and four-point benchmark analysis), pre-Section II conceptual proof mechanisms, explicit main-contribution summaries, and four sharply scoped open problems, and tightened the plain-language summary in `README.md`. Sections II--VII, Appendices A--B, `references.bib`, and all theorem/corollary/lemma/equation/section/table/citation labels in `labels.json` remain unchanged; `editorial_status` and the Paper-to-Lean Verification Map are unchanged pending formalization.

## Known Limitations

The variational grids grow very rapidly. No numerical optimization of the coefficient, interior formula for L, proof of global increase, or claim for bounded d divided by the cube of the bias is made.

## Concrete Next Steps

1. Encode the channel and the profile experiments, keeping the conditional crossover convention and the precise divergence assumption on the two-parameter limit.
2. Formalize the analytic results in Lean 4, check correspondence and have the coordinator independently run the build, kernel replay and standard-axiom audit. Retain major-update until those gates and the editorial checks pass.
