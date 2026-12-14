---
paper: erasure-bc-pe-suboptimality
editorial_status: major-update
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Pass 2 (fresh-context adversarial referee): every theorem, lemma, proposition and corollary re-derived by hand; Theorem 1 dual feasibility, Lemma 3 (all 20 non-tight permutations), the identities of Theorems 1-2, Table II and Corollary 2 re-verified in independent exact code. No mathematical error found. Fixed an overclaiming title ('Packet-Evolution Coding Is Strictly Suboptimal' -> 'The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound'; capacity is unknown, and cyclic PE schemes are not covered by Theorems 1-2), a too-narrow hypothesis in Lemma 4, the scope wording of Theorem 1, a garbled Table I entry, and added Wang's own caveat that acyclic PE may be suboptimal. Referee scores 4/3/3/4: a correct Note-level contribution whose significance is borderline because the capacity region is untouched. Lean 4 formalization pending."
next_steps: "(1) Blocking under the Lean gate: Lean 4 formalization of Theorem 1 (weak duality with explicit symbolic multipliers, Lemma 2), the identities of Theorem 2, Corollary 1, and Lemma 4/Proposition 1 if feasible; Lemma 3's 20 polynomial inequalities are a finite certified computation (two independent implementations) that may stay NUMERIC; (2) optional: check the IEEE Xplore version of Wang (2012) for the subsection numbering (the paper cites Sec. VI-E with the subsection title 'Numerical Evaluation', matching the author's accepted manuscript, whose own footnote 6 cites Sec. VI-E); (3) optional strengthening: K = 5 example deficiency can be sharpened from 0.0659 % to 0.0705 % (both valid)."
tags: [broadcast-erasure-channel, feedback, network-coding, packet-evolution, capacity-region, lp-duality, network-information-theory]
---

# Peer Review & Editorial Ledger: `erasure-bc-pe-suboptimality`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). Pass 1 (drafting) and Pass 2 (fresh-context adversarial referee) done; no Lean yet, so the Lean gate is not met.
- **Pass-2 referee scores (independent, 2026-12-14):**
  - **Correctness & Rigor:** `4/5` (capped while Lean is pending). Every proof re-derived by hand; every computer-assisted step re-run in independent code; no error found. Two statement-level defects (Lemma 4 hypothesis, Theorem 1 scope wording) repaired.
  - **Originality & Technical Novelty:** `3/5`. No published gap between Wang's PE inner bound and the outer bound was found, and the universal symbolic certificate plus the uncoded-first converse are new as far as I can tell. But Wang himself warned that the acyclic construction is potentially suboptimal, and an LP evaluated at outer-bound vertices would have exhibited the gap numerically; the techniques (LP weak duality, genie plus Shannon-type converse, simulation) are standard.
  - **Significance & Scope:** `3/5` (borderline). It corrects the reading of Wang's experiments that his bounds 'describe the capacity region from the practical perspective', holds for every K >= 4 and every asymmetric independent channel, and turns the K = 4 question at R* into a sharp dichotomy. It decides nothing about capacity, and the gaps are small (<= 1.28 % for PE, <= 0.137 % for the uncoded-first class at the channels evaluated).
  - **Clarity, Conciseness & Exposition:** `4/5`. Dense but complete; routine parts in appendices; the title overclaimed before Pass 2.
  - **Verdict:** Note (all axes >= 3), `major-update` until the Lean gate is met. Not archive: Novelty and Significance are 3, not <= 2.
- **Preprint category:** Note Preprint. The paper makes one focused point, that the strongest known coding scheme for the K >= 4 broadcast erasure channel with feedback is strictly suboptimal relative to the outer bound, for a large explicit class of channels, plus a converse for a natural scheme class. It does not determine any capacity region, so it is not a Full Paper by contribution depth.
- **Drafter self-scores (Pass-1 drafter, NOT an independent referee):**
  - **Correctness & Rigor:** `4/5`. All proofs are written out and were re-derived by the drafter; every number is exact-rational or exact-symbolic and outward-rounded. Capped at 4 because nothing is Lean-verified and the uncoded-first converse (Appendix C) has not had an independent referee pass.
  - **Originality & Technical Novelty:** `3/5`. The certificate is explicit, universal in the reception law and in K, and gives a closed-form gap; we found no published instance of a gap between Wang's PE inner bound and the outer bound. The ingredients (LP weak duality, Shannon-type genie converse, a simulation/reordering argument) are standard.
  - **Significance & Scope:** `3/5`, borderline. It corrects the prevailing reading of Wang's experiments ("the bounds describe the capacity region from the practical perspective") and isolates the remaining dichotomy at R* (outer bound loose, or coding before first reception needed). But it settles nothing about capacity, the PE gap is at most about 1.3%, the information-theoretic converse gives at most 0.137% at the channels evaluated and only for K = 4. An earlier internal round judged attempts on this problem low-significance; the universality in K and in the channel is what lifts this package to the Note bar, in the drafter's opinion. A strict referee could reasonably give 2.
  - **Clarity, Conciseness & Exposition:** `4/5` (self-assessed). 18 pages single column; routine facts, the symbolic certificate and the converse are in appendices.
- **Standalone compliance:** `main.tex` and `references.bib` grep-checked for repository vocabulary (catalog, attempt, Lean module names, agent names, paths): none. The repository is referenced only through the URLs required in `\thanks` and once in the closing "Verification" paragraph.
- **Build check:** `python3 scripts/check_papers.py --compile erasure-bc-pe-suboptimality --strict-bib` gives no errors or warnings for this slug once REVIEW.md exists (0 undefined references/citations, 0 overfull hboxes). The slug is registered in `build.py` PAPER_PROBLEMS. Re-run after Pass 2: 0 errors, 0 warnings.

## Strongest Case for Rejection (Mandatory Adversarial Check)

**Pass-2 referee's own case.** (1) The headline theorem concerns a relaxation of the LP of one scheme family whose author explicitly flagged it as potentially suboptimal (Wang 2012, Sec. V-C: acyclic construction "at the cost of potentially being throughput suboptimal"); finding that such an inner bound is strictly inside a known outer bound is expected for an open problem, and a vertex-targeted numerical LP at one channel exhibits it. (2) The capacity region is not touched, and nothing here says which bound is loose. (3) The only information-theoretic statement (Theorem 3) needs a restricted code class, a hand-designed genie, K = 4, and gives at most 0.137 % at the channels evaluated, which are heavy-erasure channels of limited practical interest. (4) Lemma 3, on which Theorem 2 rests, is proved by a computer-algebra certificate (factors of degree up to 24 with about 19,000 terms) that no reader can check by hand. (5) Before Pass 2 the title claimed that "packet-evolution coding is strictly suboptimal", which the results do not show.

Response: (5) is fixed. (4) is mitigated by two independent implementations (factor-wise with FLINT, and full expansion with sympy) of an exact, finite computation, which is acceptable as a numerically proved step. (1)-(3) are why this is a Note with Significance 3, not a Full Paper; what lifts it above archive level is universality (every K >= 4, every asymmetric independent channel, closed-form gap) and the structural consequence of Theorem 3 for the dominant design principle.

**Pass-1 drafter's case (retained).**

The open problem is the capacity region for K >= 4, and this paper does not touch it: an inner bound being strictly smaller than an outer bound is the default expectation for a hard problem, and showing that one particular scheme family (whose author never claimed optimality, only absence of a numerical gap along random directions) is suboptimal is a statement about a scheme, not about the channel. The gaps are small (at most about 1.3%, and the PE LP relaxation is solved numerically to the same values, so a careful numerical study at vertices would have found them). The information-theoretic part (Theorem 3) needs the uncoded-first restriction, works only for K = 4, gives at most a 0.137% gap at the channels evaluated, and rests on a genie argument whose tightness is unknown. Finally, the certificate was found by reverse-engineering LP duals; the paper offers no new coding scheme and no new converse technique for unrestricted codes.

Response: the objection is serious for a Full Paper and is why the paper is filed as a Note. Against outright rejection: (i) Wang's paper is the reference point of the area, and its numerical statement has been read as evidence that the PE bound is the capacity for practical channels; a universal, closed-form, all-K proof that it is not, for every channel with a unique strongest receiver, is a citable correction; (ii) Theorem 3 rules out, at explicit channels, the entire design principle shared by all known capacity-achieving schemes for this channel (uncoded first phase), which turns the open problem into a sharp dichotomy. Whether this clears Significance 3 is a judgement call that the Pass-2 referee should make independently.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (relaxed PE region contains the PE inner bound) | none | `NONE` (pending Lean; one-line argument) |
| Theorem 1 (universal valid inequality, all K >= 4, laws with p(3), p(4) > 0) | none; exact dual-feasibility checks on 95 laws (`code/pe_dual_certificate.py`) and, independently, 245 laws plus negative controls (`code/referee_pass2/referee_dual_check.py`) (evidence, not proof) | `NONE` (pending Lean) |
| Lemma 2 (dual conditions) | none | `NONE` (pending Lean) |
| Lemma 3 (critical vertex R* is positive and on the outer boundary) | `code/rstar_symbolic.py` (FLINT, factor-wise sign certificates) and, independently, `code/referee_pass2/referee_lemma3_expand.py` (sympy, full expansion, all 20 non-tight permutations) and `referee_identities.py`; positivity of r and the R_1/R_2 relation proved by hand in Appendix B | `NUMERIC` (exact symbolic, two implementations) for the 20 inequalities; `NONE` (pending Lean) for the rest |
| Theorem 2 (closed-form gap, strict suboptimality, open cone) | identity checked in `code/rstar_symbolic.py`; proof in text | `NONE` (pending Lean) + `NUMERIC` identity |
| Corollary 1 (all K >= 4, epsilon_(1) < epsilon_(2)) | none | `NONE` (pending Lean) |
| Table II (certified bounds) | `code/pe_dual_certificate.py`; independently `code/referee_pass2/referee_table_check.py` | `NUMERIC` (exact rational, outward-rounded; reproduced digit for digit) |
| Theorem 3 (uncoded-first converse, K = 4) | none | `NONE` (pending Lean) |
| Lemma 4 (erasure-ratio inequality) | none | `NONE` (pending Lean) |
| Proposition 1 (two-phase converse) | none | `NONE` (pending Lean) |
| Lemma 5 (reordering) | none | `NONE` (pending Lean) |
| Corollary 2 (Psi(R*) >= 1.0007697158) | `code/uncoded_first_converse.py`; independently `code/referee_pass2/referee_table_check.py` | `NUMERIC` (exact rational, rounded down; reproduced) |
| Remarks 1-4 | Remarks 2-3 use `code/pe_lp_float_check.py` (floating point, labelled as such in the text); Remark 4 (stage collapse) is a sketch, not used elsewhere | remarks, not results |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Items checked |
|---|---|---|---|
| C.-C. Wang, IEEE T-IT 58(2):931-956, 2012 (Pass 2 re-read both versions independently) | (a) author's revised manuscript PDF ("Manuscript received May 17, 2010; revised July ??, 2011", TeX output 2011-08-07, 26 pp.); (b) arXiv:1010.2436v1 (12 Oct 2010). Bibliographic data (vol., no., pages, month) from Crossref, DOI 10.1109/TIT.2011.2173723. IEEE Xplore final version not accessed. | `https://engineering.purdue.edu/~chihw/pub_pdf/11J_IT_FB.pdf`; `https://arxiv.org/pdf/1010.2436v1` | Prop. 1 (outer bound, eq. (3)); Prop. 2 (K = 3); Prop. 3 and eqs. (4)-(12), read from a 200-dpi rendering of p. 5 of (a) and transcribed into `code/pe_dual_certificate.py` (eq. (8) is strict, handled in Lemma 1); Props. 4-5; Sec. II-D quote "this dual-purpose Phase-1 operation is indeed optimal"; Sec. V-C (acyclic PE construction, target choice with S(X) = S, T\k subset S); numerical experiments and the quoted sentence on def_i: Sec. VI-E in (a), Sec. VI-D in (b) (same text). The paper cites Sec. VI-E. |
| M. Gatzianas, L. Georgiadis, L. Tassiulas, IEEE T-IT 59(9):5779-5804, 2013 | arXiv:1009.1254v4 (28 Aug 2012); bibliographic data from Crossref (DOI 10.1109/TIT.2013.2265692) | `https://arxiv.org/pdf/1009.1254` | Abstract; Thms. 2, 3 (symmetric channels, one-sided fair rates), Thm. 5 (N = 3 capacity); Sec. VII ("only an outer bound ... is known for N >= 4 and arbitrary channels"). |
| S. Athanasiadou et al., IEEE/ACM T-Netw. 24(1):476-491, 2016 | arXiv:1211.5358v5 (30 Aug 2014); Crossref for bibliographic data | `https://arxiv.org/pdf/1211.5358` | Abstract and Sec. I: N = 4 optimality for i.i.d. erasures across users (stability region = capacity region). |
| L. Georgiadis, L. Tassiulas, NetCod 2009, pp. 54-61 | Not read (paywalled); bibliographic data from Crossref (DOI 10.1109/NETCOD.2009.5191394); K = 2 result as restated in Wang (2012) Thm. 1 and GGT (2013). | - | Only the K = 2 capacity statement is cited. |
| A. El Gamal, IEEE T-IT 24(3):379-381, 1978 | Bibliographic data from Crossref; cited, as in Wang (2012), for "feedback does not increase the capacity of physically degraded broadcast channels". | - | Cited for the standard fact only. |
| T. M. Cover, J. A. Thomas, Elements of Information Theory, 2nd ed. | standard textbook | - | Fano's inequality (Sec. 2.10). |

**Pass-2 primary-source checks (2026-12-14).** Re-downloaded and read (a) the author's revised manuscript `https://engineering.purdue.edu/~chihw/pub_pdf/11J_IT_FB.pdf` and (b) arXiv:1010.2436v1. Eqs. (8)-(11) of Prop. 3 transcribed again by the referee directly into `referee_dual_check.py`: (8) strict sum over all x_S including x_emptyset; (9) for all T and k in T; (10) w_{k;0->0} p_{cup[K]} >= R_k; (11) as stated in the paper, with f_p((S\T_1)([K]\S)). The paper's (P1)-(P4) match. The quote "allows tractable analysis but at the cost of potentially being throughput suboptimal" is in Sec. V-C of (a) and is now cited in Section I. The quote "this dual-purpose Phase-1 operation is indeed optimal" is in Sec. II-D; Sec. II-C describes the Georgiadis-Tassiulas two-phase scheme (each packet repeated until received by at least one receiver), which the paper now cites for the uncoded-first property of that scheme instead of the unread NetCod paper. Sec. VI-E of (a) is titled "Numerical Evaluation" and (a)'s own footnote 6 refers to "Section VI-E"; (b) numbers it VI-D. The IEEE Xplore page (document 6145511) could not be fetched; the paper cites Sec. VI-E with the subsection title to remove ambiguity. Wang's experiments used random p_k and random directions with one fixed cardinality-compatible order; Prop. 4 (symmetric), Prop. 5 (independent, one-sidedly fair), Prop. 2 (K = 3), Defs. 1-2 checked. Consistency check: max of gamma.R over C_out is 1 for 300 random symmetric laws and < 1 on the one-sidedly fair set for 300 independent channels (float), as Wang's Props. 4-5 require; R* violates one-sided fairness (eps_1 R*_1 > eps_2 R*_2 > ...). GGT13 (arXiv:1009.1254v4): Thm. 3 parts 1-2 (symmetric; one-sided fair), Thm. 5 (N = 3), Sec. VII quote confirmed. Athanasiadou et al. (arXiv:1211.5358v5): N = 4 with "i.i.d. erasures across users" confirmed. Crossref metadata checked for all six entries (Wang DOI 10.1109/TIT.2011.2173723; GGT 10.1109/TIT.2013.2265692; Athanasiadou 10.1109/TNET.2014.2366435; GT09 NetCod pp. 54-61; El Gamal 10.1109/TIT.1978.1055885, 24(3):379-381); all bib fields match.

**Pass-2 novelty search (2026-12-14).** Web searches (extended) for K >= 4 / N = 4 broadcast erasure channel with feedback capacity, outer-bound tightness, packet-evolution suboptimality, and linear-network-coding capacity of broadcast PECs. Found and screened by abstract: Papadopoulos-Georgiadis arXiv:1311.7245 (N-user outer bound with side information; tight only for two users), Kuo-Wang arXiv:1312.1727 (relay networks), Heindlmaier-Bidokhti and related two-receiver memory/hidden-memory papers (arXiv:1410.0380, 1506.07198, 1612.01487), layered BEC with feedback (arXiv:1901.01877, 2109.03938), common-message and intermittent-feedback two-user papers (arXiv:1910.05912, 2005.14383), Wang's space-based LNC work for two-receiver/relay settings. None shows a gap between Wang's PE inner bound and the outer bound for K >= 4, or a converse for uncoded-first codes. Search not exhaustive (no Google Scholar citation crawl); the paper states the novelty claim as "to our knowledge" (Section I).

**Pass-1 novelty search (2026-12-14).** Web search ("broadcast packet erasure channel feedback K receivers capacity region outer bound not tight four receivers", extended mode); forward reading of GGT (2013) Sec. VII and Athanasiadou et al. (2016). No published explicit instance of a gap between Wang's PE inner bound and the permutation outer bound was found, nor a converse for uncoded-first schemes. The search was not exhaustive for 2016-2026 conference literature; the Pass-2 referee should repeat it (e.g., Google Scholar citations of Wang 2012).

## Round-by-Round Review Log

### Round 1 (2026-12-14, Pass-1 drafter)

- **Mathematical correctness.** Re-derived every step:
  - Lemma 2 (dual conditions) from Wang's (8)-(11) as printed (coefficient of each x and w variable).
  - Theorem 1 for K = 4, all cases of (9), and the lifting to K >= 5, including the monotonicity of nu and gamma_k >= nu_{k,S} (Appendix A); identity (6) by hand and in exact symbolic arithmetic.
  - Theorem 2 gap identity by hand; Lemma 3 by hand (relations, positivity of r) and by an exact FLINT certificate (all 20 non-tight permutations; the largest irreducible factor has degree 24 and 19,108 terms after substitution).
  - The uncoded-first converse line by line (genie side information of each receiver, the chain-rule and submodularity steps, the beta-split giving Phi_1, the typicality/conditioning argument and the n_1 > n event), and the reordering lemma (stored-pattern simulation, Fano bound on unreleased packets, memorylessness).
- **Independent computations.** A new exact-rational transcription of Wang's LP (my own code, not the earlier scripts) verifies the closed-form multipliers column by column on 95 laws (K = 4, 5, 6, independent, random correlated, exclusive reception) with a negative control. Values agree with the earlier HiGHS-derived certificates (e.g. 0.07135876% at (1/5, 2/5, 3/5, 4/5)), and a floating-point LP agrees with the certificate to 2.2e-16 at four channels.
- **Defects found in the source material and how the draft handles them:**
  1. Three earlier deficiency values had been rounded in the wrong direction (0.0714%, 1.0855%, 1.2734% stated as lower bounds). All Table II values are recomputed and rounded down (0.0713%, 1.0854%, ...).
  2. The background statement that Wang proved the outer bound loose for K >= 4 is wrong: Wang only reports no numerical gap. The paper quotes Wang's sentence verbatim and frames the result as showing that his inner bound is strictly smaller, not as contradicting his data (Remark 3: random directions miss the gap, which we reproduce).
  3. The uncoded-first definition must require the fresh-slot schedule to depend only on erasures (part (a) of Definition 2); without this, message-dependent skipping breaks the reduction. Included.
  4. A claimed "28-coordinate" description of the dual did not match the multipliers; the paper just says the multipliers take fewer than twenty distinct values.
  5. Dropped as unverified or unneeded: the continuity claim for the heavy-erasure limit (replaced by an explicit independent channel with exact certificate, 1.2838%); the claim that Gatzianas et al.'s CODE1/CODE2 are uncoded-first (not checked against their pseudocode); the numerical 4-cycle hierarchy and the epsilon_1 = epsilon_2 tightness conjecture (stated only as open question (ii)).
  6. The stage-collapse result for general cones is true by the direct-sum argument but concerns an LP that the paper does not otherwise use; it is demoted to Remark 4 with a sketch.
  7. The statement that Wang's PE schemes are uncoded-first is supported by Wang's construction (a packet with empty overhearing set can be a target only in a phase T = {k}); it is stated in prose, not as a numbered result, with the caveat about the nonzero scaling of coding coefficients.
- **Points for the Pass-2 referee to scrutinize.**
  - Lemma 5: the simulated erasure sequence has the i.i.d. law (stored patterns consumed only while unreleased), and receivers can reconstruct the simulated schedule (requires public erasure knowledge, which the converse allows).
  - Proposition 1: averaging the per-history inequality over the typical set with o(n) Fano terms; the genie gives Rx 2 only (C_3, C_4) and Rx 3 only C_4.
  - Whether the cited section number of Wang should be VI-D (arXiv) or VI-E (revised manuscript / published).
- **Formatting.** IEEEtran 12pt draftclsnofoot onecolumn; no amsthm; abstract 249 words, single paragraph, no math displays or citations; keywords; Section I comparison table; date line `Draft of December~14, 2026`; Acknowledgment with Lean-pending statement and verbatim Alphabet disclaimer.

### Pass 2 (fresh-context adversarial referee, 2026-12-14)

Referee did not write the paper; read the protocol, the manuscript, both versions of Wang (2012), GGT13 and Athanasiadou et al. directly, and wrote new code from scratch (`code/referee_pass2/`).

**Checks performed (all passed unless stated).**
1. *Lemma 1.* Each Lambda_prec is cut out by a superset of the constraints of the relaxed region (with (8) strict), so Lambda_prec is contained in it; closed convex polyhedron, hence contains the closed convex hull. Correct.
2. *Lemma 2 (dual conditions).* Re-derived the coefficient of every primal variable: x_T gives (Dx); w_{k;0->0} appears in (P2) for T = {k}, in (P3), and on the left of (P4) for every nonempty S with coefficient P(S), giving (Dinit); for S' nonempty, f(S\T'; [K]\S) = Pr[T' u E = S], the sum over S not in S' with k not in E, and p([K]\S') = Pr[k in E] + Pr[k not in E, E not in S'] give (Dw). Correct.
3. *Theorem 1, K = 4.* Checked (Dx) for all 11 sets with |T| >= 2; (Dinit) with equality for k = 1..4 (inclusion-exclusion for k = 2); (Dw) case by case: k = 3, 4 constant nu; k = 2 (the event {2 in E or {3,4} in T' u E} and its three values; {3,4} in T' u S forces S not in S'); k = 1 (|S'| >= 2 trivial; S' = {i}: dropping nonpositive terms gives nu_{1,{i}} p(C\{i}) = mu_{{1,i},1} <= 1). Nonnegativity uses p(2,3,4) <= D. Correct.
4. *Theorem 1, lifting to K >= 5.* Re-derived (Dx), (Dinit) (with equality, using the four-receiver equality), and (Dw) in the two cases S'_C nonempty (drop terms with S_C in S'_C using monotonicity and gamma_k >= nu^(4)) and S'_C empty (right side equals 1). Correct. Independent exact code: 245 laws, all variable coefficients >= 0, plus edge laws (p(1) = 0, p(2) = 0, p(2,3,4) = D, all mass on {1,3,4}); two negative controls fail as expected.
5. *Identity (6), gap formula (10), p(2,3,4)p(1,3) - p(2,3)p(1,3,4) = eps_3(1-eps_4)(eps_2-eps_1)*: exact symbolic cancellation (sympy). Correct.
6. *Lemma 3.* Difference equations re-derived by hand from the four facets; positivity of r_3, r_4 follows by hand (each is a positive multiple of a sum of positive terms), so only the 20 inequalities are computer-assisted. Independent sympy check by full expansion after the homogenizing substitution: all 20 numerators single-signed with the sign of the denominator; the four critical permutations are the only identically tight ones. Correct.
7. *Theorem 2 and Corollary 1.* t_Lrel(R*) <= 1/(1+g); open-cone argument via continuity of 1 - max_pi a_pi.R / gamma.R; lifting: a_pi.(R*,0) <= a_{pi|C}.R* by monotonicity of p, gamma_k on C depends only on the marginal on C. Correct for every K >= 4 and every independent channel with eps_(1) < eps_(2).
8. *Table II, Corollary 2, K = 5 remark.* Every printed number reproduced from exact rationals with directed rounding (t up, deficiencies and Psi down); R* in C_out checked exactly over all 24 permutations at each channel, including the exclusive-reception law. K = 5: printed 0.0659 % is valid (assumes only t_out >= 1); the exact bound is 0.0705 %.
9. *Lemma 4.* Correct after the repair below.
10. *Proposition 1.* Re-derived line by line: genie and side-information bookkeeping for all four receivers (including that Phase-1 outputs of each receiver are functions of its residual side information and the genie data); the receiver-3/4 step; the expansion of receiver 2's blocks and the bound on the subtracted terms; the beta-split; both submodularity steps (valid because A_12, A_13, A_14 are independent given M_234); the two Fano bounds at receiver 1; Phi_1, Phi_2 coefficients; the typical-set averaging; Pr[n_1 > n] -> 0. Correct.
11. *Lemma 5 (reordering).* The simulated erasure sequence reads, in an adapted order, from independent i.i.d. streams and never past a packet's first nonempty pattern, so it has the i.i.d. law; receivers reconstruct the schedule and their simulated outputs from the public erasures; U is a function of the simulated erasures, and given them M_U is uniform and independent of all outputs (part (b) of Definition 2), so E|U| <= H(M | outputs, E) <= 4 + eps_n n sum R; memorylessness gives mean excess E|U|/p(C). Correct.
12. *Theorem 3, Corollary 2.* Homogeneity of Psi and the delta -> 0 limit; openness by continuity at a strictly ordered channel. Correct.
13. *Prose claim that PE schemes are uncoded-first.* Checked against Wang Sec. V-C: phases and stages have fixed lengths n x_T, n w; the target of stage S is chosen among packets with overhearing set S (a function of past erasures); a packet with empty overhearing set is a target only in Stage 0 of Phase {k}, where it is sent alone. Plausible and now explicitly marked as interpretive only.
14. *Leakage, format.* No repository vocabulary in main.tex or references.bib; abstract 248 words, one paragraph, no math display/cite; Acknowledgment and disclaimer present.

**Defects found and fixed in this pass.**
1. *Overclaiming title and section heading.* "Packet-Evolution Coding Is Strictly Suboptimal" asserted suboptimality relative to capacity, which is unknown, and covered PE coding in general, whereas Theorems 1-2 concern Wang's (acyclic) PE inner bound. Title, PDF title, running head, README title, contribution item 2 and the Section III heading now say the inner bound is strictly inside the outer bound. The slug is unchanged.
2. *Lemma 4 hypothesis.* Required only "Z independent of the erasures"; the proof needs (M, Z) jointly independent of the erasures. Restated with this hypothesis and with conditioning on Z only (the only form used), proof rewritten; a sentence in Proposition 1 explains why it applies to Phase 2.
3. *Scope of Theorem 1 in the contributions and abstract.* "Every memoryless reception law" / "valid for all reception laws" -> laws in which two receivers have positive reception probability ("almost every reception law" in the abstract).
4. *Missing prior caveat.* Section I now quotes Wang's own remark that the acyclic construction is "potentially ... throughput suboptimal" (Sec. V-C), and describes his experiments accurately (random channels and random directions).
5. *Wang section numbering.* First citation now reads "Sec. VI-E, 'Numerical Evaluation'", unambiguous across versions.
6. *Uncited source for a scheme property.* The uncoded-first property of the Georgiadis-Tassiulas two-phase scheme is now sourced to Wang Sec. II-C (read) rather than the unread NetCod paper alone.
7. *Table I.* "deficiency up to >= 0.1369 %" -> "deficiency >= 0.1369 % at one channel".
8. *Abstract hedge.* "contains the packet-evolution schemes" -> "... up to scaling".
9. *Appendix B.* Now records the second, independent implementation (full expansion) of the 20-inequality certificate; Remark 1 records the second dual-feasibility implementation.

**Not changed (judgement calls).** Remark 4 (stage collapse) is a sketch, clearly labelled and unused; kept. The K = 5 value 0.0659 % is valid and consistent with the drafter's script; kept, sharper value noted above.

**Build.** `python3 scripts/check_papers.py --compile erasure-bc-pe-suboptimality --strict-bib`: "Checked 138 manuscripts: 0 error(s), 0 warning(s)"; 19 pages; no overfull boxes or undefined references for this slug.

## Known Limitations / Fatal Weaknesses (if any)

- The capacity region at R* is untouched; the main theorems are about an inner bound and a restricted code class.
- Theorem 3 is for K = 4 only, and its gap is small (at most 0.1369% among the channels evaluated; not optimized here).
- No Lean formalization; Correctness cannot exceed 4 until it exists.

## Concrete Next Steps

1. Pass 2 done (this ledger). Any further round should target the Lean formalization.
2. Lean 4 formalization of Theorem 1 (weak duality with explicit symbolic multipliers over a finite index set; parametric in the reception law) and of the identities in Theorem 2; then of Lemma 4 and Proposition 1 if feasible.
3. The slug is registered in `build.py` PAPER_PROBLEMS; run `python3 build.py` after merging.
4. Coordinator re-verification of any Lean modules (`lake build`, `leanchecker`, axioms) before validation.
