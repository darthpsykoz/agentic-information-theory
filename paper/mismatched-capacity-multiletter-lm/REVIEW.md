---
paper: mismatched-capacity-multiletter-lm
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
paper_type: full-paper
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Pass 2 fresh-context referee: no mathematical gap found in the converse (Theorems 1-2, Lemmas 1-4), the certificate constructions, the LP duality (incl. eta = 1), the padding lemma or the collapse results; the Appendix B certificate was re-run and its rounding directions confirmed. Two minor misstatements (the not-parallel remark after Prop. 3 and the Open Problem 12 claim) and several attributions were corrected. Scores C4/N4/S4/E4; Full Paper by depth. Held at major-update only by the remaining Lean gate coverage and residual primary-source checks."
next_steps: "1. Lean 4 formalization under PaperProofs of Theorems 1-2, Lemmas 1-4, Propositions 3-5, Corollaries 1-4 and Example 1 (priority: Lemma 2 second-moment bound, Lemma 3 drift identity, the Fano step, Prop. 3, Prop. 4 duality), or demotion of any unformalized item to a labelled remark. 2. Inspect still-unread primary sources: Somekh-Baruch 2015 journal (confirm the 2013 bounded-metric claim was dropped), Somekh-Baruch ISIT 2015 multi-letter converse paper (consider citing), SSMG15 journal numbering, Scarlett-Martinez-Guillen i Fabregas 2016, Somekh-Baruch 2015 achievability, Balakirsky 1995, Hui 1983, Csiszar-Korner 1981, Lapidoth 1996, Ganti-Lapidoth-Telatar 2000, Somekh-Baruch 2022. 3. Recommended for a T-IT audience: one paragraph explaining why the argument avoids the near-tie obstruction (cf. the 2013 preprint and SB18 Thm 3). 4. Coordinator: kernel re-checks, stamp check, check_papers, build.py registration (category channel-capacity is an existing label, used by 11 papers)."
tags: [mismatched-decoding, mismatch-capacity, lm-rate, csiszar-narayan-conjecture, converse, product-space-improvement, threshold-decoding, change-of-measure]
---

# Peer Review & Editorial Ledger: `mismatched-capacity-multiletter-lm`

## Editorial Verdict

- **Status:** **In review/revision** (`major-update`). Pass 0/1 drafting and self-audit only. Under the project decision for this paper (draft first, Lean later), the Lean gate (§1.6) is the blocking item, together with a fresh-context referee pass.
- **Preprint category (proposed): Full-Paper Preprint.** The decision rests on contribution depth, not length:
  - (i) The paper settles a 1995 open problem (CN95 Problem 6, the monograph's Open Problem 11) for two natural and broad classes. Full-support channels form an open dense set of DMCs, and binary-input channels are the class where the only earlier claimed single-letter converse (Balakirsky 1995) failed.
  - (ii) It brings CN95 Problems 5 and 7 along for these classes.
  - (iii) It introduces a reusable converse tool: support-preserving resampling at rate n^{-1/2}, a chi-square change of measure, and a second-moment bound on the largest score advantage. The tool comes with an exact linear-programming characterization of its reach and a collapse theorem for its natural generalizations.

  The proof core is about two pages, and a referee may argue for a Note (see Strongest Case for Rejection).
- **4-axis self-scores (drafting agent; a fresh referee must rescore):**
  - **Correctness & Rigor:** `4/5`. No gap found on independent re-derivation; see the round log. Not `5/5` because the rubric requires Lean or certified numerics for every numbered result, and all own results were `NONE` at drafting.
  - **Originality & Technical Novelty:** `4/5`. Sources checked: CN95, the 2020 monograph, Somekh-Baruch 2018, Scarlett 2026, Molina-Guillen i Fabregas 2026 and Liu-van Handel-Verdu. None proves the maximum-metric conjecture for any class beyond erasures-only and dominated metrics, and none uses a drift-creating change of measure. The closest technique is the Liu-van Handel-Verdu "smoothing-out" method (semigroup with the true channel as stationary law, plus reverse hypercontractivity). That method is credited, and the difference is stated in Sec. I-C.
  - **Significance & Scope:** `4/5`. It resolves a long-standing conjecture for generic (full-support) channels and all binary-input channels. The sparse-support and zero-metric cases are untouched, and that is where the combinatorial difficulty of zero-error and Sperner capacities lives.
  - **Clarity, Conciseness & Exposition:** `4/5` (self). The paper gives a roadmap before the proof, a comparison table, and a five-step proof with every constant explicit and uniform in n. Routine padding and the certified numerics are in the appendices. The source attempt scored 2/5 here; this draft was rebuilt from scratch.
- **Standalone compliance:** Zero codebase leakage checked by `check_papers.py` patterns plus a manual read. No repository paths, agent names or process artifacts appear.
- **Build check:** `python3 scripts/check_papers.py --compile mismatched-capacity-multiletter-lm` reports no errors for this slug (see the round log).

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **The "smoothable" regime only.** The hard combinatorial content of mismatched decoding is the zero-error, Sperner and graph-capacity behavior, and it lives in sparse supports and zero metrics. Proposition 5 shows the method cannot reach those cases. A strict AE could call full support the easy regime. *Response:* full support was nonetheless open. The binary-input class contains sparse channels, including the Scarlett et al. counterexample, where (A) holds without full support. Example 1 pins down exactly where the method stops.
2. **Still multi-letter and non-computable.** The characterization does not give a computable formula, and no rate of convergence for C_LM^(k) is given. *Response:* this is intrinsic to the conjecture as posed. The corollaries (exponential error, threshold decoding, a strict gain on the SSMG channel) are concrete operational consequences.
3. **Half of the statement is known.** The domination ("second test") case is CN95 Thm 3 transported by their remark (2). *Response:* this is credited explicitly as Proposition 2. The new content is Theorem 1 and Proposition 3.
4. **Short proof, so a Note?** The core proof is about two pages. *Response:* the category is decided by depth, not page count. A referee could still reasonably classify the paper as a strong Note. If Novelty or Significance is rescored to 3, it should go to Note.
5. **Corollary 4 rests on a cited numerical upper bound** (SSMG15 (10)). It is conditional, and it is stated as such. The lower side (11) was independently re-certified.
6. **Prior announcement.** Somekh-Baruch's 2013 arXiv v1 announced a proof of the conjecture for bounded metrics. Her own 2018 paper and the 2020 and 2026 surveys treat the conjecture as open. We did not locate the flaw in the 2013 argument, and the manuscript does not claim to.

None of these is a correctness objection.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Project decision: draft first, Lean later. `CITED` = published input; `NUMERIC` = certified computation; `NONE` = own result not yet formalized.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Proposition 1 (achievability, exponential error below C_LM^(k)) | CN95 Prop. 1, eq. (17), Sec. V remark after Problem 5 | `CITED` |
| Proposition 2 (domination case) | CN95 Thm. 3 + remark (2); three-line transport proof in text | `CITED` |
| Definition 1 (drift certificate) | n/a (definition) | n/a |
| Theorem 1 (C_q = lim C_LM^(k) under a drift certificate) | none yet | `NONE` |
| Theorem 2 (finite-length converse, explicit constants) | `InfoTheory.PaperProofs.MismatchMultiletterLM.finiteConverse_disagreement` proves the per-symbol class disagreement bound after expurgation and with the manuscript coupling hypotheses. The expurgation, coupling construction, and Fano steps to the LM rate bound remain open in Lean. | `WEAKER` |
| Lemma 1 (contiguity, chi-square) | `InfoTheory.PaperProofs.MismatchMultiletterLM.contiguity` proves both printed inequalities for any event, including the pessimistic-tie error set. | `MATCH` |
| Lemma 2 (second-moment bound on largest advantage) | `InfoTheory.PaperProofs.MismatchMultiletterLM.secondMomentAdvantage` proves the oscillation, variance and rare-event expectation argument with the printed bound, given the error-probability estimate from Lemma 1. | `MATCH` |
| Lemma 3 (drift) | `InfoTheory.PaperProofs.MismatchMultiletterLM.driftBounds` proves both drift inequalities with product redraws, the same word marginals, and the manuscript's score-feasibility hypothesis. | `MATCH` |
| Lemma 4 (limit / padding) | none yet | `NONE` |
| Proposition 3 (certificates: common-support set / full support; binary iff b > l) | `InfoTheory.PaperProofs.MismatchMultiletterLM.commonSupport_certificate`, `fullSupport_certificate`, and `binaryCertificate_domination_iff` cover the common-support construction and both binary equivalences. | `MATCH` |
| Corollary 1 (full-support DMCs) | none yet | `NONE` |
| Corollary 2 (binary-input DMCs) | none yet (uses Prop. 2 `CITED`) | `NONE` |
| Corollary 3 (CN95 Problems 5, 7; constant margin) | none yet (inputs CN95 Sec. V, SB18 Thm. 1 `CITED`) | `NONE` |
| Corollary 4 (strict multi-letter gain on SSMG channel) | own deduction `NONE`; input SSMG15 (10) `CITED`; input SSMG15 (11) `CITED` and re-certified `NUMERIC` | `NONE` |
| Proposition 4 (LP characterization) | `InfoTheory.PaperProofs.MismatchMultiletterLM.noDriftObstruction` proves that a drift certificate excludes every circulation satisfying the three obstruction conditions. The converse via linear-programming duality and the cycle characterization of domination remain open in Lean. | `WEAKER` |
| Proposition 5 (tensorization; collapse of generalized certificates) | none yet | `NONE` |
| Example 1 (ternary sparse channel outside the method) | `InfoTheory.PaperProofs.MismatchMultiletterLM.sparseExample_obstructions` proves distinct classes and failure of both original tests for arbitrary row laws on the specified supports. The conclusions about blocking and generalized certificates depend on Proposition 5. | `WEAKER` |
| Appendix B enclosures (R1 >= 0.2403966, R0 >= 0.0356005, LM dual >= 0.136874) | `paper/mismatched-capacity-multiletter-lm/code/certify_superposition_bound.py` (Decimal interval arithmetic, 60 digits, outward rounding, exp/ln widened by 1e-55 relative; prints `ALL CERTIFIED`) | `NUMERIC` |

`InfoTheory.PaperProofs.MismatchMultiletterLM` and its support modules passed the targeted builds, kernel replay and standard-axiom guard. The Lean proofs use real log scores, so the manuscript metric is recovered by exponentiation. Class equality in Lean means exactly that a pair of log scores has a constant difference on the output alphabet. In Lemmas 2–3 the error hypothesis is the bound supplied by Lemma 1, and Lemma 3 verifies the conditional redraw law and the cancellation from the common word marginal.

Counts: `MATCH` 4, `WEAKER` 3, `NONE` 7, `CITED` 2 numbered results, and `NUMERIC` 1 appendix certificate. No new Lean declaration uses a cited result as a hypothesis.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Csiszár–Narayan 1995 | Published IEEE T-IT 41(1) scan (author-hosted) | `https://user.eng.umd.edu/~prakash/Csiszar%20%26%20Narayan-IT%201995.pdf` | Def. 1; Examples 1–6; remark with (2); Prop. 1 and (8)–(9); Lemma 1; (17); Thm. 2; Thm. 3 and proof; Sec. V Problems 1–8, remarks after Problems 5 and 6 |
| Scarlett–Somekh-Baruch–Martinez–Guillén i Fàbregas 2015 | arXiv:1508.02374v1 (extended version; journal version not inspected) | `https://arxiv.org/pdf/1508.02374v1` | (1)–(4), (7)–(8), (9)–(13), Sec. II "Other Achievable Rates" and full-support variant remark, Sec. III-B/C/D incl. (44)–(56). Note: plain `pdftotext` scrambles row 2 of W in (9); the layout extraction gives W(.\|1) = (0.1, 0.1, 0.8), which reproduces the published 0.136874 |
| Scarlett–Guillén i Fàbregas–Somekh-Baruch–Martinez 2020 (monograph) | Publisher PDF (author homepage) | `https://guillen.eng.cam.ac.uk/files/books/fnt_mismatch.pdf` | Ch. 8: (8.1)–(8.13), Lemmas 8.1–8.2, Thm. 8.4–8.7, Sec. 8.3 discussion; Ch. 10 Open Problems 10–14; bibliography entries |
| Somekh-Baruch 2018 | arXiv:1805.10695v1 (accepted version) | `https://arxiv.org/pdf/1805.10695` | Abstract; Sec. I; Thm. 1; Thm. 3; Cor. 2 |
| Somekh-Baruch 2013 | arXiv:1309.7964v1 (only version) | `https://arxiv.org/abs/1309.7964` | Abstract (announces proof for bounded metrics); Sec. I. Flaw not located |
| Scarlett 2026 | arXiv:2609.28109v1 | `https://arxiv.org/pdf/2609.28109v1` | Sec. 1, 1.1, 1.2 ("remains open for the standard maximum-metric decoder"); App. A (Lemma 1 correction, does not affect (10)); bibliography (used for journal details) |
| Molina–Guillén i Fàbregas 2026 | arXiv:2604.17964v2 | `https://arxiv.org/pdf/2604.17964v2` | Abstract; Sec. I (list of known cases; stochastic-decoding analogue) |
| Merhav–Kaplan–Lapidoth–Shamai 1994 | Published version (author homepage) | `https://www.ee.technion.ac.il/people/merhav/papers/mismatch.pdf` | Abstract only (random-coding capacity interpretation) |
| Asadi Kangarshahi–Guillén i Fàbregas 2021 | arXiv:2004.01785v2 | `https://arxiv.org/pdf/2004.01785` | Abstract, Sec. I (multi-letter version does not improve) |
| Liu–van Handel–Verdú | arXiv:1812.10129v2 | `https://arxiv.org/abs/1812.10129` | Abstract; Secs. 2–3 skimmed (semigroups with true-channel stationary law) |
| Hui 1983; Csiszár–Körner 1981; Lapidoth 1996; Ganti–Lapidoth–Telatar 2000; Balakirsky 1995; Scarlett–Martinez–Guillén i Fàbregas 2016; Somekh-Baruch 2015 (both); Somekh-Baruch 2022 | Not inspected; cited only for statements restated in the monograph, SSMG15 and Scarlett 2026 (citing-work evidence, §1.3 route 6) | — | No theorem or equation numbers cited from these |

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

- **Mathematical correctness.** I re-derived every step of the source attempt (codex-new-r1-a) and of the two follow-up audits, independently and in this order: expurgation, distinctness and injectivity of u, coupling, contiguity (chi-square factorization), the Doob-martingale variance bound with |d_i| <= B, the second-moment step (E G)^2 <= pi (Var G + (E G)^2), the drift identity and cancellation of potentials, Fano with concavity, the padding lemma, both certificate constructions, the LP duality (including the eta = 1 corner), and the tensorization/collapse proofs. No mathematical error was found. Changes relative to the source:
  1. **Simplification.** Constant composition is *not* needed under (A). Only expurgation to maximal error 2 epsilon is used, which removes the |X| log(n+1) term from the finite-length bound. It is needed only in the domination case (CN95), where potentials must cancel almost surely.
  2. **Constant B.** B is redefined as the maximal oscillation of Delta_{xz}, which is at most 2 range(log q). The source used 4 max|log q|. The variance bound is proved self-contained, with no external Efron–Stein citation.
  3. **Limit lemma.** It now has a complete padding proof (Appendix A). The monograph's (8.11) argument covers only multiples of k. (Only C_LM^(n) <= sup_k is needed for the converse.)
  4. **Attribution (referee correction adopted).** The domination ("second test") case is CN95 Thm 3 + remark (2) and is stated as cited Proposition 2 with a three-line transport proof. The new cases are (A): all full-support channels, and binary-input channels with b > l.
  5. **Binary-input "iff".** Proposition 3(b) is strengthened to an iff: (A) holds iff b > l (when 0 and 1 are in different classes). Proof: add the two constraints.
  6. **Corollary 4.** The superposition lower bound (SSMG15 (11)) is now independently certified by interval arithmetic at the published parameters. The certified margins are R1-bound - 0.2403966 = 6.7e-8 and R0-bound - 0.0356005 = 1.3e-7. The upper bound (10) remains cited. Scarlett 2026 App. A states that the Lemma 1 correction does not affect it.
  7. **Tie-breaking.** The remark on uniform random tie-breaking is reduced to the general fact that pessimistic error <= 2 x random error, so C_q is unchanged for every (W, q).
  8. **Prior technique credited.** The Liu–van Handel–Verdú "smoothing-out" method is credited, and the difference (drift-creating V rather than a semigroup stationary at W; chi-square change of measure rather than reverse hypercontractivity) is stated.
  9. **Somekh-Baruch 2013.** Described neutrally: an announced proof, with the author's later work and the surveys treating the problem as open. The manuscript makes no claim about where that argument fails.
  10. **Problem numbering.** The caller's brief said "Problems 5 and 7"; the conjecture itself is CN95 Problem 6, and the manuscript states all three precisely.
- **Novelty and literature check.** As logged above. A web search (Dec. 2026, "Csiszár–Narayan conjecture mismatch capacity multi-letter LM rate proof full support channel 2026") found no proof for the maximum-metric decoder.
- **Standalone and formatting check.** IEEEtran 12pt one-column, newtxtext, no amsthm, abstract 250 words (no displays, cites or refs), IEEEkeywords, \markboth short title, \thispagestyle{plain}, \thanks with contact, companion URL and repository URL, and the Alphabet disclaimer in the Acknowledgment. The disclosure in \thanks and the Acknowledgment states accurately that Lean formalization is pending and that only the numerical certificate is machine-checked. All 19 bib entries are cited. The Draft date line matches last_reviewed.
- **Issues identified and resolved during drafting.** The abstract was over 250 words (trimmed). An overfull hbox in Appendix B was split into an align. A heuristic sentence on the Example 1 obstruction is now labelled "Heuristically". An unverified claim that single-letter upper bounds "do not match sup_k C_LM^(k) in general" was removed.

## Known Limitations / Fatal Weaknesses (if any)

- The paper does not cover sparse supports outside (A) or domination (Example 1 is open), or metrics with zeros.
- The finite-length bound loses O(eps^{1/4} log(1/eps)) and is not a strong converse (CN95 Problem 4 remains open).
- Corollary 4 is existential (no explicit k). By the source's floating-point multi-start search, which is not cited in the paper, no improvement exists at k <= 4. SSMG15 report none at k = 2.
- Corollary 4 is conditional on the published numerical upper bound C_LM <= 0.136900 (SSMG15 (10)), which was not re-certified here.

## Open Issues for the Fresh Referee

1. Audit Step 1 (distinctness and injectivity of u under pessimistic ties) and Lemma 2 (the conditional range of d_i; the factor B, not B/2).
2. Check the claim that potentials cancel using only equality of the marginals of X and Z (no constant composition).
3. Check Proposition 4's dual, in particular the eta = 1 case, and Proposition 5(b)'s use of a stationary distribution of K_x on S_x.
4. Re-run `code/certify_superposition_bound.py` and confirm that the dual formulas in Appendix B match SSMG15 (7)–(8) and Scarlett 2026 (6)–(7).
5. Decide Full Paper vs Note, and test the novelty claim against change-of-measure and blowing-up converses not yet searched.

## Concrete Next Steps

1. Run a fresh-context adversarial referee pass (Pass 2).
2. Formalize in Lean 4 under PaperProofs, or demote unformalized items to remarks.
3. Close the primary-source checks listed in `next_steps`.
4. Coordinator re-verification (lake build, leanchecker, #print axioms), stamp check, `check_papers.py --compile`, and registration in build.py.

---

## Round 2 — fresh-context referee (2026-12-13, Pass 2)

Independent referee. I did not draft the paper. I read MANUSCRIPT_STANDARDS.md, the source attempts (codex-new-r1-a, the resampling-reach dead end, and the referee-codex-r1a confirmation), main.tex, references.bib, README.md and code/, and I re-derived every proof before comparing my derivations with the earlier audits. No Lean was run (task constraint). No state-changing git.

### Scores (four axes)

| Axis | Score | Reason |
|---|---|---|
| Correctness & Rigor | **4/5** | I found no gap in any numbered result. The score is not 5/5 because of the Lean gate: all 14 own numbered results are `NONE`. Two minor misstatements were found and fixed (listed below). |
| Originality & Novelty | **4/5** | Using a *drift-creating*, support-preserving resampling law V ≠ W, together with a chi-square change of measure and a second-moment bound on the largest advantage, is new as far as I can find. The closest prior device is Liu–van Handel–Verdú's simple semigroup. It also redraws a fraction of order n^{-1/2} of the output symbols, but it draws them from the true law. The paper now states this closeness explicitly. |
| Significance & Scope | **4/5** (borderline 5) | Settles CN95 Problem 6 (monograph Open Problem 11) for an open dense set of channels and for all binary-input channels with q > 0. Brings Problems 5 and 7 (Open Problem 10) along for these classes, and gives a strict C_LM^(k) > C_LM^(1) on the SSMG channel. Not 5 because zero metrics and sparse supports, where the zero-error, Sperner and graph-capacity structure lives, are untouched, and the characterization stays non-computable. |
| Clarity & Exposition | **4/5** | Clear roadmap: barrier, then new ingredient, then a five-step proof. Constants are explicit, and the routine padding and numerics are in appendices. 19 single-column pages. No proof-dump. |

**Disposition:** `major-update`. **Paper type: Full Paper**, by depth: it materially advances a major open problem and gives a reusable converse tool with an exact LP characterization of its reach. It is not a Note. Novelty, Significance and Exposition are all ≥ 4. The only failing threshold is Correctness 5/5, which here means the Lean gate.

### Strongest Case for Rejection

A two-page argument claims to settle, for generic channels, a conjecture that has been open since 1995. A 2013 preprint announced a proof for bounded metrics and later work treated the conjecture as open again. Until every step is kernel-checked, the prior probability of a subtle error is high. The technique is also a close cousin of the Liu–van Handel–Verdú smoothing-out method: an n^{-1/2} fraction of the outputs is resampled, and only the target law and the analytic inequality change. The method provably stops short of sparse supports and zero metrics (Prop. 5, Example 1), which are the combinatorially hard instances, and the conclusion remains a non-computable multi-letter formula.

*Referee's answer:* I attacked exactly the near-tie loophole (see below) and found no gap. The closeness to smoothing-out is now stated in Sec. I-C. The limitations are stated candidly in the paper. None of these is a correctness objection, and none rules out a Full Paper.

### Drafter's flagged items

1. **Step 1, under pessimistic ties.** Distinctness holds: a repeated word has ε_m = 1 > ε′, so every copy is expurgated. Injectivity of u holds: u(x) = u(z) makes s(z,·) − s(x,·) a constant κ. Then x (if κ ≥ 0) or z (if κ < 0) is never decoded by the *original* code, which contradicts ε_m ≤ ε′ < 1. ✓
2. **|d_i| ≤ B.** One coordinate change moves each Σ_j Δ_{x_j z_j}(y′_j) by an oscillation of Δ_{x_i z_i}, which is at most B. So the maximum G_x moves by at most B. The Doob increment is an average of such differences over the independent remaining coordinates, so |d_i| ≤ B and Var ≤ nB². (Efron–Stein would give nB²/2. This is not needed.) ✓
3. **η = 1 in the LP dual.** I re-derived the dual from the Lagrangian: the coefficients of c, a and V_x(y) give exactly (i), Σ_diff Q + η = 1, and μ_x ≥ max_{S_x} Σ_z QΔ. If η = 1, then Q lives on same-class pairs, where Δ_{xz} ≡ s_z(y*) − s_x(y*). The circulation then sums to 0, which contradicts ≤ −1. ✓ Primal feasibility (a_x = s_x(y*), c very negative) and boundedness (c ≤ 1) hold, so strong duality applies. ✓
4. **Padding lemma.** H(X_p) = 0. The output law of the padding block is the true law, so its expected score is the same under P̃ and P_n × W^n. The block average P̄ is feasible, and convexity of I in the channel finishes the proof. The m = 0 case is trivial. It gives lim = sup for all n, not only along multiples of k (the monograph's (8.11) argument covers only products). ✓
5. **Constant composition not needed under (A).** Potentials enter only through E Σ_i a_{Z_i} − E Σ_i a_{X_i}, and Z and X are both uniform on C′. ✓ Under domination the cancellation is needed pathwise. That is why the CN95 route (Prop. 2) passes to constant-composition subcodes, which the derivation does. ✓
6. **Binary iff b > l (for 0 ≁ 1).** Adding the two drift constraints gives b − l ≥ 2c. The point masses with a_1 − a_0 = (b+l)/2 and c = (b−l)/2 give equality. Domination is equivalent to b ≤ a_1 − a_0 ≤ l. ✓ For SSMG: b = 0 and l = log 0.5. D = 9 (χ²(δ_1‖W_1) = 1/0.1 − 1), and B = log 2.72. ✓

### Line-by-line audit (all ✓ unless noted)

- **Lemma 1:** χ²(W_t‖W) = t²χ²(V‖W), so the product is ≤ e^{τ²D}, and Cauchy–Schwarz gives the bound. p ≥ √ε′ ensures ε′ < 1. ✓
- **Lemma 2:** {G > 0} ⊆ A_x. The step (EG)² ≤ π(Var + (EG)²) gives (EG)² ≤ π nB²/(1−π) ≤ p nB²/(1−p), because x/(1−x) is increasing. ✓
- **Lemma 3:** Ỹ_i given (X,Y,Z) has law V_{X_i}, because Z depends on X only through Y, and ξ is independent of everything. The (1−t) term is ≥ 0 by LM feasibility. The upper bound holds pointwise, s(Z,Y′) − s(X,Y′) ≤ G_X(Y′), because Z ∈ C′ a.s. (P̃_Z = Unif(C′)). Y′ | X = x has law W_t^n(·|x). ✓
- **Theorem 2:** The arithmetic t c n = cτ√n gives (B/(cτ))√(p/(1−p)). The Fano step is per coordinate over the class alphabet (≤ |X| classes), followed by concavity and monotonicity of h on [0, 1/2]. log M ≤ log M′ + log 2. ✓ **Uniformity in n:** the constants depend only on (B, c, D, |X|). ✓
- **Theorem 1:** Fix ε, then γ, then let n → ∞. Only C_LM^(n) ≤ sup_k is needed; Lemma 4 is used only for the existence of the limit. ✓
- **Prop. 2 transport:** d′ = d + a_x + (b(y) − max log q) with d = max log q − log q, which is CN95 (2) with c = 1. d′ vanishes on supports, so it is erasures-only in the CN95 §II sense ("d(x,y) = 0 whenever W(y|x) > 0"). CN95 Thm 3 then applies. The LM constraint is invariant because both marginals are fixed. ✓
- **Prop. 3(a):** I verified the identity ⟨V_x, Δ_xz⟩ = a_z − a_x + (λ/2)‖r_z − r_x‖². Positivity needs λ ≤ (|T| max|r|)^{-1}, and T ⊆ ∩S_x gives the support condition. ✓
- **Prop. 5(a)/(b):** For the lifting, the tail contributes Δ = 0, and the max over S_x × S_w̄ reduces to the max over S_x. For the stationary distribution of K_x, (w_x K_x = w_x) gives ⟨w_x, Δ⟩. In the μ < −1 case, dividing by a negative number flips the inequality into strict domination with potential −a/|1+μ|. ✓
- **Example 1:** I checked the witness Q(0,2) = Q(2,0) = 1 (sum −1) and the positive cycle 0→1→0 (weight 2). ✓
- **Corollaries 1–4:** each follows from its inputs. In Cor. 3, (ii) uses CN95's "Clearly, threshold d-capacity can never exceed d-capacity" and the lower bound C^(∞) quoted before Problem 7. (iii) uses SB18 Thm 1 under its boundedness assumption (7), which q > 0 satisfies. In the q-equivalent case 0 ∼ 1 the drift certificate is trivial, and Cor. 2's side remark is correct. ✓
- **Remark on tie-breaking:** pessimistic error ≤ 2 × uniform-random error. ✓

### Errors found and fixed in this round (main.tex / references.bib)

1. **Math error (minor), the remark after Prop. 3(b).** "Score rows of distinct classes are not parallel" is neither necessary nor sufficient. For example, (1,2) and (3,4) are not parallel yet Δ is constant, while (1,2) and (2,4) are parallel yet Δ is not constant. It is replaced by the exact condition Δ_xz(y_1) ≠ Δ_xz(y_2) for x ≁ z.
2. **Overclaim, Conclusion (3).** "An explicit k ... would also give an analytical proof of the strict gap [Open Problem 12]" is false, because an explicit k found numerically is not an analytical proof. It now lists the two goals separately and notes that Cor. 4 rests on numerical bounds.
3. **Example 1.** "Whether C_q = sup_k C_LM^(k) for this channel is open" asserted a literature fact that nobody has checked. It is now "We do not know whether".
4. **SB18 "constant margin".** SB18 normalizes the metric by 1/n (its eq. (5)), so a constant δ-margin is a margin *linear in n* in the total score. The intro now says so. Without that, readers could misread Table I and the barrier discussion.
5. **Liu–van Handel–Verdú.** The paper now states that their simple semigroup also redraws an n^{-1/2} fraction of outputs, from the true law (arXiv v2 Sec. 2, eq. (2.15) and Sec. 3.1; "≈ n^{-1/2} fraction of coordinates"). The bib entry is upgraded from arXiv to the published Math. Stat. Learn. 2(2):103–163, 2019.
6. **Prop. 4 follow-up sentence.** "For rational data ... exact LP": log q is rarely rational. It is reworded to exact arithmetic on Δ.
7. **Remark after Cor. 4.** "A loss of δ ≤ 10^{-3}": δ is not the rate loss. Reworded.
8. **\thanks.** "Lean 4 formalization ... in progress" was inaccurate, since no PaperProofs module exists. It is now "pending".

After these edits, `python3 scripts/check_papers.py --compile mismatched-capacity-multiletter-lm` reports 0 errors for this slug. A separate tectonic build shows no overfull hboxes or undefined references (only underfull boxes from the URLs in \thanks). `stamp_paper_dates.py --check` returns rc = 0. The abstract has 249 words, with no cite, ref or display. All 19 bib entries are cited. A grep found no leakage terms.

### Numerical certificate (Appendix B)

I re-ran `python3 -I code/certify_superposition_bound.py`. It prints `ALL CERTIFIED` in 0.04 s, with LM dual ≥ 0.13687462585018, R1 ≥ 0.24039666712597 and R0 ≥ 0.03560063596492. I checked the rounding directions:
- +, −, ×, ÷ use ROUND_FLOOR/ROUND_CEILING contexts on the correct endpoints, and division asserts a positive denominator.
- exp and ln are monotone and widened outward by a relative 1e-55, which exceeds the half-ulp error at 60 digits.
- The products in `wprob` are exact (few digits, default 28-digit context).
- Only lower endpoints are compared with the published constants. The printed truncation of positive lower endpoints rounds down.

The formulas match SSMG15 (4), (7)–(8), (46)–(56). The published constants (R0, R1) = (0.0356005, 0.2403966) and the parameters agree with arXiv v1 Sec. III-D. The sum/2 = 0.13799855 ≥ 0.137998. ✓ The upper bound (10) is cited, not re-derived. Scarlett 2026 App. A, eq. (112), confirms that the corrected penalty 2.4260308e-5 is still below the 2.5e-5 SSMG added, so (10) stands. ✓

### Primary sources inspected this round (versions)

| Source | Version | Checked |
|---|---|---|
| Csiszár–Narayan 1995 | Published T-IT scan, author-hosted (UMD) | Def. 1 (strict d-decoder, ties are errors; average or maximal error), the e.o.-metric definition in §II ("d(x,y) = 0 whenever W(y\|x) > 0"), the remark with (2) (d̃ = c(d + a(x) + b(y)), constant-composition subcodes), Prop. 1, (17), Lemma 1, Example 6, the "We believe that the bound in (17) is tight" sentence before Thm. 3, Thm. 3 and its proof, and the exact wording of Problems 4–7 in §V. Problem 5: "If R < C_d(W), do there exist codes with d-decoder, rate approaching R, and probability of error decaying to zero exponentially…?" Problem 6: "Does C_d^(∞)(W) equal C_d(W) for every DMC and decoding metric d?" Problem 7: "Is the threshold d-capacity of a DMC always equal to its d-capacity?" The manuscript's paraphrases are accurate. |
| SSMG15 | arXiv:1508.02374v1 | (3)–(8), (9)–(13), §II "Other Achievable Rates" (no improvement at k = 2 in a two-decimal brute-force search over Q^(2); "it may still be that C_LM^(k) > C_LM for some k > 2"), the full-support variant [0.97 0.02 0.01] ("observed", not certified), §III-C (44)–(45), §III-D (46)–(56). Journal version not inspected; this is non-blocking because the paper says the numbers are arXiv numbers. |
| Scarlett–Guillén i Fàbregas–Somekh-Baruch–Martinez 2020 | Publisher PDF (author page) | §8.3 (8.9)–(8.13), Thm. 8.4, "remains unresolved in general", Open Problems 10–12. FnT 17(2–3):149–400. ✓ |
| Somekh-Baruch 2018 | arXiv:1805.10695 | §I ("remains an open question"), eq. (5) normalization, (11)–(12) margin, Thm. 1 (assumption (7)), Thm. 3 (rational metric, o(1/n)), Cor. 2. ✓ |
| Somekh-Baruch 2013 | arXiv:1309.7964v1 (only version) | The abstract does claim "Csiszár and Narayan's conjecture is proved for bounded metrics". The manuscript's neutral wording is accurate. |
| Scarlett 2026 | arXiv:2609.28109v1 | §1.2 ("This conjecture remains open for the standard maximum-metric mismatched decoder"), App. A (112). ✓ |
| Molina–Guillén i Fàbregas 2026 | arXiv:2604.17964v2 | Abstract and §I list of known cases (ML-equivalent, BIBO, erasures-only, constant margin). ✓ |
| Asadi Kangarshahi–Guillén i Fàbregas 2021 | arXiv:2004.01785v2 | Abstract: "the multiletter version of the bound cannot improve". ✓ |
| Merhav–Kaplan–Lapidoth–Shamai 1994 | Published PDF (author page) | Abstract: the LM rate is "the highest achievable rate in the random coding sense". ✓ |
| Liu–van Handel–Verdú | arXiv:1812.10129v2 and the published citation (Math. Stat. Learn. 2019) | Simple semigroup (2.15) and its conditional version in §3.1, the n^{-1/2} fraction. ✓ |

**Prior-proof search (2013–2026):** I ran web searches on the Csiszár–Narayan conjecture, mismatch capacity converses and full-support channels, and checked the citing works above. I found no proof for the maximum-metric decoder beyond erasures-only/domination (CN95) and the variants in Table I. One uncited related work turned up: Somekh-Baruch, "Multi-letter converse bounds for the mismatched DMC with an additive metric", ISIT 2015, the conference precursor of SB18. Its abstract gives the same o(1/n) soft converse. Citing it is optional, and it does not affect novelty.

### Remaining blockers

1. **Lean gate (§1.6).** 14 own numbered results are `NONE`. This is the only reason Correctness is not 5/5.
2. **Primary sources still unread:** SB15 journal (to confirm the 2013 claim was removed), SSMG15 journal, SMG16 and SB15 achievability (the input to Cor. 4), and Balakirsky, Hui, CK81, Lapidoth 1996, GLT00 and SB22, which are cited only for general statements. These are non-blocking per §1.3 once logged, but they should be closed before validation.
3. **Recommended (non-blocking):** a short paragraph that contrasts the argument with the near-tie difficulty of SB18 Thm. 3 and the 2013 preprint. A T-IT AE will ask why the argument works where those did not.
