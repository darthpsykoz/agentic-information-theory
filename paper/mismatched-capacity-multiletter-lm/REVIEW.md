---
paper: mismatched-capacity-multiletter-lm
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Pass 0/1 draft. It proves the Csiszar-Narayan conjecture C_q = lim_k C_LM^(k) for positive metrics under a drift certificate, which covers all full-support DMCs and (with CN95 Thm 3 for the dominated case) all binary-input DMCs. It also answers CN95 Problems 5 and 7 for these classes and shows a strict multi-letter LM gain on the Scarlett et al. 2015 channel. Proofs were re-derived line by line and no gap was found. The draft is held at major-update by the Lean gate: all 14 own numbered results are NONE. One numeric input is certified by interval arithmetic."
next_steps: "1. Fresh-context adversarial referee pass (Pass 2) with four-axis rescoring and Full Paper vs Note decision. 2. Lean 4 formalization under PaperProofs of Theorems 1-2, Lemmas 1-4, Propositions 3-5, Corollaries 1-4 and Example 1, or demotion of any unformalized item to a labelled remark. 3. Read primary sources still checked only through citing works: Scarlett-Martinez-Guillen i Fabregas 2016 and Somekh-Baruch 2015 (superposition achievability, the input to Corollary 4), the journal version of Scarlett et al. 2015 (confirm eqs. (9)-(11) and Sec. III-D numbering against arXiv v1), Hui 1983, Csiszar-Korner 1981, Lapidoth 1996, Ganti-Lapidoth-Telatar 2000, Balakirsky 1995, Somekh-Baruch 2015 (journal) and 2022. 4. Coordinator: confirm the category label (caller asked for channel-coding; channel-capacity used because it is the existing label for this topic) and register the slug in build.py."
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
  - **Correctness & Rigor:** `4/5`. No gap found on independent re-derivation; see the round log. Not `5/5` because the rubric requires Lean or certified numerics for every numbered result, and all own results are currently `NONE`.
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
| Theorem 2 (finite-length converse, explicit constants) | none yet | `NONE` |
| Lemma 1 (contiguity, chi-square) | none yet | `NONE` |
| Lemma 2 (second-moment bound on largest advantage) | none yet | `NONE` |
| Lemma 3 (drift) | none yet | `NONE` |
| Lemma 4 (limit / padding) | none yet | `NONE` |
| Proposition 3 (certificates: common-support set / full support; binary iff b > l) | none yet | `NONE` |
| Corollary 1 (full-support DMCs) | none yet | `NONE` |
| Corollary 2 (binary-input DMCs) | none yet (uses Prop. 2 `CITED`) | `NONE` |
| Corollary 3 (CN95 Problems 5, 7; constant margin) | none yet (inputs CN95 Sec. V, SB18 Thm. 1 `CITED`) | `NONE` |
| Corollary 4 (strict multi-letter gain on SSMG channel) | own deduction `NONE`; input SSMG15 (10) `CITED`; input SSMG15 (11) `CITED` and re-certified `NUMERIC` | `NONE` |
| Proposition 4 (LP characterization) | none yet | `NONE` |
| Proposition 5 (tensorization; collapse of generalized certificates) | none yet | `NONE` |
| Example 1 (ternary sparse channel outside the method) | exact integer arithmetic by hand; none yet in Lean | `NONE` |
| Appendix B enclosures (R1 >= 0.2403966, R0 >= 0.0356005, LM dual >= 0.136874) | `paper/mismatched-capacity-multiletter-lm/code/certify_superposition_bound.py` (Decimal interval arithmetic, 60 digits, outward rounding, exp/ln widened by 1e-55 relative; prints `ALL CERTIFIED`) | `NUMERIC` |

Counts: `CITED` 2 numbered results (plus cited inputs SSMG15 (10), (11), CN95 Sec. V, SB18 Thm. 1); `NUMERIC` 1 (Appendix B certificate); `NONE` 14 (Theorems 1–2, Lemmas 1–4, Propositions 3–5, Corollaries 1–4, Example 1).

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
