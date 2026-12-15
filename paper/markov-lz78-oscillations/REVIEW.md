---
paper: markov-lz78-oscillations
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: source-coding
review_rounds: 4
last_reviewed: 2026-12-15
verdict_summary: "Independent review supports the general profile and classification through five states as a full-paper contribution pending formal verification."
next_steps: "Formalize the parser, asymptotic profile and analytic noncancellation arguments, then independently check all backing modules."
tags: [lz78, markov-sources, redundancy, renewal-theory]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

In review for a Full-Paper Preprint. The contribution combines a general mean profile for a specific factorial length, a uniform relative harmonic estimate, and an arbitrary-span argument for noncancellation. Its depth comes from the interaction of the adaptive parser with the analytic balance equations.

Provisional IEEE T-IT scores for Round 1

- **Correctness & Rigor 4/5.** Written proofs supplied. No kernel verification or independent manuscript review yet.
- **Originality & Technical Novelty 4/5.** The mark recurrence has precedent. The projected balance equations, boundary extraction and removal of shifted pairs address a separate cancellation question.
- **Significance & Scope 4/5.** Exact criterion through five letters and locally finite possible exceptions for each larger alphabet. No uniform cutoff near zero transition probabilities.
- **Clarity, Conciseness & Exposition 4/5.** The profile and relative estimates precede the several-variable arguments. Four appendices separate technical inputs.

## Strongest Case for Rejection

A binary asymptotic with periodic terms already appears in Jacquet and Szpankowski. A coding-cost adjustment alone would have limited significance. The much harder claim is that the feedback through the proportions cannot erase oscillation. The proof through five letters relies on several delicate continuation and compactness arguments. Failure at any of those steps could substantially narrow the result. Even as written the larger-alphabet exception theorem gives no practical numerical threshold. The general profile, the initial-state counterexample and the relative harmonic method are substantive independently of the five-letter extension.

## Paper-to-Lean Verification Map

| Result | Backing evidence | Verdict |
|---|---|---|
| Theorem 1, profile and cluster interval | Sections II–III and Appendix A, formalization pending | NONE |
| Fourier formula (6) and binary discrepancy | Section III and Appendix B, formalization pending | NONE |
| Theorem 2, compact-set bound and local finiteness | Section IV, formalization pending | NONE |
| Theorem 3, classification through five states | Sections V–VII and Appendices C–D, formalization pending | NONE |
| Renewal theorem | Janson, author version, Appendix A | CITED |
| Analytic sets and proper mapping | Demailly, Chapter II | CITED |
| Continuation across a totally real plane | Dumas, Theorem 7.5 | CITED |

Drafting occurred under the explicit non-Lean exception. No paired Lean statement is available for lempel-ziv-redundancy-markov. No numerical experiment substitutes for an analytic result.

## Primary-Source Literature Verification Log

| Source | Version and URL | Material checked |
|---|---|---|
| Jacquet and Szpankowski | [Published AofA 2020 proceedings, LIPIcs 159, article 15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol159-aofa2020/LIPIcs.AofA.2020.15/LIPIcs.AofA.2020.15.pdf) | pp. 15:1–2 coding convention, pp. 15:4–6 tail recurrence (4)–(6) and Theorem 2, p. 15:8 Theorem 6 and Corollary 7. The counterexample addresses only the initial-state comparison of mean tail counts. |
| Janson | [Author revision of September 21, 2011](https://www2.math.uu.se/~svantejs/papers/sj242.pdf), [journal record](https://doi.org/10.1016/j.tcs.2011.10.007) | Author version pp. 30–31, Theorem A.7, (A.12), (A.14)–(A.15), reflected reward and lattice sign. Journal numbering unchecked. |
| Demailly | [Lecture notes dated June 21, 2012](https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf) | Chapter II §§2, 4–5, 7–8, preparation (2.1), normalization (7.12), local parametrization (4.19), components (5.3), compact sets (5.9), proper mapping (8.8). |
| Dumas | [Published Acta Math. 215 (2015)](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6805-11511_2015_Article_129.pdf) | §7.4, p. 110, Theorem 7.5, Chirka–Alexander continuation of analytic curves. Only containment in a continuation is used. |

Searches combined LZ78, Markov sources, redundancy, periodic oscillations, Jacquet, Szpankowski, corrections and 2025–2026. No superseding result resolving cancellation was found in this limited search. Existing binary work motivates the recurrence but its initial-state estimate is unnecessary here.

## Round-by-Round Review Log

### Round 1 (2026-12-14, GPT-6 drafting and source audit)

- Checked the length and incomplete-tail convention, the two log conversions, simultaneous concentration before adaptive selection, renewal signs, terminal-state weights and the downward contour shift.
- Corrected the biased independent-source weight identity by tracking the inverse factors on a positive row. The proof needs only the total weight identity. The discrepancy example uses one explicit algebraic root and a nonzero mark harmonic.
- Checked minimality under quotients, finite boundary projection with no assumed continuation of complementary coordinates, higher derivative normalization, algebraic phase recurrence, and the expanding-circle bound after exact high-rate cancellation.
- Reran the December 13 inline binary recurrence test and both Python checks under attempts/lempel-ziv-redundancy-markov/code with assertions enabled. The 1,584 binary, 132 ternary and 100 four-state equalities use rational arithmetic and test only finite derivatives.
- Standalone draft checked for internal references, abstract length, author metadata and bibliography use. Compiled with Tectonic and checked with the strict bibliography option.

### Round 2 (2026-12-14, GPT-6 independent fresh-context referee)

- **Primary sources.** Rechecked all four versions in the table. The binary theorem compares starts without any arithmetic qualification. Its Eq. (6) matches a mark immediately after the stored word. Clarified that the Stirling comparison uses the authors' simplified length on pp. 15:2 and 15:8. Janson's reflected reward has the required positive lattice shift. Dumas supplies local containment only. A separate search for Markov LZ78 redundancy, periodic cancellation, tail symbols and 2025–2026 corrections found no superseding result.
- **Profile and small spans.** Checked first-return occupation and span, simultaneous concentration before adaptive selection, zero stack sizes, the zero contraction factor, equality at phrase completion, both logarithm conversions, product order, and the first harmonic of the binary counterexample. The downward contour shift gives a relative error tending to zero uniformly for the fixed harmonic cutoff. The product modulus is at least 49/64 before this error. Simple cycle lists imply uniqueness by positive diagonal similarity.
- **Continuation and rescaling.** The complementary sphere and minimal contact condition exclude both ways properness could fail. The half-disc concerns projected coordinates only. Corrected the extraction setup to specify the undifferentiated depth and mark sums, since (7) itself displays second derivatives. Checked the empty complement, monic elimination, reflection of vanishing boundary data, and the smaller quotient's independent means. The strict barrier controls escape to infinity. The circle comparison fixes a common radius bound before taking limits, preserving the uncountability needed to erase shifts.
- **Five states.** Made explicit the zero-exponent case in the higher derivative estimate, the impossibility of empty matched support and the parity obstruction for base two. Checked that the phase recurrence has distinct nonzero roots, that paired lists are translates and that a surviving normalized vector is fixed before varying the boundary point. The expanding-circle bound uses a scalar projection only for boundary limits. Clarified the return to scale R and the countable inverse charts needed for the null preimage argument. No fatal proof defect found in the written argument.
- **Reproduction and presentation.** Independently ran the December 13 inline verifier and both Python files listed in Round 1. All 1,816 rational derivative checks passed. There are no rounded numerical bounds or certified numerical theorems. All three numbered results remain NONE. Checked the standalone manuscript and updated the AI disclosure. Tectonic and `python3 -B scripts/check_papers.py --compile markov-lz78-oscillations --strict-bib` passed with no undefined references or citations, overfull boxes or bookmark errors.
- **Strongest Case for Rejection.** A binary recurrence and a change of coding convention would not justify a full paper. The unrestricted alphabet question also survives, and the compactness result gives no effective cutoff. The justification for full-paper scope is the combination of an arbitrary-alphabet adaptive profile, a quantitative relative harmonic estimate and a proof that excludes exact cancellation through five states.
- **Scores and disposition.** Correctness 4/5 pending formal verification, novelty 4/5, significance 4/5, exposition 4/5. Retain `major-update` with a full-paper target. Independent AI review is complete.

### Round 3 (2026-12-15, GPT-6 editorial revision)

- Rewrote the abstract, introduction and conclusion around the cost per phrase, the initial-letter discrepancy and the two arguments for noncancellation. Kept the factorial convention, stationary positive model, compact-set qualification and sufficient nature of the isolation test. The technical sections and verification map are unchanged.
- Checked Louchard and Szpankowski, [published IEEE Trans. Inf. Theory 43(1), 1997, pp. 2–8](https://www.dei.unipd.it/~capri/LDS/MATERIALE/LZ78redundancy-1.pdf), Eq. (1), Sec. II Eq. (4) and Sec. IV. The simplified cost, stated memoryless expansion and conjectural Markov extension provide historical context only. Added the journal citation.
- Rechecked [Jacquet and Szpankowski, AofA 2020 proceedings](https://drops.dagstuhl.de/storage/00lipics/lipics-vol159-aofa2020/LIPIcs.AofA.2020.15/LIPIcs.AofA.2020.15.pdf), pp. 15:4–6, Th. 2 and pp. 15:7–8, Ths. 5–6 and Cor. 7. The discrepancy concerns only the asserted comparison of normalized expected tail counts across starting letters.
- Retain `major-update` pending Lean proofs and independent kernel checks.

### Round 4 (2026-12-15, GPT-6, independent fresh-context adversarial referee)

**Disposition** — Full-Paper candidate, `major-update`. Correctness 4/5, originality 4/5, significance 4/5, exposition 4/5. The three theorems and Fourier calculation remain unformalized. No verification status changes.

**Strongest Case for Rejection** — A periodic expression for a simplified length already exists in the binary literature. Even a corrected expression could be constant after solving for the proportions. The reason to retain full-paper scope is the noncancellation proof. I checked the reduction to two shifted classes, the use of independent mean vectors after quotienting and the restriction to four indices where no quotient is needed. The five-state argument fixes the surviving vector before varying boundary position. Its recurrence uses all large consecutive integers, and the projected boundary trace in the final dilation has area zero. I found no missing implication from the sufficient isolation hypothesis to the stated range. Six states still allow a three-member class.

**Scope and checks** — Recomputed both factors of $\ln 2$ and the Stirling shift. Checked the simultaneously controlled stack prefixes, returning-path phases, algebraic binary example and strip displacement in the relative Fourier estimate. The comparison with independent strings now distinguishes prefix matches from actual visits to a stored subtree. Added the contraction factor and the exact harmonic bound to Section I. The 132 ternary and 100 four-state derivative checks in the two Python files cited in Round 1 passed again. These are diagnostics only. There are no rounded numerical claims. The draft contains no internal references.

**Primary sources** — Inspected [Ziv and Lempel's published 1978 article](https://courses.cs.duke.edu/spring03/cps296.5/papers/ziv_lempel_1978_variable-rate.pdf), p. 533 after (12), including the ceiling in the $j$th phrase cost and the possible final repeated word. Added this original attribution and distinguished its rounded charge from the ideal cost used here. Revisited the [AofA proceedings](https://drops.dagstuhl.de/storage/00lipics/lipics-vol159-aofa2020/LIPIcs.AofA.2020.15/LIPIcs.AofA.2020.15.pdf), Theorem 2 and Corollary 7, and the [1997 article](https://www.dei.unipd.it/~capri/LDS/MATERIALE/LZ78redundancy-1.pdf), Sections II and IV, on the rational case and proposed extension. Checked [Janson's September 2011 author version](https://www2.math.uu.se/~svantejs/papers/sj242.pdf), Theorem A.7 (A.12), (A.14)–(A.15), and [Dumas's published text](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6805-11511_2015_Article_129.pdf), Theorem 7.5, which provides local containment of the projected curve.

**Build** — Tectonic compiled the revised draft with no overfull boxes, undefined references or citations, or bookmark errors.

### Exposition Polish (2026-12-15)

- Upgraded the Abstract, Section I (Introduction, including full-width quantitative prior-art comparison Table~\ref{tab:compare}, explicit technical barriers, conceptual proof roadmap, and paper organization), and Section VIII (Discussion and Open Problems) to full-paper *IEEE T-IT* exposition standards while keeping Sections II–VII, Appendices A–D, `references.bib`, and all theorem/equation/section/table/citation labels completely unchanged.
- Verified clean compilation (`tectonic -X compile main.tex`), `check_papers.py --compile markov-lz78-oscillations --strict-bib`, `stamp_paper_dates.py --check`, and zero drift in `labels.json`.

## Known Limitations and Concrete Next Steps

1. Encode the factorial length and positive Markov model, then formalize all three results with their analytic dependencies. Run the independent coordinator build, kernel replay and axiom audit before validation.
2. Retain the distinction between the sufficient fiber criterion and genuine nonconvergence. For larger alphabets neither necessity of the criterion nor elimination of every possible exception is claimed.
