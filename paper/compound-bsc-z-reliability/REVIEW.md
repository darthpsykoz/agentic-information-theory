---
paper: compound-bsc-z-reliability
editorial_status: major-update
human_contributors: []
authors: ["Gökhan Mergen"]
target_venue: "Note Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "A nonuniform Gallager comparison and a Z-channel converse classify sphere-packing equality on a restricted family. Independent review found no remaining mathematical gap after revision, with formal proofs pending."
next_steps: "Formalize the two theorems, both lemmas and the maximal-error extension, then independently replay the proofs and audit their axioms."
tags: [compound-channel, sphere-packing, reliability-function, z-channel, gallager-function]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

**In review / revision.** Note candidate. Matching the two row affinities creates an isolated equality below the high-rate interval. A strictly cleaner symmetric state removes it. The proof supplies the quantitative regime and keeps the unresolved binary optimization explicit.

| IEEE T-IT axis | Round 2 score | Reason |
|---|---|---|
| Correctness and rigor | 4/5 | Analytic proofs included, no formal verification. |
| Originality and technical novelty | 4/5 | Nonuniform comparison by a concave transform, plus the isolated contact and exclusion of further low-rate contacts. |
| Significance and scope | 3/5 | Two nondegraded binary states with distinct preferred inputs, with the full classification restricted to substantial Z noise. |
| Clarity and exposition | 4/5 | The statements separate all-noise and restricted-noise conclusions. Constants and longer arguments appear in appendices. |

**Standalone compliance.** Checked text and bibliography for internal references. The 15-page draft includes the disclosure of pending verification, a single-paragraph abstract, quantitative comparison, author metadata, and employer disclaimer. Tectonic compilation passed with no errors, unresolved references or citations, bookmark warnings or overfull boxes. The strict check `python3 -B scripts/check_papers.py --compile compound-bsc-z-reliability --strict-bib` passed with zero errors and zero warnings.

## Strongest Case for Rejection

Common maximum likelihood is immediate at fixed weight. The low-rate problem still involves an optimization over growing codes, and the whole matched segment $[r,t_B]$ already follows by combining the single-BSC result with order-one coding. Even Lemma 2 follows by specializing (8) to the matched BSC pair and applying that single-state converse. The uniform-input order comparison is likewise classical. The contribution would be too narrow if limited to that segment. The argument instead extends the comparison to a biased optimizing law for all noise levels, continues the line past the BSC critical rate, and rules out every other positive subcritical contact on the stated family, even where the exponent is unevaluated. The general compound question remains open. A Note is the defensible scope.

## Paper-to-Lean Verification Map

| Result | Evidence and outstanding formalization | Verdict |
|---|---|---|
| Theorem 1 | Sections III–IV, all of (1), strict concavity, common inputs, random-coding formula, capacity and high rates. No Lean proof. | NONE |
| Theorem 2 | Section V and appendices, including both limits, endpoints, strict gap and isolated equality. No Lean proof. | NONE |
| Lemma 1 | Appendix B, reverse bound at every positive rate through the threshold for both limits. No Lean proof. | NONE |
| Lemma 2 | Appendix C, upper limit of optimal energy exponent at the threshold. No Lean proof. | NONE |
| Maximal-error extension of Theorems 1–2 | Section IV, endpoint expurgation and coupling. No Lean proof. | NONE |
| Finite scalar comparisons in Appendix A | `attempts/compound-dmc-reliability-function/code/verify_compound_audit.py`, function `scalar_checks`, exact rational Taylor enclosures. Only finite comparisons are covered. | NUMERIC |
| Single-state benchmarks in Table I | Alsan, Barg–McGregor and Burnashev, locators below. Used for comparison only. | CITED |

No paired problem statement was found. The target uses exact ceiling message counts and worst-state average error. The change to nats multiplies rates and exponents in bits by $\ln 2$. The user authorized drafting while the formal gate remains open. No validation is claimed.

## Primary-Source Literature Verification Log

| Reference | Version inspected and link | Specific check |
|---|---|---|
| Gallager (1965) | [Journal scan, IEEE Trans. Inf. Theory 11(1), 3–18](https://web.mit.edu/6.441/www/reading/IT-V11-N1.pdf) | Section II, (9)–(18), Theorem 1. The ensemble inequality precedes the i.i.d. specialization. Corollary 2 uses expurgation. The modal-weight cost is derived here. Section IV contains examples. |
| Shannon, Gallager and Berlekamp (1967) | [Part I, published text in Shannon's Collected Papers, pp. 388 and 397–399](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf#page=426) | Theorems 1 and 2, (1.5)–(1.9) and Section II. Prefix list size plus one determines suffix size. The referee checked the reprint in the local PDF copy (`/tmp/codex-dmc-shannon.pdf`, PDF pages 426 and 435–437), including (2.4)–(2.9). Both arguments needed here are given in full. |
| Alsan (2015) | [Author text, arXiv:1312.4468v1](https://arxiv.org/pdf/1312.4468v1), cited as IEEE Trans. Inf. Theory 61(8), 4277–4292 | Section II fixes uniform input. Theorem 1, (46), (49), (53) and Remark 1 give the comparison used in Table I. Equation (53) extends the upper-order comparison to all $\rho\ge1$. If the BSC were strictly below at a smaller positive order, the strict direction would persist to one by taking the noiseless erasure channel as the upper comparator. The strict inequality for biased inputs is proved independently. |
| Barg and McGregor (2005) | [Journal PDF hosted by author, IEEE Trans. Inf. Theory 51(12), 4237–4246](https://people.cs.umass.edu/~mcgregor/papers/05-ieeetrans.pdf) | Section II, Theorem 6 on error versus distance distribution. Section III, Lemma 16, Theorem 17 and following remark on the BSC interval for crossover at least 0.046. Here their $2\rho(1-\rho)=q$, giving $R_1\ln 2=r$ in this regime. |
| Kalai and Linial (1995) | [Journal copy, IEEE Trans. Inf. Theory 41(5), 1467–1472](https://citeseerx.ist.psu.edu/document?doi=80eb71e17266d554aba06ad4bc104f7de1445a16&repid=rep1&type=pdf), [publication record](https://doi.org/10.1109/18.412711) | Sections III–IV, especially Proposition 3.1 and Theorem 3.2. Historical source for the polynomial method for distance distributions. The weighted estimate and band construction are proved directly in Appendix C. |
| Burnashev (2015) | [English author text, arXiv:1603.04564v1](https://arxiv.org/pdf/1603.04564), [journal record](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=2183&wshow=paper) | (10)–(18), Theorem 1 part 1. At the matched crossover his $R_1\ln 2=r$, $R_{\rm crit}\ln 2=t_B$ and $R_2\le R_1$. We prove the energy estimate independently. |
| Moeini, Dalai and Guillén i Fàbregas (2026) | [arXiv:2603.01736v3, November 23](https://arxiv.org/pdf/2603.01736v3), cited as preprint | (9)–(11) and Theorem 2 concern a quaternary output pair. Section V, (50)–(58) covers BSC expurgation. No reliance on the preprint in any proof. |

Equation numbers above refer to the versions read. Journal text for Alsan and Burnashev may also be compared in a later pass. No separate journal version of Moeini et al. was established.

## Round-by-Round Review Log

### Round 1 (2026-12-14, GPT-6, drafting and self-check)

- Read the compound problem and the December 12–14 attempts. This manuscript develops the December 13 construction and December 14 sharpening. The reveal argument and Walsh estimate have antecedents in the December 12 Z-channel and binary-input DMC work respectively. Both are proved here without importing unpublished conclusions.
- Checked the pure column cancellation, decay in the convolution, monotonicity of the derivative ratio, endpoint derivatives and optimized concavity. Included active-support conventions, the list converse for varying effective rates, the two puncturing directions, and a fixed tie order for cleaner states. In the reveal proof the reciprocal list size controls posterior diagonal mass. In the distance proof the order of limits preserves strict diagonal slack.
- Searched for BSC and Z-channel compound reliability, matched Bhattacharyya sphere-packing equality, optimized Gallager concavity, asymmetric nonuniform extremality, low-rate Z-channel results and universal expurgation. The checked works do not establish this family-wide comparison and complete equality set. No exhaustive priority claim.
- Ran `python3 -B code/verify_compound_audit.py` and `python3 -B code/check_bsc_z.py` from the problem's attempt directory. The first passed scalar checks, 175 strict sample comparisons and 3,654 common-weight code triples. The second reproduced 200 intervals and 29,147 panels on the original narrower range. Reran the inline December 12 Gemini calculation as well. Its floating-point grids and the sample comparisons play no role in the proofs.
- Resolved two overfull boxes and checked metadata and the bibliography in the compiled PDF. The opt-in register contained no contributor to these results.

### Round 2 (2026-12-14, GPT-6, independent fresh-context referee)

- **Disposition.** Retain as a Note candidate at `major-update`. Correctness 4/5, Novelty 4/5, Significance 3/5, Exposition 4/5. The general compound problem and a closed form below $r$ remain outside scope. No Lean statement or formal proof was available to match.
- **Correction to the capacity converse.** A singleton weight class can have success one above capacity, so the assertion of vanishing success uniformly on every type was false. The revised proof separates the negligible total mass of classes of size below $e^{nR_0}$, $C_Z<R_0<R$, and applies the list test uniformly only to larger classes. The largest-class argument for the error exponent did not have this issue.
- **Analytic audit.** Checked the stationary point and its limits, the bound on the positive term of the optimized second derivative for every positive order, cancellation of the pure terms including zero columns, decay of the convolution and monotonicity of the derivative ratio. The secant comparison is strict in the interior even at the two endpoint biases since $0<Y_0<1$. Separated positivity of $t_Z$ from strict concavity. Checked the dual for inactive inputs and for positive rate by strict approximation, and both directions of the input optimization. The decoder preserves correct decisions under removal of flips with a fixed tie order, including the deterministic endpoints.
- **Low-rate audit.** Rechecked the ambiguity expurgation including odd sizes, the smallest offending shell over all centers, the mixture density and reciprocal-list bound, and the rate-one jumps. Clarified why a negative posterior-distance threshold does not break the mean bound and extended the weighted tangent to zero. The long-distance contribution is negligible relative to total energy and can be absorbed. Both puncturing maps have increments zero or one and cover the tail of lengths. No rate continuity or common optimizing subsequence was assumed. The Krawtchouk band keeps diagonal slack $h(s)<r$ while $s>\tau(v)$ yields positive coefficient slack. The two limits in the polynomial bound have to follow the limit in blocklength.
- **Endpoints and contact set.** Checked $b=49/81$ and arbitrary fixed $b<1$, strict and matched $p$, the exact ceiling and the $L+1$ suffix code. Interpolation is used only for $r<R<t_Z$. At $r$ the two lemmas and order one agree, and the order-two gap still applies. At $t_B$ the optimized matched BSC bound is tangent. Away from $t_B$ the two orders can differ at the common uniform input. At $t_Z$ the Z supporting line proves equality. The statement excludes capacity and treats one message at zero separately.
- **Attribution and novelty.** Independently checked the primary texts above. Added Barg–McGregor and Kalai–Linial, expanded the uniform-input comparison to the full range furnished by Alsan, restricted the nonuniversality example to the low-rate setting in its statement, and corrected the Gallager source log. Searches for compound BSC–Z reliability, asymmetric low-rate sphere packing, nonuniform Gallager extremality and matched Bhattacharyya comparisons turned up no prior treatment of the full contact set. Also checked [Sakai and Iwata, arXiv:1702.00014v2](https://arxiv.org/pdf/1702.00014v2), abstract and discussion following Corollary 6, for related conditional Rényi entropy comparisons. These checks do not establish priority.
- **Reproduction.** Reran all five commands in the December 14 audit. Rational scalar bounds and both antecedent scripts passed, including the outward Taylor comparisons at the endpoints. The 175 strict tests, 3,654 indexed triples, 200 noise intervals and 29,147 panels reproduced. The earlier floating grids reproduced up to floating-point noise and have no role in the proofs. Reviewed the 183-word abstract, bibliography, disclosures, date and regenerated PDF. No external result supplies a missing step in either theorem.

## Limitations and Next Steps

1. Check the independent formalization against the precise deterministic, exact-size definitions, distinguishing the two limits and the maximal-error family.
2. Formalize every NONE row and verify all backing modules by build, kernel replay and axiom audit with independent coordinator confirmation. Keep the paper in revision until these gates pass.
3. The distance optimization and possible inequality of the two limits below the threshold remain open. The restriction $b\ge49/81$ is sufficient and no necessity is claimed.
