---
paper: thermal-damping-separation
editorial_status: major-update
human_contributors: []
authors: ["Gökhan Mergen"]
target_venue: "Full-Paper Preprint"
category: quantum-info
review_rounds: 4
last_reviewed: 2026-12-15
verdict_summary: "The all-bath separation and finite-block ordering survived independent review and merit a full paper pending formalization."
next_steps: "Formalize the analytic results and independently replay and audit all modules before validation."
tags: [quantum-capacity, generalized-amplitude-damping, coherent-information, superadditivity]
---

# Peer Review & Editorial Ledger for thermal-damping-separation

## Editorial Verdict

**In review/revision.** Full-Paper Preprint candidate. The uniform separation couples a converse over all qubit inputs with an explicit many-use test. A second result orders every finite-block cutoff in temperature. These address different obstacles to finding the first zero of capacity.

| IEEE T-IT axis | Pass 1 score | Basis |
|---|---|---|
| Correctness & Rigor | 4/5 | Informal proof checked, exact scalar tests rerun. Formalization pending. |
| Originality & Technical Novelty | 4/5 | Fixed-parameter comparison after binary spectral factorization and strictness from the alternating sum of all channel branches. |
| Significance & Scope | 4/5 | Quantified gap at every positive bath and temperature ordering at every finite length. No exact regularized boundary. |
| Clarity, Conciseness & Exposition | 4/5 | Compares the guarantees in Section I, isolates the boundary lemma and keeps matrix computations and integer tests in appendices. |

**Standalone compliance.** The manuscript contains no internal identifiers or work logs. It distinguishes use of the coding theorem, antidegradability and equality in strong subadditivity from the local arguments. The disclosure distinguishes completed independent AI review from pending Lean 4 verification.

**Build check.** Ran `tectonic -X compile main.tex` and `python3 -B scripts/check_papers.py --compile thermal-damping-separation --strict-bib` with no errors, undefined citations or references, overfull boxes, or bookmark warnings in this paper.

## Strongest Case for Rejection

Diagonal optimization is a published assertion, and the nonorthogonal code family and numerical separations predate this paper. At symmetry the guarantee falls short of both concatenated codes and recent permutation-invariant searches. Bausch and Leditzky already describe superadditivity at interior baths. The distinction here is the explicit, uniform width with a vanishing one-use optimum. The 1700-use bound is far too small for a practical rate comparison. Changing temperature at fixed $K$ also changes damping. Neither a useful rate nor an exact capacity threshold follows. A paper that only revisited the sampled examples would be thin. The reason to retain this submission is the joint proof over the whole continuum, together with the strict comparison at fixed physical damping for every finite length. Its significance depends on those exact quantifiers. The strictness argument does not pass through the supremum over lengths.

## Paper-to-Lean Verification Map

The draft proceeds under the explicit pre-drafting exception with formalization pending. There is no paired frozen statement for this problem. The definitions and results in `InfoTheory.PaperProofs.GadcThermalAttenuatorMap` concern scalar composition and thermal attenuator parameters. They do not formalize these channel comparisons. No analytic result is marked verified.

| Stated result | Backing declaration or exact evidence | Verdict |
|---|---|---|
| Theorem 1, strict temperature order at finite length and log-odds modulus | Pending, including equality in the flag comparison, strict cutoff argument and regularization | NONE |
| Lemma 1, mixed optimizer at each finite first zero | Pending, full-rank Choi lower bound, interlacing and uniform entropy estimates | NONE |
| Theorem 2, diagonal optimality, fixed-$K$ order, symmetric formula and strict rescaled cutoff | Pending, including Appendix A and the single-sign-change argument | NONE |
| Theorem 3, even-length bound, both affinities, strict positivity criterion | Pending, including Appendix B and conditional entropy bounds | NONE |
| Theorem 4, interval, width and continuity at zero bath | Pending, depends on Theorems 1–3 and Appendix C | NONE |
| Section VI examples and Appendix A source cross-check | Follow from Theorems 2–4 and the displayed Choi calculation. Additional arithmetic is inline. | NONE |
| Appendix C, entropy bracket, rational width inequality and 1700-use scalar inequalities | `attempts/generalized-amplitude-damping-quantum-capacity/code/verify_gadc_audit.py`, functions `check_width` and `check_block` | NUMERIC |
| Coding theorem used in (3) | Devetak, Proposition 7 in the inspected version | CITED |
| Antidegradability at half damping and above | Khatri, Sharma and Wilde, Proposition 2 | CITED |
| Equality in strong subadditivity in Theorem 1 | Hayden, Jozsa, Petz and Winter, Theorem 6 in the inspected version | CITED |
| Classical testing comparison in Theorem 3 | Audenaert et al., Proposition 2 in the inspected version, proof also supplied | CITED |

## Primary-Source Literature Verification Log

| Reference | Version inspected and URL | Scope checked |
|---|---|---|
| Khatri, Sharma and Wilde | [Phys. Rev. A 102, 012401 (2020), journal PDF](https://par.nsf.gov/servlets/purl/10300720) | Eqs. (70)–(73), (83)–(85), Prop. 2 and (115), reverse coherent information in (204). Their $N=p$ and $\gamma=g$. |
| García-Patrón et al. | [Phys. Rev. Lett. 102, 210501 (2009), journal PDF](https://dspace.mit.edu/server/api/core/bitstreams/acf04651-9ec6-4b96-81d8-f79ce028b9a6/content) and [extended v2](https://arxiv.org/pdf/0808.0210v2) | Journal p. 210501-4 before (11) and (11)–(13) explicitly assert the diagonal restriction. Their $\eta=1-g$, $\alpha=p$, input $p=x$. The extended appendix pp. 5–7 gives (15), (29)–(33), (36), Fig. 8 and the numerical classification of extra extrema. Both versions appear in the bibliography to distinguish the locations. |
| Bausch and Leditzky | [New J. Phys. 22, 023005 (2020), journal PDF](https://api.repository.cam.ac.uk/server/api/core/bitstreams/185a90f2-e5c8-4d30-9bc0-07aae73e7589/content) and [v2](https://arxiv.org/pdf/1806.08781v2) | Journal Sec. 4.1 after (10) cites the earlier restriction. Fig. 3 and Table 1 give bath grid and short codes. Extended (23)–(31) describe weighted repetitions. |
| Bhalerao and Leditzky | [arXiv:2508.09978v1](https://arxiv.org/pdf/2508.09978v1), [IEEE Trans. Inf. Theory 72(12), 9275–9302, Dec. 2026](https://doi.org/10.1109/TIT.2026.3730244) | Author version Secs. 5.1.2 and 5.3, (5.17), (5.35)–(5.40), Fig. 9 and Table 4. The nine-copy point is a reported example, not a limiting optimum. Final issue metadata checked in [Crossref](https://api.crossref.org/works/10.1109/TIT.2026.3730244). |
| Fern and Whaley | [arXiv:0708.1597v3](https://arxiv.org/pdf/0708.1597v3), [Phys. Rev. A 78, 062335 (2008)](https://journals.aps.org/pra/abstract/10.1103/PhysRevA.78.062335) | Sec. II and Tables VI–VII in v3. The $5$ by $77$ value and the separate simulation estimate for the $5$ by $84$ concatenation both exceed the symmetric guarantee. |
| Agarwal et al., symmetric-channel search | [arXiv:2605.09138v2](https://arxiv.org/pdf/2605.09138v2), May 2026, unrefereed | Introduction p. 3 and Sec. 4.2, p. 11, Fig. 2. Independent X–Z error parameter, reported $q=0.118371$ for $n=30$. |
| Huang et al. | [arXiv:2610.24944v1](https://arxiv.org/pdf/2610.24944v1), Oct. 2026, unrefereed | Appendix A.11, p. 22, independent X–Z value $1198803/10^7$ for 40 uses. This is their reported interval calculation, not a certificate rechecked here. |
| Devetak | [quant-ph/0304127v6](https://arxiv.org/pdf/quant-ph/0304127v6), [IEEE Trans. Inf. Theory 51, 44–55 (2005)](https://doi.org/10.1109/TIT.2004.839515) | Prop. 7, (53) in v6. Capacity expressed here in nats. |
| Hayden, Jozsa, Petz and Winter | [quant-ph/0304007v2](https://arxiv.org/pdf/quant-ph/0304007v2), [Commun. Math. Phys. 246, 359–374 (2004)](https://link.springer.com/article/10.1007/s00220-004-1049-z) | Thm. 6, p. 4 in v2. Direct sum on the conditioning system, applied in order $R,B,F$. |
| Audenaert, Nussbaum, Szkoła and Verstraete | [arXiv:0708.4282v1](https://arxiv.org/pdf/0708.4282v1), [Commun. Math. Phys. 279, 251–283 (2008)](https://doi.org/10.1007/s00220-008-0417-5) | (12), Prop. 2 and (20) in v1. Classical test with equal priors gives the factor $1/4$. |
| Khatri, Lami and Wilde, background check | [Author textbook draft, Aug. 15, 2025](https://www.markwilde.com/PQCT-khatri-wilde.pdf) | Eq. (14.3.83) and Sec. 14.5 point back to García-Patrón et al. for forward diagonal optimization. |
| Agarwal et al., background check | [arXiv:2603.04357v1](https://arxiv.org/pdf/2603.04357v1) | Introduction and Sec. 4.2 compare independent X–Z thresholds. Used the original Fern–Whaley tables for the manuscript. |

Journal PDFs were used where accessible. Other equation and theorem numbers in this log refer to the linked author versions. Checking final typeset versions of the latter is optional. No unrefereed transfer or Gaussian-channel conjecture is used.

## Round-by-Round Review Log

### Round 1 (2026-12-14, GPT-6, drafting and self-review)

- Read all four attempts, the problem description and all five scripts. The mathematical inputs include the early affinity and quartic calculations, the scheduled comparison and the audit's strengthened entropy and temperature arguments. No claim relies on the Dicke limit or a floating-point optimization.
- Checked strictness at the first zero by a uniform near-purity exclusion. The eigenvalue tail has mass between $\epsilon r$ and $r$ at fixed length. Equality of the flag loss would force every branch to be product by invertibility of the alternating partial trace. The direct sum uses all positive-probability strings.
- Checked the quartic on a general mixed input, repeated roots, both signs of the integrand, clipping of the log odds, the symmetric endpoint and transport of a mixed zero. The fixed-$K$ proof subsumes the symmetric comparison. The proof at $g=1/2$ avoids reciprocals of $1-2g$.
- Simplified the affinity calculation with the trace and determinant of the two-by-two matrix $B^{-1/2}L$. Checked support in the entropy tests and nonnegativity of the Fourier integrand only for even length. The strict affinity comparison is obtained before taking the letters to the endpoint.
- Ran `python3 -B code/verify_gadc_audit.py` and `python3 -B code/scheduled_gadc.py` from the problem attempt directory. Both passed. The former uses exact rational and integer checks. Independently evaluated the cross-multiplied 1700-use integer test in Appendix C. The latter verifies a different, 4000-use estimate. Sample identities are regression checks only.
- Searched combinations of GADC, generalized amplitude damping, coherent information, diagonal optimization, strict temperature monotonicity, superadditivity, threshold, BB84 and nonorthogonal repetition. The checked sources do not supply the all-bath gap or the strict finite-block order. No absolute priority or best-threshold claim.
- Checked the PDF, metadata, abstract length, theorem labels, bibliography and comparison table. Kept the full-paper recommendation provisional.

### Round 2 (2026-12-14, GPT-6, independent fresh-context adversarial review)

- **Correctness & Rigor 4/5.** The informal proofs survived review. No analytic result satisfies the formal gate yet. Checked the four Kraus matrices, the convention for damping and the bath population, and the regularization identity against the published Khatri–Sharma–Wilde article and Devetak v6. The absence of a paired statement was independently checked.
- In Lemma 1 the Choi lower bound gives each of the last $D_n^2-D_n$ ordered eigenvalues a lower bound from the corresponding ordered eigenvalue of the depolarizing component. The largest input eigenvalue occupies exactly the first $D_n$ positions of that component when $r<1/2$. The resulting tail mass bound is uniform locally at fixed blocklength. In Theorem 1 the branch probabilities are all positive and the alternating partial trace is invertible even in an arbitrary direct-sum decomposition. This allows cancellation of a nonzero factor in every summand of Hayden et al.'s Theorem 6. The postprocessing comparison gives the stated upper log-odds bound. Taking suprema preserves the weak bounds only.
- Recomputed the quartic, double-root pairing and marginal products. Both logarithm arguments stay in their stated domains. Strict convexity applies to either sign away from the single zero. Rechecked the clipping interval, its collapse at symmetry, the sign of $dc/dp$, and the strict improvement from a mixed zero. The proof now distinguishes maximizing a positive value from merely attaining zero with a pure state. Separated the Kraus and rescaled cutoff symbols.
- Cross-checked García-Patrón et al. against the final PRL via MIT and the extended v2. In v2 at $p=\alpha=\eta=1/2$ and $\theta=\pi/2$, (30)–(33) give $a=1/4,c=1/2$ and (29) predicts purity $7/16$. The Choi calculation and journal (13) give $9/16$. Added this explicit distinction to Appendix A. The paper relies on neither that extended formula nor the numerical classification after (36). The journal's diagonal restriction remains prior art. Bausch and Leditzky's broader superadditivity wording after the start of Sec. 4.1 is now distinguished from the five comparisons in Fig. 3.
- In Theorem 3 checked support regularization, the two prior factors in the testing inequality, degeneracies of the two positive eigenvalues, the zero-affinity case, and the Fourier minorant for even length. Independently expanded the Gram matrix, its inverse square root, and the trace and determinant in Appendix B. The strict test uses a fixed interior letter before increasing length. Theorem 4 uses positivity below $g_5$, so it needs no strict endpoint estimate at symmetry. The normalized width takes its minimum at $P=1/4$.
- Ran all five scripts with `python3 -B` in `attempts/generalized-amplitude-damping-quantum-capacity/code/`. Both exact checkers passed. Rechecked the Appendix C integer test after clearing denominators and both affinity rounding directions. The earlier 4000-use estimate is distinct. The grid, hull and oscillator tests are diagnostics only. The header of `thresholds.py` incorrectly attributes diagonal optimality to covariance alone. Theorem 2 supplies the comparison it needs. At $p=0.1$, the separate $g=0.46$ illustration follows by squaring $0.49$ and comparing with $0.414(1-0.414)$, then applying Theorem 3.
- **Originality & Technical Novelty 4/5.** Searched for generalized amplitude damping, coherent information, diagonal optimization, temperature order, superadditivity, permutation-invariant thresholds and independent X–Z error thresholds. The inspected work does not give the uniform comparison or strict finite-block ordering. Added the more recent reported symmetric benchmarks, with neither preprint used as a premise.
- **Significance & Scope 4/5.** The quantified separation over a continuum and the equality argument for all finite lengths support Full-Paper depth. The exact threshold and a useful rate remain open.
- **Clarity, Conciseness & Exposition 4/5.** Rechecked the primary-source locators, the front matter, abstract, table, bibliography, and the disclosure of independent AI review. Recommend retaining `major-update` pending formalization and independent kernel checks.

### Round 3 (2026-12-15, GPT-6, editorial revision)

Revised the opening around the exact ground-state comparison, the obstacle at pure inputs and the sign of the entropy integrand. Distinguished varying the bath at fixed damping from varying it at fixed $K$. Preserved the open upper endpoint of the guaranteed interval, the better pointwise numerical thresholds at symmetry and the limited scope of strict temperature ordering. The conclusion separates the affinity condition from the finite prefactor and asks what happens when the witnessing length grows. No analytic result or verification status changed.

Added Giovannetti and Fazio, [quant-ph/0405110v3](https://arxiv.org/pdf/quant-ph/0405110v3), §III.1, (26)–(27), (35)–(36) and the following low-transmissivity discussion. Their retention is $1-g$. The [APS record](https://doi.org/10.1103/PhysRevA.71.032314) identifies the publication, with full text accessed via the author version. Rechecked the published PDFs linked above for Khatri et al., Proposition 2 and (204), García-Patrón et al., p. 210501-4, and Bausch and Leditzky, §4.1, Fig. 3 and Table 1. Revisited the numerical classification near Fig. 8 of García-Patrón et al. v2 and the reported vectors in Bhalerao and Leditzky v1, Table 4. Checked Fern and Whaley v3, pp. 6–7, Agarwal et al. v2, §4.2, and Huang et al. v1, Appendix A.11 for the quoted symmetric benchmarks using the versioned URLs in the source table. These are reported comparisons only.

### Round 4 (2026-12-15, GPT-6, independent fresh-context adversarial referee)

I restricted the sign-change description to mixed inputs and strictly positive damping below one half. Pure inputs give the zero function. I made the positive bath domain of the strict threshold statement explicit, quantified the symmetry in the reported nine-copy example, specified the nine rounds of five-qubit concatenation and corrected the accent in the Épi title.

I checked the versions linked above, including Giovannetti–Fazio v3, (35)–(36), Khatri et al., journal Proposition 2 and (204), García-Patrón et al., journal p. 210501-4 and v2 (29)–(36), Bausch–Leditzky, published §4.1, Fig. 3 and Table 1, and Bhalerao–Leditzky v1, Table 4. I rechecked Fern–Whaley v3, pp. 6–7, Agarwal et al. v2, §4.2, Huang et al. v1, Appendix A.11, Devetak v6, Proposition 7, Hayden et al. v2, Theorem 6 and Audenaert et al. v1, Proposition 2. The symmetric values are reported benchmarks. The interval claim relies only on the calculations in the paper and established results.

I checked the uniform Choi bound at fixed length, the mixed limit at the first zero and the alternating signed sum that rules out equality in strong subadditivity. The spectral table gives two independent binary laws including at a repeated root. The comparison on the negative side of the sign change has the correct direction, and clipping the odds leaves the symmetric optimum at population one half. The environment estimate needs even length for nonnegativity in Fourier inversion. The two affinities give a strict test at interior letters after taking an endpoint limit. The general interval excludes its right endpoint. I reran the mapped checker, confirming the rational bracket, width and the strict lower bound $2^{-287}$ at length 1700. Only the scalar tests have NUMERIC coverage.

**Strongest Case for Rejection.** Diagonal optimization was previously asserted, numerical examples already existed and the symmetric guarantee is weaker than published code points. The all-bath quantitative separation and independent strict finite-length ordering support Full Paper scope. Correctness 4/5, Novelty 4/5, Significance 4/5, Exposition 4/5. Keep major-update pending formalization.

Tectonic compiled the revised draft with no overfull boxes, unresolved citations or references, or bookmark warnings. All 12 bibliography entries are cited. The manuscript and bibliography contain no internal work logs or file references.

### Exposition Polish (2026-12-15)

Elevated the Abstract, Section I (Introduction), and Section VII (Conclusion and Open Problems) to sharpen quantitative prior-art positioning (full-width Table I), conceptual proof mechanisms before Section II, explicit main-contribution summaries, and four sharply scoped open problems. Sections II--VI, Appendices A--C, `references.bib`, and all theorem/lemma/equation/table/citation labels in `labels.json` remain unchanged; `editorial_status` and the Paper-to-Lean Verification Map are unchanged pending formalization.

## Known Limitations

The repetition test cannot reach $K\le4$. No length-uniform positive flag loss is established. Both exact quantum capacity and the exact positive-bath boundary remain open. All analytic claims remain unverified in Lean 4.

## Concrete Next Steps

1. Formalize the results marked NONE, including the required quantum entropy foundations and published inputs. Reconcile each statement with its exact proof.
2. Require independent coordinator builds, kernel replay and standard-axiom checks, then refresh the manuscript, dates and publication checks before any validation.
