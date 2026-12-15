---
paper: pauli-hashing-gap
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: quantum-info
review_rounds: 4
last_reviewed: 2026-12-15
verdict_summary: "The all-block upper correction improves the low-noise order and has a matching local exponent. Independent review found no analytic gap. Formalization remains pending."
next_steps: "Formalize the analytic results, including the one-use flag comparison, and replay the proofs before validation."
tags: [quantum-capacity, pauli-channel, hashing, coherent-information, relative-entropy]
---

# Peer Review & Editorial Ledger — pauli-hashing-gap

## Editorial Verdict

In review as a **Full-Paper Preprint** candidate. The uniform entropy comparison gives a converse for every qubit Pauli law at low noise, a matching exponent for its relaxation, and a growing exact block range for BB84. The draft remains in review pending formalization.

| IEEE T-IT axis | Rounds 1 and 2 | Rationale |
|---|---|---|
| Correctness & Rigor | 4/5 | Independent review found no analytic gap in the submitted proofs. Exact scalar tests pass. Lean remains pending. |
| Originality & Technical Novelty | 4/5 | The remainder in the entropy comparison preserves the coefficient of the logarithmic eigenvalue ratio, enabling sharp local asymptotics. |
| Significance & Scope | 4/5 | Replaces a polynomial low-noise correction with a bound smaller than all powers uniformly over length, with separate finite-length uniqueness. |
| Clarity, Conciseness & Exposition | 4/5 | Explicit conventions, quantitative comparison and proof of the scope of the flag comparison. The recovery argument is separated from the main estimate. |

Standalone metadata, abstract, source citations and PDF checked. Tectonic and `python3 -B scripts/check_papers.py --compile pauli-hashing-gap --strict-bib` passed with no errors, undefined references, uncited entries, overfull boxes or bookmark warnings.

## Strongest Case for Rejection

An exact exponent for a local relaxation could be mistaken for an exact asymptotic capacity formula. There is no positive lower bound on the true gain here. The cutoff for the strongest theorem is small and its finite-length proof still loses exponentially in length. The integral representation, recovery theorem and Pauli orthogonality are existing tools. The case for a full paper rests on the dimension-independent comparison that combines them with spectral control. It changes the achievable precision of the regularized converse to every algebraic order for the full class of qubit Pauli laws, without assuming the one-use optimizer. The independent search found no competing estimate with this precision. The one-use flag optimization still has a polynomial correction under the published sufficient conditions. Its scope excludes other types of extensions.

## Paper-to-Lean Verification Map

There is no paired BB84 statement in the Lean problems directory. The problem metadata say pending. No kernel checks or Lean claims are attached to this draft.

| Printed result | Coverage and exact scope | Verdict |
|---|---|---|
| Table I and Appendix B, flag comparison | Asymptotic minimum $(4+o(1))q^2\ln(1/q)$ in nats over one-use four-label complex flags satisfying Kianvash et al. (38). Pending formalization. | NONE |
| Lemma 1 | All finite references, any nonnegative penalty and all positive lengths. Pending formalization. | NONE |
| Theorem 1 | Both conventions for q in (0,0.001], all Pauli weights including zeros, both choices of d, every reference and length, regularized bound. Pending formalization. | NONE |
| Lemma 2 | Positive definite W, state V bounded by 4W including singular V, exact two constants. Pending formalization. | NONE |
| Theorem 2 | BB84 and fixed full-support Pauli rays, sharp local limit even for a separable pair of qubits, capacity limsup only. Pending formalization. | NONE |
| Theorem 3 | Strict criterion and simultaneous range for every fixed K in (0,1/8), BB84 only. Pending formalization. | NONE |
| Section V scalar examples and Section III margins | `attempts/bb84-channel-quantum-capacity/code/verify_bb84_audit.py`, functions constants and rates. Only the finite arithmetic is certified. | NUMERIC |
| Proposition 1 | Independent flips for 0 < q < 1/2 and every nonnegative s, conditional on the cited recovery theorem. Pending formalization. | NONE |
| External inputs | Quantum coding, data processing, purified distance, the flag optimization and universal recovery as logged below. | CITED |

## Primary-Source Literature Verification Log

Checked the indicated versions on December 14, 2026. Publication metadata were cross-checked with Crossref. Numbering follows the inspected versions. Author manuscripts serve as access copies where the publisher PDF was unavailable.

| Reference | Version and link | Material checked |
|---|---|---|
| Leditzky, Leung and Smith, Phys. Rev. Lett. 120, 160503 (2018) | [APS accepted manuscript](https://link.aps.org/accepted/10.1103/PhysRevLett.120.160503) | PDF page 5, XZ law, independent equal probabilities, improved leading degradation coefficient 16. |
| Same authors, extended analysis | [arXiv:1705.04335v3](https://arxiv.org/pdf/1705.04335v3) | Eq. (25), Theorem 17, text before Corollary 18 and that corollary. The quantum correction converts to 32 q² ln(1/q) + O(q²) nats. The numerical optimizer identification is explicit. |
| Kianvash, Fanizza and Giovannetti, Quantum 6, 647 (2022) | [arXiv:2008.02461v2](https://arxiv.org/pdf/2008.02461v2) | Round 1 checked §5.5, Fig. 3 and Eqs. (39), (52)–(54) including constraints just below (54). Round 2 also checked the [published article](https://quantum-journal.org/papers/q-2022-02-09-647/pdf/), pp. 8–10, Proposition 5.1, Eqs. (32), (37)–(43), including all projector constraints. |
| Devetak, IEEE Trans. Inf. Theory 51, 44–55 (2005) | [arXiv:quant-ph/0304127v6](https://arxiv.org/pdf/quant-ph/0304127v6) | Proposition 7 and Eq. (53), operational meaning of regularized coherent information. |
| Frenkel, Quantum 7, 1102 (2023) | [Published PDF](https://real.mtak.hu/186629/1/q-2023-09-07-1102.pdf) | Theorems 6 and 7, §6.1 Eq. (15). The draft rederives both integral identities. |
| Tomamichel, Colbeck and Renner, IEEE Trans. Inf. Theory 56, 4674–4681 (2010) | [arXiv:0907.5238v2](https://arxiv.org/pdf/0907.5238v2) | §II, purification characterization, Lemmas 5 and 7. Only normalized states used. |
| Junge et al., Ann. Henri Poincaré 19, 2955–2978 (2018) | [arXiv:1509.07127v3](https://arxiv.org/pdf/1509.07127v3) | Theorem 2.1, Eqs. (17)–(19). The rotation parameter is half the integration variable. |

## Round-by-Round Review Log

### Round 1 (2026-12-14, GPT-6, drafting and revision)

- Read all four BB84 attempts and associated Python sources. The proof combines the scheduled recovery and clipping arguments with Claims 1–3 of the audit. The earlier oscillator calculations and threshold claims are outside this paper.
- Checked signs and normalization by rederiving the two spectral coefficients, including the receiver trace factor, both orientations, zero weights and ties. Checked the log determinant endpoint at singular V, the convexity estimate near 1 and the support reduction. Checked that the general law uses total error and its sharpness assertion requires fixed strictly positive error proportions.
- Rechecked the rank-two construction via the product in the opposite order, the entropy tangent direction and the small-t limit. Verified the direction of the reference discard, the positive tensor product inequality in the resolvent estimate, the zero tail branch, strictness and the asymptotic constant 1/8.
- Ran `python3 -B attempts/bb84-channel-quantum-capacity/code/scheduled_low_noise.py` and `python3 -B attempts/bb84-channel-quantum-capacity/code/verify_bb84_audit.py`. Both passed. The second checks upper square roots, rational log intervals and upper corrections below 10^-209 and 10^-4574 bits with uniqueness criteria through 7200 and 525000. These checks cannot establish the analytic inequalities.
- Searched for BB84 and Pauli quantum capacity with low noise, XZ, hashing equality, flagged extensions, exponential improvement, less noisy, coherent information and approximate degradability, including 2026 work. No matching uniform estimate or sharp local limit found. No global priority assertion. At this stage Section I compared only the three-parameter family.
- Corrected two overfull lines and checked final PDF references. No human contributor on the opt-in list supplied material used here.

### Round 2 (2026-12-14, GPT-6, independent fresh-context referee)

**Disposition.** Retain as a Full-Paper Preprint candidate in major revision. Correctness **4/5** pending formalization, novelty **4/5** for dimension-independent control of the logarithmically amplified terms, significance **4/5** for a uniform all-orders converse and exact finite-block range, exposition **4/5** after clarifying the scope of sharpness and the prior-art comparison. The strongest objection above precludes interpreting the local result as a capacity asymptotic equality.

- **Model and replacement.** Checked all four earlier attempts and the written BB84 problem. No paired BB84 Lean module exists. The two uses of $q$ agree with the specified independent-flip and total-error conventions respectively. The full diagonal of the complementary output is a product for every input. The reference cancels in each difference and tracing out earlier environment sites lowers each penalized receiver term. The direction therefore requires a nonnegative penalty. Compactness enters only for fixed dimension. Superadditivity yields a limit without regularized attainment.
- **Entropy comparison.** Recomputed the log-determinant boundary terms, including integrability at singular $V$, the congruence counting identity, the weighted projection estimate and the endpoint interpolation for the negative part. The two one-sided errors have constants $\ln(4)/4$ and $\ln(2)/4+3/8$. The receiver trace removes cross terms with the correct factor of two. Interchanging both reference and error labels justifies reversal, including zero-mass exclusions. The bound on each general shift follows from the entropy of a three-letter law even for a varying or sparse ray. Rechecked the three sign ranges, the improved $d$, and summation by contraction columns. Ties add no positive excess.
- **Sharpness and block range.** The witness gives a diagonal Gram product, not merely specified diagonal entries. The entropy tangent is an upper bound and produces the required lower bound after subtraction. Keeping the slack fixed before taking the small-noise limit gives $-1/4$ or $-1/[4(1-\min u_k)]$ with full support as stated. Clarified that the unrestricted-reference supremum need not be realized in a replacement sequence. Rechecked the order of the two tensor factors in the Hessian bound, continuity at the singular endpoint, the zero-tail branch, the empty retained set and strictness via invertibility. The coefficient $-1/4+2K$ is strictly negative only in the claimed range.
- **Recovery and arithmetic.** Verified the rotation sign against Eq. (18), half-parameter, phase cancellation, normalized fidelity and contraction for both signs of the cosine, including coincident purifications. Specified the relaxed interval for the entropy maximization. Reran both Python commands in Round 1 with assertions enabled. Corrected the rounding description to apply the first upward square root to $4q(1-q)$, just as in the independent checker. The 60-term positive log series, its upper tail, shifts by negative powers, the lower bound $0.69$ and both strict endpoint tests give the printed inequalities. These checks certify only the finite arithmetic. The oscillator scripts concern a different regime and supply no input to this paper.
- **Prior art.** Independently checked all seven sources and locators above, distinguishing the APS accepted manuscript from v3 numbering. Searched BB84, XZ and Pauli channel capacity with low noise, approximate degradability, flags, hashing optimality, superadditivity and perturbation terms through 2026. One-use local perturbation criteria such as [arXiv:2507.16920v2](https://arxiv.org/pdf/2507.16920v2), abstract and Example 2, concern a different optimization. No claim of exhaustive priority. The original comparison only excluded the plotted three-parameter subfamily. The new Appendix B remark uses the actual projector constraints (38) for the full unsplit, one-use optimization. Checked the feasible normalized vectors and row weights, the transpose in the Gram matrix and the two transposed minors with opposite signs. Their combined squared norm forces residual eigenvalue mass at least $(2-o(1))q^2$ even with complex phases. The matching factor four in entropy is derived here, not attributed to the cited source. This supporting extension was added in Round 2 and awaits formal verification along with the main proofs.
- **Standalone checks.** Updated disclosure and README, checked the contact and employer wording, verified the absence of internal references and checked each bibliography entry against a citation. Tectonic and the strict paper checker passed without undefined references or citations, overfull boxes or bookmark warnings.

### Round 3 (2026-12-15, GPT-6, editorial revision)

Reworked the opening around the two entropy costs and the order of the noise and length limits. Compared the simulation error with the flag optimization under its actual sufficient conditions. Explained the slope and shift for one BB84 component and the independent role of the column norm bound. Kept per-flip and total error probabilities separate, restricted the matching general exponent to fixed positive proportions, and distinguished the finite-length optimizer from the regularized upper bound. The conclusion identifies the common-input constraint, the cost of clipping and the boundary of the support as open questions. No changes to technical results or formal status.

Rechecked [Leditzky, Leung and Smith, extended v3](https://arxiv.org/pdf/1705.04335v3), Theorem 17 and Corollary 18 including the numerical premise, and [Kianvash, Fanizza and Giovannetti, journal version](https://quantum-journal.org/papers/q-2022-02-09-647/pdf/), pp. 8–10, (36)–(43) and Proposition 5.1. Added Bhalerao and Leditzky for numerical context only. Inspected [arXiv:2508.09978v1](https://arxiv.org/pdf/2508.09978v1), §5.1.2, (5.17)–(5.20) and Fig. 4 for the BB84 convention and nonorthogonal repetition inputs. Publisher full text was unavailable via the DOI. Confirmed journal pagination and issue via [Crossref](https://api.crossref.org/works/10.1109/TIT.2026.3730244).

### Round 4 (2026-12-15, GPT-6, independent fresh-context adversarial referee)

The opening now specifies small flip probabilities, gives the actual lengths and overlap in the numerical example, and explains how the remainder uses an arithmetic mean to preserve the leading slope. The comparison table credits Appendix B for evaluating the published flag optimization.

I checked the linked versions of Leditzky et al. v3, Theorem 17 and Corollary 18 with its numerical premise, Kianvash et al., journal Proposition 5.1 and (37)–(39), and Bhalerao–Leditzky v1, §5.1.2, (5.17)–(5.20) and Fig. 4. I also checked Devetak v6, Proposition 7, Frenkel's journal Theorems 6–7, Tomamichel et al. v2, Lemmas 5 and 7 and Junge et al. v3, Theorem 2.1, at the source links above. The coefficient 32 multiplies $q^2\ln(1/q)$ after conversion to nats. The coefficient 4 belongs to the stated sufficient flag constraints.

I checked the telescoping penalty after discarding earlier outputs, the integral remainder for singular perturbed states, the two orientations of an off-diagonal pair, zero error probabilities and the column sum after conjugating by the reference marginal. The entropy tangent in the separable example uses full support. The regularized conclusion only takes the upper bound. I checked the clipping inequality and invertibility of all multipliers, the rotated recovery factors and the two transverse flag minors. The mapped rational checker passed, including the upward square-root bounds and opposite log endpoints at 7200 and 525000 uses. Only the finite scalar checks are NUMERIC.

**Strongest Case for Rejection.** Sharpness of a relaxation gives no code improving on hashing at arbitrarily small noise. The Full Paper case rests on a uniform converse beyond every polynomial order and exact optimality on a growing block range. Correctness 4/5, Novelty 4/5, Significance 4/5, Exposition 4/5. Keep major-update pending formalization.

Tectonic compiled the revised draft with no overfull boxes, unresolved citations or references, or bookmark warnings. All 8 bibliography entries are cited. The manuscript and bibliography contain no internal work logs or file references.

## Known Limitations

The local witness need not occur as the other outputs of a common block input. The actual regularized correction might vanish identically near zero. The finite-block result supplies a sufficient range only.

## Concrete Next Steps

1. Formalize all NONE entries, matching the two noise conventions and external hypotheses. Reconcile the printed statements against unfolded definitions.
2. Require independent coordinator replay of each backing module, build and standard-axiom audit, then repeat the date, strict compilation and publication checks before any validation.

### Exposition Polish (2026-12-15)

Elevated the Abstract, Section I (Introduction), and Section VI (Conclusion and Open Problems) to flagship *IEEE Transactions on Information Theory* exposition standards: tightened the single-paragraph abstract (explicit quantitative bounds, both noise conventions, proof mechanism, and sharp scope), structured Section I around the four quantitative prior-art positioning axes with a full-width comparison table (`Table~\ref{tab:comparison}`), articulated the spectral slope-cancellation barrier and the three interlocking proof mechanisms (additive-error quadratic enclosure, wide-range recovery, and penalized spectral clipping), added an itemized Main Contributions summary and Organization roadmap, and expanded Section VI into a unified synthesis with four concrete open problems. Zero theorem/lemma/proposition statements, proofs, equations, citations, or labels in Sections II–V and Appendices A–B were altered (`labels.json` unchanged). `editorial_status`, `target_venue`, and the Paper-to-Lean Verification Map remain completely intact pending Lean 4 formalization.
