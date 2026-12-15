---
paper: johnson-lp-transition
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: coding-theory
review_rounds: 4
last_reviewed: 2026-12-15
verdict_summary: "Independent review supports a Note on the unique sparse Johnson LP optimum, pending Lean verification."
next_steps: "Formalize the normalized LP, the two optimality certificates, both uniform sign arguments and the comparisons, then independently replay the proofs."
tags: [constant-weight-codes, johnson-scheme, linear-programming, hahn-polynomials]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

In review/revision. Note Preprint candidate for one exact relaxation result with a sharp multiplicative comparison.

- **Correctness & Rigor** 4/5. Independent review found no outstanding mathematical gap. Lean remains pending.
- **Originality & Technical Novelty** 4/5. The concave cost comparison selects the extra degree and yields exact finite parameters across two transitions.
- **Significance & Scope** 3/5. Growing ordinary Johnson instances include simultaneous binding constraints but have zero rate per coordinate.
- **Clarity, Conciseness & Exposition** 4/5. The proof separates optimization from the two sign arguments.
- **Standalone compliance** Checked for internal references, proper metadata, one-paragraph abstract and scope disclosure.
- **Build check** Tectonic and the strict bibliography and compilation checks passed, with zero errors, undefined references or citations, bookmark warnings or overfull boxes. The date check passed.

## Strongest Case for Rejection

This solves only the continuous relaxation. Packing and shortened Plotkin already give the correct leading order away from transition windows in much of the range. The case for a Note rests on uniqueness, the exact formula with arbitrary lower-order offsets at one, and a genuine simultaneous-constraint gain, including a ratio of 5/9 to shortened Plotkin. No comparison to all integer or semidefinite bounds is claimed.

## Paper-to-Lean Verification Map

| Stated result | Backing declaration or external input | Verdict |
|---|---|---|
| Theorem 1, exact value, unique intersection vector, both asymptotics and transition windows | Pending formalization of Sections II–IV | NONE |
| Table I and Section V, normalized comparisons | Analytic calculations, pending formalization | NONE |
| Maximum anticode in Section V | Ahlswede and Khachatrian, p. 126, Theorem (i), index one | CITED |

## Primary-Source Literature Verification Log

| Reference | Version and URL | Checked scope |
|---|---|---|
| Valiant | [Mathematisch Centrum ZW 71/76, February 1976](https://ir.cwi.nl/pub/6874/6874D.pdf) | Abstract and §§1–3. Section 2 reports a computer solution with unique optimum 52 for (14,6,7). Section 3 proves nonexistence. The note derives the normalized constraints independently. |
| Schmidt and Weiß | [arXiv:2508.12806v2, 27 March 2026](https://arxiv.org/pdf/2508.12806v2) | Abstract and §1 opening explicitly separate ordinary Johnson from their solved schemes. Context only. |
| Ahlswede and Khachatrian | [Published journal PDF, 1997](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/122.pdf), [publisher metadata](https://doi.org/10.1006/eujc.1995.0092) | Equations (1.2), (1.9), p. 126 Theorem (i). Their set size is w and intersection threshold k. The strict interval follows because the ratio n/(Dk) tends to 1/ξ strictly between 1/2 and 1. |
| Linz, overlap check only | [Discrete Math. Lett. 17 (2026), 51–56](https://www.dmlett.com/archive/v17/DML26_v17_pp51-56.pdf) | §2, Theorem 2.3 concerns forbidding a singleton intersection, a different constraint. |
| Chailloux and Debris-Alazard, context and overlap check | [Author version, April 28, 2026](https://opencryptology.org/2024/730/versions/20260428T172000Z.pdf) | §4.2, Theorem 7 gives an MRRW-type upper bound on the Johnson LP. No matching primal optimum is asserted there. |
| Kiermaier and Klawuhn, overlap check only | [arXiv:2612.00648v2](https://arxiv.org/pdf/2612.00648v2) | §4, Lemma 4.6 and Remark 4.8 discuss the design LP and the unique Steiner intersection distribution at index one. Our mixed optimum lies strictly below packing. |

## Round-by-Round Review Log

### Round 1 (2026-12-14, GPT-6 drafting and revision)

Checked the simplex inversion, positive diagonal normalization, both active-set equality cases including ties, and mass positivity for the mixed candidate. The two series use a common summable factorial bound. Fixed offsets one on the intersection side and one and two on the transform side require separate checks. The mixed branch at transform offset two has positive limiting slack. The lower-order windows use finite comparisons throughout. Table I follows symbolically from the theorem, the count in Section V and the cited anticode theorem. No rounding is used.

Searched for exact Johnson LP optima, tight packing and Steiner bounds, and Wilson-type intersection LP thresholds. No matching mixed optimizer was found in the sources checked. This is a limited novelty assessment. Prior attempts in attempts/constant-weight-code-rate were read, including the December 14 audit. Re-ran both Python scripts in its code directory with python3 -B and the embedded December 12 Gemini script. The threshold checks passed and the rational verifier reported 60 optima, including four combined cases. The embedded floating-point checks are unrelated to the proof. No finite search certifies eventual feasibility.

### Round 2 (2026-12-14, GPT-6 independent fresh-context referee)

- **Normalization and uniqueness.** Rechecked the pair kernel, detailed balance including the end atoms, both triangular recurrences, compactness and the signed inverse. The derivation now counts reversed pairs to identify the distance-indexed LP explicitly. Independently recovered the three row slacks and checked the ties at $P=S$, $b=z$ and $b=1$. On the mixed branch the endpoint comparison forces a strict cost gap for every interior degree. The revision makes the nonzero determinant and the positive multiplier needed for equality explicit. The abstract now avoids suggesting that two tight rows always force a positive extra mass.
- **Windows and tails.** At $\lambda=1$ the estimate $1/x=o(w)$ follows even if $A_k$ diverges sublinearly. At $\xi=1$ any mixed mass tends to zero. Branch switching is harmless because both sign proofs use subsequences. Recomputed the intersection corrections through offset four and the transform lower bounds at offsets two through four. For diverging offsets the common factorial majorant controls both sums, including $j/w\to1$. The revision specifies the final residual term and the convex combination for the intersection tail. At two the proof loses strict inequalities, as now stated separately for each parameter.
- **Comparisons and sources.** Re-derived the shortened bound $1/A_k$, the index-one anticode count and the leading ratio $5/9$. All constants are symbolic, so no rounding is involved. Reopened the primary sources above and searched for exact Delsarte LP optima, sparse Johnson packings and classical association schemes. No inspected source gave this mixed optimum. The introduction now quantifies the conflict between the two bounds. The conclusion and summary limit the comparison to the stated relaxation and parameter range.
- **Independent reproduction.** Reran both scripts in attempts/constant-weight-code-rate/code with Python 3 and bytecode disabled. The threshold verifier passed 347 small cases, one spectral witness and 120 threshold cases. The rational audit passed 29 packing, 13 shortened, 14 spectral and 4 combined cases, and reproduced the negative entry at $(324,36,12)$. This last example precludes dropping the eventual qualifier. The embedded December 12 Gemini script also passed. Its floating-point assertions supply no interval certificate. None of these computations establishes an infinite-sequence result.
- **Disposition.** Correctness 4/5, novelty 4/5, significance 3/5, exposition 4/5. The strongest rejection argument above limits the recommendation to a Note. Keep major-update pending formalization. No matching Lean declarations were available to unfold. Checked all three bibliography entries, labels, standalone formatting and disclosure of the independent AI review.

### Round 3 (2026-12-15, GPT-6 editorial revision)

Revised the abstract, introduction and closing discussion. Kept both calculations in Section V intact. The opening now distinguishes LP attainability from code existence and uses the two incidence comparisons to motivate the quadratic scaling. The discussion connects the two excluded boundary values to specific slacks. The theorem, technical sections and verification map are unchanged. Retain major-update pending Lean verification.

Reopened [Valiant, ZW 71/76](https://ir.cwi.nl/pub/6874/6874D.pdf), §§1–2 for shortening via length 12 and the unique LP optimum, plus the abstract for nonexistence, [Schmidt and Weiß, v2](https://arxiv.org/pdf/2508.12806v2), abstract and §1 for the distinction between ordinary and $q$-Johnson, and [Ahlswede and Khachatrian, published version](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/122.pdf), (1.9) and p. 126 Theorem (i) for index one. Added the [Chailloux and Debris-Alazard author version of April 28, 2026](https://opencryptology.org/2024/730/versions/20260428T172000Z.pdf) as methodological context. Rechecked §4.2, Theorem 7 and its proof on pp. 25–26 for the first Hahn zero and fixed-fraction limit. No comparison of finite constants with that dual construction is claimed.

### Round 4 (2026-12-15, GPT-6, independent fresh-context adversarial referee)

**Disposition** — Retain `major-update` as a Note candidate. Correctness 4/5, originality 4/5, significance 3/5, exposition 4/5. The theorem and comparisons remain pending as indicated in the verification map.

**Strongest Case for Rejection** — A better constant for an unrounded LP at zero limiting rate need not imply a stronger bound on realizable codes than one can get by rounding or using additional constraints. The exact finite formula across both transition windows and the strict cost comparison singling out the extra degree justify a Note. The proof gives no effective threshold.

**Checks and changes** — Reconstructed the diagonal normalization and triangular inverse, checked the three slacks and the equality cases at the branch switch, and checked the two factorial majorants and offsets through four. The introduction now quantifies the incompatible degree-zero requirements in the worked example. The conclusion distinguishes limits approaching two from assertions at two. The entry at offset four also loses its positive margin there, so the question now addresses both affected intersection entries. No numbered result or proof changed. The two Python scripts in the Round 2 log passed again, including the finite obstruction and four combined cases. There is no rounding or computation in the proof.

**Source checks** — Added Delsarte's original account of inner distributions and verified the Johnson polynomials and transform positivity in his [1974 chapter, Mathematical Centre Tracts 55](https://ir.cwi.nl/pub/13078/13078D.pdf), pp. 143–145, including Section 3, Theorem 2. Verified [Valiant's 1976 report](https://ir.cwi.nl/pub/6874/6874D.pdf), abstract and Sections 1–2, for shortening to $(12,6,5)$, uniqueness and the claimed nonexistence. Checked the index-one interval in [Ahlswede and Khachatrian's published paper](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/122.pdf), p. 126 (1.9) and Theorem (i), the scope exclusions in [Schmidt and Weiß v2](https://arxiv.org/pdf/2508.12806v2), abstract and Section 1, and the dual bound of [Chailloux and Debris-Alazard, April 2026 version](https://opencryptology.org/2024/730/versions/20260428T172000Z.pdf), Theorem 7. The [IEEE publication record](https://ieeexplore.ieee.org/document/10713918) gives vol. 71, no. 1, pp. 297–316, Jan. 2025. The theorem locator refers specifically to the author version. Each of the five references appears in the paper.

**Build** — Tectonic compiled the revised draft with no overfull boxes, undefined references or citations, or bookmark errors.

### Exposition Polish (2026-12-15)

Elevated the Abstract, Section I (Introduction), and the closing Discussion and Open Problems subsection of Section V (`\label{comp}`) to flagship *IEEE T-IT* exposition quality while leaving Sections II--IV, the comparison calculations in Section V, all theorem statements, constants, proofs, `references.bib`, and `labels.json` completely unchanged. Upgraded Table~\ref{tab} to a full-width quantitative prior-art positioning table, articulated the three technical barriers and three-stage conceptual proof roadmap (including why the factor $s(\xi)$ arises via distinct binding constraints on the two sides of $\lambda=1$), and expanded the closing section with four concrete open problems aligned with the exact boundary margins at $\lambda\uparrow 2$ and $\xi\uparrow 2$.

## Known Limitations

No paired problem statement or backing formalization was located. The case where either limiting parameter reaches two is excluded. There is no explicit onset length, integrality claim or fixed-density rate improvement.

## Concrete Next Steps

1. Formalize the theorem and comparisons and replace pending map entries.
2. Require coordinator build, kernel replay, standard-axiom audit and updated disclosure before validation.
