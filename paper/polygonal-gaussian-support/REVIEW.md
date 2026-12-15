---
paper: polygonal-gaussian-support
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 4
last_reviewed: 2026-12-15
verdict_summary: "An analytic proof claims finite support for all invertible real planar box channels and a uniform polygon bound. The argument survived independent AI review and awaits formal verification."
next_steps: "Encode the planar box problem and formalize all eight results, including the complex curve exclusion, before independent kernel replay."
tags: [gaussian-channel, mimo, finite-support, amplitude-constraint, polygon]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

- **Status** — In review/revision. The authorized drafting exception permits a draft before formalization. The verification gate for publication remains in force.
- **Preprint category** — Full-Paper Preprint candidate. The case rests on the all-amplitude planar polygon theorem and its reusable analytic criterion, including the nonsymmetric case and uniformity through loss of dimension.
- **Correctness & Rigor** — 4/5. Complete analytic arguments in the draft, with no kernel verification.
- **Originality & Technical Novelty** — 5/5. The strongest general structural result found permits curves. The residue and projection argument excludes every positive-dimensional complex gradient component under explicit support-hull assumptions.
- **Significance & Scope** — 5/5. If correct, the proof resolves the binary question of finite support for arbitrary invertible planar box channels. No effective cardinality or capacity formula follows.
- **Clarity, Conciseness & Exposition** — 4/5. Separates the information-theoretic reduction, analytic proof, degeneration and secondary ellipse calculation. The ray and limit arguments still require a demanding read.
- **Standalone compliance** — Checked the abstract, contact, date, AI disclosures, employer disclaimer, external references and absence of internal project discussion in the text.
- **Build check** — Tectonic and strict paper checker, as recorded below.

## Strongest Case for Rejection

The only global step excluding a stationary continuum combines a contour estimate with several different limits. An error at a pole cluster or loss of uniformity when the tangential projection grows sublinearly could leave precisely the nonalgebraic curves that one-variable methods miss. An unproved analyticity assumption on a set of limiting directions would be equally serious. The manuscript compares on shrinking circles, uses the original coarse estimate for a fixed index on the infinite ray, and proves the needed maximum property by rescaling. The independent check below found no fatal analytic gap. Neither finite ray tests nor numerical contour integrals can establish those uniform estimates by themselves. Without the complex discreteness theorem, the ellipse observation alone would merit separate consideration as a much narrower contribution.

## Paper-to-Lean Verification Map

All entries are analytic and pending. There is no frozen problem module for amplitude-constrained-mimo-awgn and no claim of a formal resolution. No floating-point experiment is a proof input.

| Stated result in main.tex | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Theorem 1, finite boundary contacts and polynomial arcs | Pending variational and support-hull reduction | NONE |
| Corollary 1, all invertible real box channels | Pending change of variables and Theorem 1 | NONE |
| Theorem 2, isolated complex stationary points | Pending analytic curve argument including the Appendix | NONE |
| Lemma 1, contour decomposition and bounds | Pending holomorphic deformation and normal half-line estimate | NONE |
| Lemma 2, uniform residue expansion | Pending clustered pole comparison and error bounds | NONE |
| Theorem 3, uniform contact bound and lower example | Pending compactness, local counts and regular polygon argument | NONE |
| Proposition 1, binary criterion for all positive ellipsoid axes | Pending sign symmetry, axis reduction and real convexity argument | NONE |
| Proposition 2, continuation identity and strict lower bound | Pending contour proof and elementary inequalities | NONE |

## Primary-Source Literature Verification Log

| Reference | Version inspected | URL | Locations checked |
|---|---|---|---|
| Smith (1971) | JPL Bibliography 39-13 reproduction of the article abstract, not the journal full text | [NASA NTRS](https://ntrs.nasa.gov/api/citations/19720026325/downloads/19720026325.pdf#page=150) | Entry S087, scalar peak-only finite support and bibliographic data. The manuscript supplies its own proof for this case. |
| Dytso, Goldenbaum, Poor and Shamai (2019) | Published Entropy 21(2), article 200 | [Publisher](https://www.mdpi.com/1099-4300/21/2/200) | Sections 2–3, model (2), Theorems 3 and 8. Table I specializes to the planar identity channel, full-dimensional compact convex set containing zero, squared radius at most log base two of e for the boundary result. |
| Eisen, Mazumdar and Mitran (2023) | Published Entropy 25(8), article 1180 | [Publisher](https://www.mdpi.com/1099-4300/25/8/1180) | Input sets (1)–(2), Theorem 3 (101). Compact branch, moment constraint chosen slack. This is containment, which permits one-dimensional manifolds in dimension two. |
| Dytso, Barletta and Kramer (2024) | ISIT accepted author manuscript at Politecnico di Milano, six pages. The final IEEE typeset version was not the text used. | [Author PDF](https://re.public.polimi.it/retrieve/95f8617c-b89c-443c-aca8-92c8fa0c0709/MIMO_2x2.pdf#page=1), [version record](https://re.public.polimi.it/handle/11311/1276567), [TUM proceedings record](https://portal.fis.tum.de/en/publications/on-22-mimo-gaussian-channels-with-a-small-discrete-time-peak-powe/) | Lemma 2, Theorems 1–3, (14)–(15), (33)–(34), Definition 2, Lemmas 4–6 and (36)–(46). Theorem 3 prints a strict upper limit on the major semiaxis, unlike the abstract. The counterexample addresses two steps used in its proof. |
| Same authors | Extended arXiv v1, 30 Jan 2024 | [arXiv](https://arxiv.org/pdf/2401.17084v1) | Cross-check of Section III-B, the displayed bound (42), analytic extension discussion in Appendix D and start of Appendix E. The paper targets the author manuscript above. |

Web searches combined Gaussian capacity and optimal inputs with per-antenna peaks, polygon, parallelogram, box, polytope, optical MIMO, analytic manifolds, finite support, ellipse, ellipsoid, two-point, erratum, correction and 2026. No equivalent polygon or uniform theorem surfaced. Search coverage is not a priority guarantee. The angle-free radius comparison follows directly from the Laplacian criterion and line analyticity and is explicitly credited as a consequence.

## Round-by-Round Review Log

### Round 1 (2026-12-14, GPT-6, drafting and source audit)

- Read the problem, all five earlier attempts and all three scripts. The proof synthesizes the 12 December support-hull and local product arguments, the 14 December scheduled gradient method and the subsequent audit's asymmetric extension, uniformity and ellipse correction. Width numerics and high-amplitude asymptotics are not premises.
- Checked the isolation-to-normal-gap step, arbitrary imaginary shifts in the normalized edge transforms, the deformation seam and orientation, the multiple-zero circles, and the scale relative to the largest summand even at cancellation.
- Checked the zero tangential limit, endpoint slopes, changes of sign of competing normal projections, bounded disk perturbations on an unbounded ray, and the change of limits at fixed index. Verified independence for a positive tie and a separate argument for zero ties. No complex structure is assumed for the limiting cone.
- Added a self-contained local holomorphic disk argument using power sums, the maximal distinct root count and finite monodromy. The counting argument also covers repeated roots and constant or collinear limiting signals. Unit directions survive when edges shrink.
- Verified the equality case in the binary test, the contour sign and normalization, and the bounds using 3 < π < 22/7. The critique applies to the inspected equations only. Existence of a genuine continuation is intact.
- Reran strip_width.py, box_residues.py (mpmath 1.3.0), verify_mimo_audit.py and the inline Python in the Gemini attempt with Python 3 and bytecode disabled. The exact ray checks passed 14,850 combinations, including 1,100 crossings. The ellipse regression gave about −128.55544. These are diagnostic checks only. The inline script omits the earlier rhombus optimization.
- Tectonic compilation fixed the initial slight overfull paragraph and BibTeX surname grouping. The command `python3 -B scripts/check_papers.py --compile polygonal-gaussian-support --strict-bib` passed with zero errors and warnings. No overfull boxes, undefined citations or references, or bookmark warnings remain.

### Round 2 (2026-12-14, GPT-6, independent fresh-context adversarial referee)

**Disposition** — Keep as a Full-Paper Preprint candidate under `major-update`. Correctness 4/5, novelty 5/5, significance 5/5 and exposition 4/5. The all-amplitude box claim survives this reading. I found no fatal gap in the exclusion of complex curves. The full quantitative count is nonconstructive. The eight numbered results all lack formal proofs, and no paired problem statement is available. The AI review is independent of drafting and supplies no kernel certification.

**Proof checks and changes**

- I checked the Gaussian bounds, weak continuity, entropy derivative, equality on the support and strict supporting inequalities after posterior averaging. A nonconvex constraint need not contain its support hull. Only membership of each support point in the constraint is needed. Accumulation of contacts at an edge atom would force stationarity there. This justifies the strict normal gap used in the contour proof.
- The contour has no logarithm. Vertex dominance is uniform in imaginary shifts and positivity controls the real core. I made the range of the radial cutoff explicit. Orientation changes cancel in the real coordinates and the differential form. The raised contour is bounded against the largest summand, even if the residue sum cancels. Added the integrated circle error divided by that summand, including the circle length and multiplicity factor. Normal Gaussian integration gives the stated positive imaginary coefficient.
- On the ray I checked zero limiting tangential projection, endpoint slopes, opposite parallel edges and crossings at or beyond the origin. Made the crossing identity and the integrated quadratic margin explicit. Uniform exclusion on a single circle follows before fixing the index. Only the coarse bound is needed afterwards. A vertical analytic branch would force the entire forbidden fiber, so projection is open.
- For positive ties only the larger residue scale must cancel. The coordinate determinant is nonzero because the other tangential projection cannot vanish. A zero tie uses products of real lines and requires no such determinant. The peak argument works on relatively open pieces using finite closed covers. A strict gap passes to rescalings by boundary compactness without analytic structure on their limit set. On the imaginary levels of the quadratic form, the slice barrier is strictly negative off the slice. Its propagation supplies a whole punctured null line, where generic phase breaks every tie of pole slopes.
- In the Appendix the maximal distinct root count gives a nonzero squared Vandermonde determinant times positive multiplicities. Passage to the factorial cover handles monodromy, including repeated roots. Newton identities and Rouché bound perturbed fibers without a simplicity assumption. Uniformity uses complex convergence at the limiting law, never uniform contour constants across changing polygons. I checked the line and point cases, unit directions of vanishing edges and the regular polygon lower example.
- The abstract promised a classification of binary laws while Proposition 1 tested a specified pair. Added the converse using coordinate reflections and strict gap comparisons, including repeated longest axes. Checked the threshold equality and the two unused contacts. Made the evaluation of the analytic continuation on the slit domain explicit, including its second coordinate. The residue sign, factor of two from evenness, and strict bounds above 14 and below 8 follow analytically. The contradiction concerns the proposed complex logarithm and growth estimate, leaving the ellipse finiteness conclusion open here.

**Sources and checks** — I independently checked the JPL abstract S087, both published Entropy articles at the locations above and the six-page accepted conference manuscript, pp. 2–5. In particular (15) and (34) are strict, (40) places the logarithm inside the expectation and (42) is stated for every real argument. The extended arXiv v1, p. 8, Appendices D–E, separates the valid existence argument at (68) from the pointwise estimate. I found no stronger polygon result or matching correction in additional searches on box and polytope inputs, optical MIMO, ellipsoids, two-point signaling and 2026 Gaussian support results. The source limitations in the table still apply.

Reran all three Python scripts and the earlier inline block with bytecode disabled. The exact ray check passed 14,850 cases including 1,100 crossings. The width script returned 999716 and 999804 in upper millionths. Both mpmath 1.3.0 and 1.4.1 reproduced the six residue tests. The two quadratures for the ellipse again agreed to within $10^{-6}$. These checks supply diagnostics only. Checked citations, short title, date, metadata, disclosure, and the absence of internal references. The targeted Tectonic compilation and strict bibliography check reported no issues for this manuscript.

### Round 3 (2026-12-15, GPT-6, editorial revision)

The new opening contrasts disks and regular polygons at the same radius, using the strict Hessian inequality and symmetry already in the paper. The introduction separates support size from radius count, gives the orthogonal-channel benchmark, and explains why the proof changes from the feasible set to the support hull. The conclusion identifies a quantitative test on flattening parallelograms and the boundary obstruction on ellipses. No result or proof was modified. The new scalar preprints supply context only. Formal verification remains pending.

Additional source checks for Section I

- Shamai and Bar-David, [Technion record](https://cris.technion.ac.il/en/publications/the-capacity-of-average-and-peak-power-limited-quadrature-gaussia/), 1995 published abstract on independent uniform phase and discrete amplitude. Checked also against the published Dytso et al. discussion below. The abstract suffices for this historical attribution, and no proof depends on it.
- Dytso, Al, Poor and Shamai, [author version v2](https://arxiv.org/pdf/1804.08524v2), §III, Theorem 2 on the threshold for a single sphere. [Journal entry](https://doi.org/10.1109/TIT.2018.2890208).
- Dytso, Yagli, Poor and Shamai, [published IEEE text](https://shamai.net.technion.ac.il/files/2020/05/IT-66-4-20-dyps.pdf), p. 2008, Theorems 1 and 2, on scalar mass points versus shells. Checked also [author version](https://arxiv.org/pdf/1901.03264), §II.
- Firdaus, Barletta and Dytso, [v1](https://arxiv.org/pdf/2612.01667v1), Theorem 3, (167), and Li, [v2](https://arxiv.org/pdf/2612.10235v2), Theorem 1, (17). The statements concern scalar support size and are reported as preprint claims. Their proofs are outside this review.
- Revisited the accepted Dytso, Barletta and Kramer text, Lemma 2, and the published Eisen et al. discussion of Theorem 3 at the links in the source log.

### Round 4 (2026-12-15, GPT-6, independent fresh-context adversarial referee)

**Disposition** — Retain a Full-Paper candidate under `major-update`. Correctness 4/5, originality 5/5, significance 5/5, exposition 4/5. All eight entries remain `NONE`. The passage from the finite boundary test to discreteness in two complex dimensions is the main contribution. There is no effective estimate of the bound.

**Strongest Case for Rejection** — At small radius line analyticity and subharmonicity already suffice. At large radius a calculation on each edge separately would still allow cancellation or loss of uniformity as escape directions change. I checked the use of the largest individual residue as the error scale, including at a multiple zero, the uniform quadratic margin after a competing normal changes sign, and the passage from a moving circle to a fixed index. In a tie, independence forces cancellation at the larger scale. The limiting set only needs the boundary maximum property, which passes by compactness. I found no gap in these steps. Degenerating polygons use local complex zero counts for the limit law, so their proof does not require a common lower bound on atomic weights.

**Scope and editorial changes** — Checked the strict-convexity examples, possible line supports, open mapping at singularities, and the endpoint cases of the binary criterion. The residue identity gives the claimed strict bounds using $3<\pi<22/7$ alone. The introduction now displays the stationary equation, distinguishes its two averaging laws and identifies the unused contacts at equality. The abstract specifies nonemptiness. All cited keys have entries. There is no computational proof input.

**Source checks** — Reopened the published [2019 article](https://www.mdpi.com/1099-4300/21/2/200), Theorem 8, and [2023 article](https://www.mdpi.com/1099-4300/25/8/1180), Theorem 3. Checked the [accepted ISIT manuscript](https://re.public.polimi.it/retrieve/95f8617c-b89c-443c-aca8-92c8fa0c0709/MIMO_2x2.pdf), Lemma 2, Theorem 2 and Lemma 6 (42), the [single-sphere author version](https://arxiv.org/pdf/1804.08524v2), Theorem 2, and the [shell-count author version](https://arxiv.org/pdf/1901.03264), Section II. Rechecked [Firdaus et al. v1](https://arxiv.org/pdf/2612.01667v1), Theorem 3, and [Li v2](https://arxiv.org/pdf/2612.10235v2), (17), as statements only. The historical abstract checks in the earlier rounds remain the basis for the Smith and Shamai–Bar-David attributions.

**Build** — Tectonic compiled the revised draft with no overfull boxes, undefined references or citations, or bookmark errors.

### Exposition Polish Pass (2026-12-15, Senior *IEEE T-IT* Exposition Editor)

- Elevated the **Abstract**, **Section I (Introduction)**, and **Section VIII (Discussion and Open Problems)** to flagship full-paper standards while preserving Sections II--VII, Appendix A, all theorem/lemma/corollary/proposition statements, proofs, constants, and labels unchanged.
- Upgraded `Table~\ref{tab:scope}` into a full-width quantitative prior-art comparison across scalar, rotationally symmetric, general planar, polygonal, and ellipsoidal regimes; articulated the three technical barriers explicitly; added a complete conceptual proof roadmap for the support-hull reduction, edge-adapted contour deformation, uniform pole residues, rescaled boundary maximum principle, degeneration-robust compactness argument, and ellipsoid analysis; and expanded the concluding section into a unified synthesis with four concrete open problems (effective bounds on $N(D,m)$, higher-dimensional polytopes $d\ge 3$, noncircular ellipses/curved planar bodies, and complex/peak-average MIMO extensions).
- Sharpened the `README.md` plain-language summary and verified clean compilation, strict bibliography checks, and date-stamp consistency with zero errors, warnings, undefined references/citations, or overfull hboxes.

## Known Limitations / Fatal Weaknesses

The complex proof has no kernel verification. The uniform bound in terms of diameter and vertex count has no explicit upper estimate. No general assertion for smooth noncircular ellipses, higher-dimensional polytopes or exact capacity is made.

## Concrete Next Steps

1. Optionally compare the final IEEE typeset proceedings and full Smith article if accessible.
2. Supply a faithful problem statement and formalize all entries in the verification map. Check all ambient dimensions, compact support assumptions and constants.
3. Require independent coordinator replay of lake build, leanchecker and standard-axiom audits as well as clean manuscript validation before any status promotion.
