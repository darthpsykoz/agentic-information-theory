---
paper: unrestricted-pairwise-group-testing
editorial_status: major-update
target_venue: "Full-Paper Preprint"
category: source-coding
review_rounds: 4
last_reviewed: 2026-12-15
human_contributors: []
verdict_summary: "The manuscript gives a sharp all-size converse and optimal-query classification in the homogeneous model, with scalar certificates reproduced and formal proofs pending."
next_steps: "Formalize the decision-tree arguments and check kernel replay before validation."
tags: [group-testing, adaptive-testing, zero-error, decision-trees]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

In review for a Full-Paper Preprint. The contribution is an unrestricted converse, including equality cases, over the complete interval on which simultaneous optimality for all population sizes is possible. It answers the homogeneous global question in the cited author restatement. The mean and the nested interval were known.

| IEEE T-IT axis | Pass 1 | Assessment |
|---|---|---|
| Correctness & Rigor | 4/5 | The proof covers arbitrary adaptive intersections, both endpoints and randomization. Only the scalar part is certified. The independent referee reproduced the scalar checks. Formal verification remains outstanding. |
| Originality & Technical Novelty | 5/5 | A conditional-support potential handles arbitrary histories. A harmonic correction and an auxiliary positive-triple state produce exact finite costs. |
| Significance & Scope | 5/5 | The exact global optimum for every population size on the maximal all-size interval addresses a long-standing question. No claim concerns a general solution at lower prevalence. |
| Clarity, Conciseness & Exposition | 4/5 | The three-item comparison motivates the extra state. The mixed tests and the interval calculation are tabulated, with arithmetic in the Appendix. |

The standalone draft uses the IEEE template with the required metadata, an explicit disclosure of pending checks, one abstract paragraph, five cited journal articles and no internal references in the scientific discussion. Tectonic produced the PDF with no overfull boxes, undefined references, citation or bookmark warnings.

**Build check** The command `python3 -B scripts/check_papers.py --compile unrestricted-pairwise-group-testing --strict-bib` passed with 0 errors and 0 warnings across 154 manuscripts. The compiled labels were generated and checked against the verification map.

## Strongest Case for Rejection

A lower bound equal to the linear term of a known pairwise mean would already settle the limiting rate. The finite correction is bounded, so recovering it might seem to warrant only a short note. Moreover the historical existential wording allows a degenerate interval ending at the cutoff, and the lower bound uses several tuned scalar parameters. The strongest evidence for a full paper is the nondegenerate, maximal interval for all population sizes and the necessity of every query restriction on optimal histories. The proof controls arbitrary overlapping continuations and explains interleaving as an exact equality. The three-item comparison makes the lower endpoint sharp even if large populations admit an extension. The second review tested these points and found no contrary result. Hold for formal verification.

## Paper-to-Lean Verification Map

| Stated result | Evidence and scope | Verdict |
|---|---|---|
| Theorem 1 | All homogeneous inputs with $0<p<1$, every finite size, optimal costs, limiting strict entropy gap on $[R,U]$, every optimal query and almost-sure seed reduction. Pending formalization. | NONE |
| Lemma 1 | Arbitrary-history posterior bound for every informative OR test, including the tail argument. Pending formalization. | NONE |
| Lemma 2 | Corrected bound on independent states and strictness for one positive triple except at $R$ with no other items. Pending formalization. | NONE |
| Lemma 3 | `attempts/adaptive-group-testing-linear-regime/code/verify_group_audit.py`, functions `basic`, `pair` with `finite=True`, and `certify`. Only the listed comparisons. | NUMERIC |
| Table I, first three rows and historical discussion | Sobel–Groll, Ungar, Yao–Hwang, Čižikovienė–Skorniakov and Malinovsky–Skorniakov, under the restrictions below. No external optimality result enters the proof. | CITED |

No paired problem module is present. The numerical check supplies no Lean declarations. The draft proceeds under the exception for pending formalization and remains unvalidated.

### Certificate coverage

Run `python3 -B attempts/adaptive-group-testing-linear-regime/code/verify_group_audit.py` from the root with Python 3.10 or later. The relevant output in order is 105, 15, 24, 5, 7 accepted closed boxes. These cover the five rows of Table IV. Neither the quarter checks nor the other pair and triple runs support the numbered statements.

* The first 13 comparisons in `basic` cover $B-tq$, $D$, the penalty caps relative to bases, singleton slope, the three $J$ inequalities, the two $A$ inequalities and the three corner checks. The singleton intercept is checked only for the first four rows. On the last row its sign follows analytically up to $U$.
* The next two signs check $D-B$ and $.07-D$. Eight signs check the slope and value for the four rows of Table II. Six cover sizes 5 through 10 with $W$ added, one covers size 11 with $Q=.72$ and $W$ added, and the geometric decrease thereafter is analytical.
* Four signs are the bounds in (16). Nine check Table III in row order 1, 3, 2, 4 through 9. Thus there are 44 tests in each accepted box of the first four ranges and 43 in the last. The computed $H$ in this function is the paper's $W$. It need not be positive on the rounded extension beyond $U$.
* Checked integer endpoint multiplication, division by positive boxes for signed numerators, powers, monotone endpoint logs, convex deficit range and the geometric remainder through degree 39. Shared subdivision endpoints leave no gaps. The exact equalities and signs at $R,U$ follow symbolically, including the strictness for a nonterminal triple at $R$.

## Primary-Source Literature Verification Log

| Reference | Version and source | Specific comparison |
|---|---|---|
| P. Ungar (1960) | [Wiley bibliographic record](https://onlinelibrary.wiley.com/doi/abs/10.1002/cpa.3160130105), Commun. Pure Appl. Math. 13(1), 49–54. Checked the cutoff via the [Malinovsky–Skorniakov author restatement](https://arxiv.org/html/2506.15797v1) | Section 1.2 of the restatement gives the inclusive threshold $p\ge U$ and the tie at $U$. Background only. |
| Y. C. Yao and F. K. Hwang (1990) | [Publisher abstract](https://www.sciencedirect.com/science/article/pii/037837589090039W) and [DOI metadata](https://doi.org/10.1016/0378-3758(90)90039-W), J. Statist. Plann. Inference 24(2), 167–175. Full original unavailable. | The indexed abstract specifies a necessary and sufficient condition for nested optimality. Checked the interval via Th. 1 of the Malinovsky–Skorniakov author version. The precise global question used here comes from p. 6 of the Čižikovienė–Skorniakov author version. |
| U. Čižikovienė and V. Skorniakov (2024) | [Journal issue abstract, p. 253](https://www.imstat.org/publications/bjps/bjps_38_2/bjps_38_2.pdf#page=12), Braz. J. Probab. Stat. 38(2), 253–265, [author version v1](https://arxiv.org/pdf/2207.10331) | Author version p. 2 BTA1–4, Corollaries 2.1–2.2 at p. 4 including (2.6), and Sec. 3 p. 6. The conjecture as restated asks for some $p_0\in[R,U]$ with global optimality on $[p_0,U]$. The journal abstract uses the open interval for uniqueness. We do not extend uniqueness to either endpoint. The finite mean is independently derived including the initial sizes. |
| Y. Malinovsky and V. Skorniakov (2026) | [Journal metadata](https://doi.org/10.1109/TIT.2025.3647637), IEEE Trans. Inf. Theory 72(2), 1142–1148, [author version v1](https://arxiv.org/html/2506.15797v1) | Sec. 1.2 and Th. 1 restate the nested result. Definition 2, Th. 2 and Comment 1(b) separate the nondecreasing order result on the open interval from homogeneous global optimality. Eq. (2) specializes to the pair recurrence. |

Crossref records checked for titles, authors, issue dates, pages and DOIs. The two modern papers are cited by author-version locators because the complete journal texts were unavailable. Comparing final texts, especially the 1990 wording, remains desirable for attribution. No historical claim requires a specific uninspected theorem number. Additional search screening included the [Chen–Hu–Hwang publisher abstract](https://doi.org/10.1017/S0269964800001807) on sequencing with a test history, which does not supply the all-size pairwise result.

## Round-by-Round Review Log

### Round 1 (2026-12-14, GPT-6 drafting and revision)

* Reviewed the problem, five earlier attempts and their code. This manuscript develops only Claim 1 of `2026-12-14-codex-audit-and-sharpening.md`, including the arbitrary-history argument from `2026-12-12-codex-scheduled.md`. No result about optimality below $R$ or the quarter case is imported.
* Checked existence by support decrease, conditioning on private randomness over a finite input space, fibre preservation, old versus successor penalties, the sign of the entropy tangent and the retention bound. For the triple-plus-fresh query the gain $D+K$ applies only on its negative child. For a positive triple with other items, an exact pair operation always has a positive-probability child excluded by strict induction.
* Recomputed $C_3-P_3=q(1-2q^2)$ and $P_2-2=p-q^2$. At $U$ any fresh singleton is allowed. At $R$ only the last three fresh items can be pooled as a triple. Interleaving disjoint pairs is a genuine tie even in the interior.
* Reproduced the certificate and the two older interval verifiers. Floating tree checks through five items provided sanity checks only. The strict inequality $c>h_2(p)$ comes from $B-tq>0$.
* Searched for “pairwise nested optimal conjecture group testing unrestricted binomial 2026”, “optimal nested group testing algorithms Yao Hwang”, and “non-nested global pairwise group testing lower bound entropy converse”. Found no matching unrestricted all-size result. The known mean, restricted optimality and the separate unequal-probability model are distinguished in Section I.
* Reviewed the typeset text, equation numbering, citations, titles and dates. Used the template acknowledgment with pending verification disclosed. The contributor register contains no opted-in contributor used here.

### Round 2 (2026-12-14, GPT-6 independent adversarial referee)

**Recommendation.** Retain `major-update` for a prospective Full-Paper Preprint. The all-size equivalence survives the review. The absence of a paired statement or a kernel-checked argument prevents validation. The verification map above still applies, with numerical evidence confined to Lemma 3.

| IEEE T-IT axis | Pass 2 | Reason |
|---|---|---|
| Correctness & Rigor | 4/5 | I found no remaining gap in the analytical argument. The two inductive converses and their consequences still need formalization. |
| Originality & Technical Novelty | 5/5 | Measuring support shrinkage conditional on the complement handles overlapping tests. The signed correction and one-triple extension turn this into an exact finite converse. |
| Significance & Scope | 5/5 | The result settles a global homogeneous question on the maximal all-size interval and classifies the ties. |
| Clarity, Conciseness & Exposition | 4/5 | The proof separates general histories from independent blocks. The number of calibrated parameters still makes the scalar part demanding to check. |

**Strongest Case for Rejection.** The conjecture as restated permits the trivial choice $p_0=U$. Announcing its resolution without the quantitative endpoint or claiming the classical pairwise mean as a contribution would be misleading. Nor does a bounded correction by itself improve the limiting rate. What earns the full-paper recommendation is the exclusion of every adaptive overlapping competitor for every finite size down to the sharp lower endpoint, including a complete description of ties. No assertion of uniqueness at the endpoints, general unequal-prior optimality or determination of the lower asymptotic cutoff is warranted.

**Proof audit and revisions.**

* Full support and finitely many inputs allow one common set of good seeds of probability one. A determined test at a reached node costs strictly positive expected time. Both children of a reduced split have smaller support, so induction is finite. Made the fixed-tree context and the interval of the action classification explicit.
* For a missed mark, fixing the complement determines the answer. The negative branch merely omits known zeros from that complement. For a touched pair the three proper fibres are exactly the two two-word supports and the singleton $11$. A forced partner contributes penalty mass $p\beta+\gamma$ after a positive singleton. Clarified the product weights within each fibre and the role of the fixed tested bit. For two singleton marks the sum of old forced probabilities on the three-word support is $2u$. I checked the corner, slope signs, and the bound $q^{k-1}$ on the exceptional complement for the tail. No independence of distinct marks is needed.
* Recomputed the identities for pair creation and resolution, the harmonic expectation for the last pair, and the sign change for a fresh triple. At $R$ the tie requires $X=1$ in the positive-triple branch. Each pair operation in a state with a triple has a positive-probability strict child. At $U$ the vanishing $K$ gives all fresh-singleton ties. The two counterexamples outside the interval follow from $P_2-2=p-q^2$ and $C_3-P_3=q(1-2q^2)$.
* Corrected two imprecisions in the mixed-query proof. In Table III the third entry lower-bounds the budget **including** successor gain, since $aq(D+K)$ is earned only on the negative branch. The first row uses the joint conditional probability $b$ inside one triple. Independence across blocks applies to the next four rows. For larger queries, conditioning first on one distinguished zero and then using upward closure covers multiple hits on a triple. The size-five and tail arguments work even with no marks hit.
* The certificate's exact integer operations use the correct signed endpoint choices and logarithmic remainder. I reran all eight Python files with the audit parameters, plus the earlier inline Python block. The five finite runs reproduced 105, 15, 24, 5 and 7 closed intervals. Separately I transcribed the 44 (last row 43) inequalities using 28-digit mpmath 1.4.1 interval arithmetic, rational midpoint bisection, direct interval logarithms and $W=(q^2-p)/(1+q)$. All passed on 1555, 161, 244, 8 and 8 boxes. This was a referee cross-check only. The reproducible proof is the integer certificate in the map.
* As an additional check, I independently minimized the unnormalized cost on supports of binary words for $n=1,\ldots,5$ at $R,1/3,U$. For each non-singleton support, add its total prior weight to the minimum sum of child costs over all informative masks on varying bits. I compared every minimizing action reachable through optimal choices with the theorem, using exact arithmetic in the corresponding quadratic field. The sets agreed, including the final triple at $R$ and the extra singleton at $U$. This finite check supplies no all-size implication.
* I rechecked the four bibliographic records through Crossref and the source locators in the log, including the Yao–Hwang indexed abstract, the published Brazilian journal abstract and both author versions. In particular Čižikovienė–Skorniakov p. 6 specifies the closed existential interval and Malinovsky–Skorniakov §1.2 credits Yao–Hwang with the mean. Revised the attribution and made explicit the distinction between a single cutoff tie and the strongest interval. The complete 1990 text and Ungar proof were unavailable, so I relied on the stated restatements. Searches for “unrestricted global optimality algorithm pairwise group testing 2026 Yao Hwang” and the exact titles yielded no matching unrestricted converse.
* Updated the independent-review disclosures. Tectonic and the strict bibliography compilation check passed after revision, with 13 PDF pages, zero overfull boxes, no unresolved references or bookmark warnings, and four cited articles. I checked the printed references, numbering, disclosure and date. The site and kernel gates remain with the coordinator.

### Round 3 (2026-12-15, GPT-6 editorial revision)

- Revised the abstract, opening and conclusion to separate all-size optimality from optimality of a limiting rate, and interleaving from overlap. The opening example illustrates the conditional support calculation. Kept the exact historical qualifiers for the conjecture and the open interval in the unequal-risk comparison.
- Checked the binomial model and objective against the [publisher abstract of Sobel and Groll (1959)](https://doi.org/10.1002/j.1538-7305.1959.tb03914.x), Bell Syst. Tech. J. 38(5), 1179–1252. Added this citation for the model only. Rechecked the [Yao–Hwang publisher abstract](https://www.sciencedirect.com/science/article/pii/037837589090039W) for the restricted result, [Čižikovienė–Skorniakov v1](https://arxiv.org/pdf/2207.10331v1) pp. 4 and 6 for Cor. 2.1 and the conjecture, and [Malinovsky–Skorniakov v1](https://arxiv.org/html/2506.15797v1) §1.2, Thms. 1–2 and Comment 1(b) for the cutoff, interval, original mean attribution and ordering. Full 1990 and 1960 texts remain unchecked.
- Checked the later `2026-12-14-codex-scheduled.md` follow-up in `attempts/adaptive-group-testing-linear-regime/`. Its claims concern asymptotic comparisons at smaller prevalences and budget/error conversion. None enter the present all-size result or its verification map. The question about limiting optimality asks for the exact boundary only. Retain `major-update` and the existing numerical scope of Lemma 3.

### Round 4 (2026-12-15, GPT-6 independent fresh-context adversarial review)

- Traced the support argument through forced partners, mixed queries, tests disjoint from marked coordinates and the exceptional complement in the large-pool estimate. The fibre is fixed only after specifying the complement. Its probability of being proper is preserved in expectation. In the correction, $u-q(1-u)=0$ is essential when resolving the last pair. At $R$ the positive triple can meet its bound only with no other unresolved items. At $U$ a fresh singleton is allowed regardless of the other blocks. Almost-sure seed reduction uses finite full support. No extra optimal actions emerged.
- Read the integer certificate and reran the command in the verification map, reproducing 105, 15, 24, 5 and 7 accepted intervals. Checked the sign-sensitive division, logarithmic tail, endpoint treatment and all nine mixed-query comparisons. Lemma 3 remains the only NUMERIC row. No internal references or uncited bibliography entries found.
- Rechecked the [1959 publisher abstract](https://onlinelibrary.wiley.com/doi/abs/10.1002/j.1538-7305.1959.tb03914.x), Čižikovienė–Skorniakov v1 pp. 4 and 6, and Malinovsky–Skorniakov v1 §1.2, Theorems 1–2 and Comment 1(b), at the links above. Used these restatements for Ungar and Yao–Hwang. Distinguished the final-triple hypothesis in the abstract and explained the finite-size gap left by the first converse. The introduction ties the overlapping-pool example to the proof without implying that the known mean itself is new.
- **Strongest Case for Rejection.** A known nested optimum and a numerical certificate for tuned scalar parameters could suggest an improvement confined to a recurrence. The argument instead bounds all reachable posteriors of unrestricted trees and determines the exact equality cases. This supports the Full-Paper Preprint target. Correctness 4/5 pending Lean, novelty 5/5, significance 5/5, exposition 4/5. Retain major-update.

### Exposition Polish Pass (2026-12-15)

- Elevated the Abstract, Section I (Introduction), and Section V (Conclusion and Open Problems) to full *IEEE T-IT* exposition standards while keeping Sections II--IV, the Appendix, `references.bib`, and all theorem/lemma/equation/table/citation labels (`labels.json`) 100% intact.
- Expanded Section I with structured four-point quantitative prior-art positioning, a full-width comparative Table~I (`tabularx`), an explicit conceptual proof roadmap (complement-invariant conditional-support potential, oscillating finite-state correction with auxiliary triple state, and certified interval arithmetic), a dedicated Main Contributions summary, and an Organization paragraph.
- Expanded Section V with a unified structural synthesis and four concrete open problems strictly aligned with Theorem~1 and Lemmas~1--3 (lower asymptotic cutoff below~$R$, heterogeneous unrestricted priors, optimal continuations after overlapping prefixes, and analytic scalar calibration / lower-prevalence regimes).

## Known Limitations

The theorem concerns a product prior with a common defect probability and exact recovery. It does not characterize optimal continuations for every possible posterior, solve the unequal-prior problem or locate the lower cutoff for asymptotic optimality. The interval calculation proves only Lemma 3.

## Concrete Next Steps

1. Formalize the nonnumeric results, including the randomized scope, and connect all scalar hypotheses to certified evidence. Verify each backing module by build, kernel replay and standard-axiom audit.
2. Keep the draft in revision until the coordinator independently verifies all gates.
