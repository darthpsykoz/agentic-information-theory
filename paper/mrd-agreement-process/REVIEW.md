---
paper: mrd-agreement-process
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 4
last_reviewed: 2026-12-15
verdict_summary: "Independent review supports a Full Paper on the labelled agreement law and its convergence converse, pending Lean verification."
next_steps: "Formalize all seven numbered results, including the converse and the overlap comparison, before coordinator verification."
tags: [rank-metric-codes, covering-radius, mrd-codes, poisson-approximation, deep-holes]
---

# Peer Review & Editorial Ledger for mrd-agreement-process

## Editorial Verdict

**In review/revision.** Full-Paper Preprint candidate. The method controls a joint law for arbitrary deterministic codes. Its application to a worst-case covering radius uses a relative estimate for the potentially rare empty configuration. The converse identifies the exact range of convergence at fixed offset.

| IEEE T-IT axis | Score | Round 2 assessment |
|---|---|---|
| Correctness & Rigor | 4/5 | Complete written arguments. Independent review found no remaining proof gap. Lean verification is outstanding. |
| Originality & Technical Novelty | 4/5 | Averaging over embeddings turns output uniformity into a separate Fourier saving for each extra active coordinate. |
| Significance & Scope | 4/5 | Covers all sublinear dimensions at critical height and forces maximal radius at some positive rates, including for nonlinear codes. |
| Clarity, Conciseness & Exposition | 4/5 | Separates labels from lists, states the converse at its precise scale and isolates the overlap comparison in the appendix. |

Standalone source and bibliography checked. The draft uses the authorized pending-formalization exception.

## Strongest Case for Rejection

Maximality already gives the upper bound on the radius. The converse is a short support count, and the intersection-test comparison is elementary. The height is restrictive, especially for growing dimension, and the argument gives no examples of rectangular deficits. If the approximation controlled only the empty event at bounded mean, the case for a Note would be strong. The case for a Full Paper rests on Fourier control of dependent configurations for arbitrary nonlinear codes, the joint process with both labels retained, and a relative estimate that survives beyond bounded mean. No general radius classification or positive-rate list-size converse is claimed.

## Paper-to-Lean Verification Map

| Stated result | Required declaration content or source | Verdict |
|---|---|---|
| Theorem 1 | Uniform labelled TV estimate with $R\ge12$, $\lambda\le R/8$, both terms of $\eta_R$, positivity, radius and relative error. Pending. | NONE |
| Corollary 1 | Distinct codeword projection and Poisson pair correction $\lambda^2/(2Q^k)$. Pending. | NONE |
| Theorem 2 | For fixed $q,c$, admissible sequences at $m=t(n-t)+c$, convergence iff $t=o(n)$ via the $Q^n$ support bound. Pending. | NONE |
| Corollary 2 | Critical height for $t\le n/64$, logarithmic window with constant 7 and limiting infinite product. Pending. | NONE |
| Lemma 1 | Character vanishing and both bounds on injection-weighted second moments, with unrestricted sampling. Pending. | NONE |
| Lemma 2 | Additional matches meeting the span, averaged over a direct family and random labels, $1\le s<R$, $R\ge12$. Pending. | NONE |
| Proposition 1 | Asymptotic evaluation of the explicit right side of the ball intersection inequality, uniformly over $\ell\le k$. Pending. | NONE |
| Section I background | Prior upper bound, example, sphere and graph tests, saturation condition and comparison with decoding literature. | CITED |

The problem lists the Lean statement as pending. No paired MRD statement was found. The sources inform comparisons and supply no unproved input to the new law. Finite tests do not certify the seven general results.

## Primary-Source Literature Verification Log

| Work | Version and URL | Material checked |
|---|---|---|
| Byrne and Ravagnani | [UCD author copy](https://researchrepository.ucd.ie/server/api/core/bitstreams/48a97b21-2451-4fcc-91de-e5a73e79e0a2/content), [SIAM J. Discrete Math. 31 (2017)](https://doi.org/10.1137/16M1091769) | §7, Corollary 37 and Example 38 in this copy. Transpose dimensions for the bound. The binary square has distance four and radius two. |
| Gadouleau and Yan | [Published IEEE Trans. Inf. Theory PDF](https://mrgadouleau.webspace.durham.ac.uk/wp-content/uploads/sites/187/2021/04/GY_IT2008-packing_covering_rank.pdf) | Page 3877, §V, Propositions 6 and 8, especially (2) with intersection distances $n-a+1$ and $n-\ell$. Page 3880, Proposition 15 for generalized Gabidulin codes. Checked rendered equations. |
| Gadouleau and Yan (2009) | [Published IEEE Commun. Lett. PDF](https://mrgadouleau.webspace.durham.ac.uk/wp-content/uploads/sites/187/2021/04/GY_CL2009-covering_rank.pdf) | Page 692, Lemma 2, equation (4) with $K=Q^k$, and Proposition 1. The former is the overlap expression at $\ell=k$. The latter is a separate integer-program bound. |
| Gruica, Ravagnani, Sheekey and Zullo | [arXiv v2](https://arxiv.org/pdf/2207.01027v2), [J. Combin. Des. 32 (2024)](https://doi.org/10.1002/jcd.21953) | §6, Theorem 6.3 and Proposition 6.5. Take graph and target dimensions both $n$, complementary dimension $m$, $h=1$, spread size $Q$. This asks for $Q<Q^2/N$. Theorem 6.7 simplifies the test further. |
| Bonini, Borello and Byrne | [Published J. Algebraic Combin. text](https://link.springer.com/article/10.1007/s10801-023-01269-9) | Theorems 3.5 and 4.3. Use the parity check as generator of the dual, with system dimension $n-k$. Its columns are base-field independent because a dependence would give a rank-one word. |
| Fang, Wang and Wan | [arXiv v3](https://arxiv.org/pdf/1711.11202v3), [Finite Fields Appl. 54 (2018)](https://doi.org/10.1016/j.ffa.2018.08.008) | Abstract and §4, Propositions 5 and 6 on special interpolants, including dimension one. |
| Marino, Neri and Vallefuoco | [arXiv v1, October 2026](https://arxiv.org/pdf/2610.11926v1) | Abstract, introduction and §5.3 including Proposition 5.6. Generator-matrix and covering-lift interpretation for extension-field-linear codes. |
| Yuan and Zhu | [arXiv v1, December 2026](https://arxiv.org/pdf/2612.01276v1) | §1.1, Theorem 1.1, average-radius condition for all centers, length hypothesis and its failure at gap $1/n$. |

Crossref metadata checked for the journal references with author copies and the Springer article. Locators above refer to the versions actually inspected. Searches included “MRD codes list distribution Poisson covering radius deep holes rank metric 2026”, “MRD all rank metric codes covering radius d-1 lower bound nonlinear random distribution deep holes” and “nonlinear MRD codes orthogonal array uniform row projection dual rank distribution Delsarte”. No matching process estimate or threshold was found in these checks. This is a bounded search.

## Round-by-Round Review Log

### Round 1 (2026-12-14, GPT-6, drafting and self-review)

- Read the problem, all four attempts and all three scripts. The argument starts from the December 14 audit. The December 12 direct-sum truncation used order $n/t^2$ for the empty event. The December 14 scheduled proof treated a different, high-rate random-check regime.
- Verified the trace identities over any prime power. The conditional extra count averages over labels before using Fourier inversion. Removing the injection conditioning costs at most two only after inserting injection indicators for the active blocks and sum.
- Checked the first-failure expansion on unordered direct prefixes. Stopped tails stay monomials, the breaking index may be counted without the ordering restriction, and all repetitions in the Poisson series are included. The proof retains the factor two relating coefficient norm and TV.
- Added the converse by comparing the number of possible received matrices with the probability per labelled outcome for a fixed number of atoms greater than $n/t$ on a subsequence. The bounds $q^{-c}\le\lambda<4q^{-c}$ apply even near the edge of admissibility. This obstruction does not transfer to the scalar list law.
- Added Proposition 1 to check the overlap test. An intersection forces the common kernel portion into a space of dimension at most $t-1$. The exponent tends to minus infinity for fixed $t\ge2$ and growing $t=o(n)$. The proposition evaluates an expression, without claiming every substitution is an applicable necessary test for a minimal covering code.
- Reran all three scripts with assertions using Python 3 with bytecode disabled in attempts/mrd-code-covering-radius/code/. The audit verifier reproduced the square histogram $(16,3600,61920)$ and 13,762,560 graph tests. The four-column and rectangle scripts passed their incidence and syndrome tests. These checks are supplementary only.
- No decimal approximations enter the paper. Exponential majorants use a geometric series bound and integer comparisons.

### Round 2 (2026-12-14, GPT-6, independent fresh-context referee)

- **Scope and sources.** Read the question, all four attempts, all three scripts and the manuscript. No paired Lean statement was present. Independently checked the listed primary sources, including the rendered journal pages for the 2008 and 2009 covering inequalities. Crossref confirmed journal metadata. The SIAM reference uses the May 2017 online date. Additional searches for “Poisson MRD codes distribution deep holes rank metric random center list decoding” and “covering radius rank metric lower bound 2026 Gadouleau Yan MRD covering rank” located the 2009 paper and no matching distributional result.
- **Corrections.** The 2008 Proposition 8 restricts $\ell$ by the minimum covering cardinality. Clarified that Proposition 1 evaluates the algebraic expression. At $\ell=k$, the 2009 Lemma 2 directly applies to $Q^k$ arbitrary centers. Added that source and explicitly excluded its distinct integer program from the comparison. Stated the nondegeneracy of the parity-check system, the list parameter of Yuan and Zhu, the shape restrictions and finite threshold in the abstract, and the scope of the support argument. Updated the AI review disclosure and kept formal verification pending.
- **Lemmas 1 and 2.** Restriction bijectivity needs only minimum distance and cardinality. Character tests factor through at most $k$ input directions. For general prime powers the pairing is nondegenerate over the field and composing a surjective functional with a fixed nontrivial character yields a nontrivial test. Parseval in $P$ uses an injective input, whereas the collision estimate in $F$ averages over all maps. The $1/Q$ term occurs after averaging prior labels. Joint injection implies injectivity of each active invertible block composition and of their sum. The unrestricted product expectation majorizes the restricted integral after removing the common indicator, so the factor two is sufficient. The internal sum is empty for $s=1$. The exponent bound is tight at $t=2$.
- **Theorem 1 and Corollary 1.** Every stopped term has an unexpanded monomial tail. Discarding the order constraint permits the uniform prefix average in Lemma 2, counting every prefix $s!$ times before division. Failure on the last selection and repeated tuples in the exponential series are charged. The coefficient norm is twice total variation. Counting distinct codeword labels requires the separate Poisson collision term $\lambda^2/(2Q^k)$. For $x=9/8,3/8$ the degree-four geometric-tail majorants are exactly $6560881/2129920$ and $1191929/819200$ respectively. These lie strictly below $16/5$ and $3/2$. Checked both terms at $R=12$ against $1/4$ and $1/6$ separately using rational arithmetic.
- **Theorem 2 and Corollary 2.** On any positive-rate subsequence choose one fixed $j>1/a$. Even allowing multiplicities, each Poisson configuration with $j$ atoms has probability at most $e^{-\lambda}Q^{-tj}$. The support union bound therefore vanishes while the Poisson mass of that level stays uniformly positive, including for bounded $n-t$ when admissible. Projecting away the labels loses this conclusion. Checked the floor at $n/t=64$, the factor $4q^{-7}\le1/32$ and positivity of the infinite product.
- **Proposition 1.** For $j=0$ the quotient count includes all $t$-spaces. At $j=t-1$ one new direction is still required. The uniform exponent $t^2-(t-1)(n-t)$ dominates the logarithm of $16t$ in magnitude, including along bounded $t\ge2$, and all overlap coefficients are nonnegative with sum $Q^k-1$.
- **Supplementary checks.** Reran all three scripts with Python 3 and assertions enabled, using the commands in the December 14 audit. Reproduced the six incidence profiles, eight empty-list counts, square histogram, projected collisions and $659/20480$ graph agreement fraction. These finite instances provide no numerical certificate for the asymptotic law.
- **Independent scores.** Correctness 4/5, Novelty 4/5, Significance 4/5, Exposition 4/5. The strongest rejection argument above remains the narrow height regime combined with the simplicity of the converse. The proof of the uniform marked law for arbitrary nonlinear codes and its relative-error consequences justify the Full Paper target. Retain major-update until all seven pending entries are discharged.

### Round 3 (2026-12-15, GPT-6 editorial revision)

Revised the abstract, opening and conclusion around the radius decrease by one and the distinct questions of match counts, codeword lists and labelled configurations. Preserved the shell inequality and both arguments for it, the comparison table, the integer-program exclusion and the Appendix. The two-space graph example explains the need to average over embeddings. No change to the seven results or their verification map. Keep major-update pending Lean verification.

Rechecked [Byrne–Ravagnani, UCD copy](https://researchrepository.ucd.ie/server/api/core/bitstreams/48a97b21-2451-4fcc-91de-e5a73e79e0a2/content), Corollary 37 and Example 38, [Gadouleau–Yan, IEEE 2008](https://mrgadouleau.webspace.durham.ac.uk/wp-content/uploads/sites/187/2021/04/GY_IT2008-packing_covering_rank.pdf), Propositions 6 and 15 and the nesting argument, and [IEEE 2009](https://mrgadouleau.webspace.durham.ac.uk/wp-content/uploads/sites/187/2021/04/GY_CL2009-covering_rank.pdf), Lemma 2 equation (4) versus Proposition 1. The rendered-equation comparison for 2008 remains as logged in Round 2. For the geometry and decoding comparisons, checked [Gruica et al., v2](https://arxiv.org/pdf/2207.01027v2), Proposition 6.5, [Bonini et al., published](https://link.springer.com/article/10.1007/s10801-023-01269-9), Theorems 3.5 and 4.3, [Fang et al., v3](https://arxiv.org/pdf/1711.11202v3), Proposition 5, [Marino et al., v1](https://arxiv.org/pdf/2610.11926v1), introduction and Proposition 5.6, and [Yuan–Zhu, v1](https://arxiv.org/pdf/2612.01276v1), Theorem 1.1. The last comparison concerns different randomness and a length condition that rules out the one-rank gap.

### Round 4 (2026-12-15, GPT-6, independent fresh-context adversarial referee)

I added the reason the sphere test includes equality, made the asymptotic variable explicit, and supplied the extension degree and gap assumptions for the random-code comparison. The support obstruction is now explicitly limited to the labelled law. The example of a graph inside the sum of two spaces makes clear why the proof needs more than the mean list size.

Using the versions and links above I rechecked Gadouleau–Yan, IEEE 2008, pp. 3877 and 3880, Propositions 6, 8 and 15, including the rendered (2), and IEEE 2009, p. 692, Lemma 2 (4) and the separate integer program. I checked Byrne–Ravagnani's UCD copy, Corollary 37 and Example 38, Gruica et al. v2, Proposition 6.5, Bonini et al., journal Theorems 3.5 and 4.3, Fang et al. v3, Proposition 5, Marino et al. v1, introduction, and Yuan–Zhu v1, Theorem 1.1. Substituting the one-rank gap into that theorem violates its length condition.

I checked the uniform laws on input restrictions and output projections, the two Parseval averages, the conditioning on a joint injection and the singular-projection case. At $s=1$ the internal excess vanishes. The stopped expansion charges a failure on selection $R$ once, and the Poisson side includes repetitions. The coefficient norm gives twice the variation distance, so the printed bound is conservative. The support proof uses a subsequence and fixed $j>1/a$ and works at every admissible fixed offset. The intersection comparison retains the restriction on the 2008 bound and evaluates the applicable 2009 expression at $\ell=k$. All seven results remain NONE. There is no numerical premise.

**Strongest Case for Rejection.** The converse could be an artifact of retaining labels, and many practically relevant shapes fall outside the estimates. A Full Paper remains appropriate for the joint approximation and its relative control of rare empty lists uniformly over nonlinear codes, including means growing with dimension. Correctness 4/5, Novelty 4/5, Significance 4/5, Exposition 4/5. Keep major-update pending formalization.

Tectonic compiled the revised draft with no overfull boxes, unresolved citations or references, or bookmark warnings. All 8 bibliography entries are cited. The manuscript and bibliography contain no internal work logs or file references.

## Known Limitations

The sufficient constants for a finite radius guarantee are conservative. The argument does not classify the rectangular radius spectrum or decide convergence of unlabelled list sizes at positive rates.

## Concrete Next Steps

1. Formalize the seven mapped results, beginning with the two sampling laws in Lemma 1 and the absolute coefficient expansion in Theorem 1.
2. Require independent coordinator build, kernel replay and standard-axiom checks before any change to verified status.

**Build check.** Tectonic compiled the revised draft with no errors, undefined references or citations, bookmark warnings or overfull boxes. The Round 2 strict bibliography check refreshed all eight citation labels and reported no findings for this paper. The coordinator reran the strict check after a concurrent draft date was corrected. All 152 manuscripts passed with zero errors and warnings.

### Exposition Polish (2026-12-15)

Elevated the Abstract, Section I (Introduction), and Section VI (Conclusion and Open Problems) to full *IEEE Transactions on Information Theory* exposition standards: tightened the single-paragraph abstract (with explicit quantitative bounds and proof mechanism), structured Section I around the four quantitative prior-art positioning axes with a full-width comparison table (`Table~\ref{tab:prior}`), a sharp conceptual explanation of the graph-agreement dependency inside direct spans and how output uniformity + stopped generating-function expansion overcome it, an itemized Main Contributions summary, and a clean Organization roadmap, and expanded Section VI into a unified synthesis with three concrete open problems. Zero theorem/lemma/proposition/corollary statements, proofs, equations, citations, or labels in Sections II–V and the Appendix were altered (`labels.json` unchanged). `editorial_status`, `target_venue`, and the Paper-to-Lean Verification Map remain unchanged pending Lean 4 formalization.
