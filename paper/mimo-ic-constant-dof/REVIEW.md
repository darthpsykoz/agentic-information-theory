---
paper: mimo-ic-constant-dof
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: network-info-theory
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Pass-0/1 draft. Determines the a.e. sum DoF of the constant-coefficient K-user MxN MIMO interference channel for all (K, M, N) as K d, where d is the crossing point of x + f(x) = N and f is the lower convex envelope of the attainable alignment dimension pairs. Corollaries: the decomposition value MN/(M+N) is optimal whenever M/N + N/M <= K - 1 (the whole Wang-Sun-Jafar Regime 2, all K), and certified new values. The drafting agent re-derived every step and found no mathematical gap. Held at major-update: no Lean formalization yet, the Pass-2 fresh-context referee is pending, and some background sources were inspected only in preprint or abstract form."
next_steps: "1) Fresh-context adversarial referee pass (Pass 2) on main.tex. Focus on Lemma 4 (conditional application of AJN), Proposition 2 (parameter choice and the dimension bookkeeping), and Lemmas 6-7. 2) Lean work queue, combinatorial core first: Lemma 2 (lattice and hull flag), Lemma 3, the greedy-filling step of the converse, Proposition 1, Corollaries 1-2, and Proposition 3(2). Then Lemma 1 and Proposition 3(1), which need projective elimination and Sard. The analytic parts (Lemmas 4-7, Proposition 2, Lemma 10) are long-term. 3) Inspect the journal versions of Jafar-Fakhereddin (2007) and Wang-Sun-Jafar (2016) and confirm the theorem and lemma numbers cited from arXiv v1 of WSJ (Lemma 4, Def. 1, Thm. 2, Sec. 7.2). 4) Optionally extend Corollary 4 beyond M <= 6 with a faster exact rank routine."
tags: [mimo-interference-channel, degrees-of-freedom, interference-alignment, constant-channels, brascamp-lieb, entropy-power-inequality, self-similar-measures, information-dimension, network-information-theory]
---

# Peer Review & Editorial Ledger: `mimo-ic-constant-dof`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`). The project decided to draft before formalizing, so the paper was drafted despite the §1.6 Lean gate. It stays here until the Lean work queue below is done and a Pass-2 referee has signed off.
- **Preprint category:** `Full-Paper Preprint` (provisional). Justification by contribution depth:
  - It resolves, for almost every channel, an open problem posed in the 2008 interference-alignment literature: the constant-channel DoF of the K-user MxN MIMO interference channel, for all (K, M, N).
  - It introduces a converse technique that is new for DoF problems: the Anantharam-Jog-Nair (AJN) Brascamp-Lieb/EPI inequality, applied once per edge of a convex envelope. The envelope's lattice structure supplies the AJN dimension condition.
  - It gives a single-letter achievability that realizes fractional hull points without spatial or symbol extensions. Nested zero-forcing is combined with self-similar inputs whose digits lie in a Q-span of monomials of the actual quotient gains. The dimensions are computed with Hochman's theorem and Feng-Hu exact dimensionality.
  - Corollary 1 settles the Wang-Sun-Jafar conjecture in all of Regime 2, for every K.
- **4-Axis self-scores (drafting agent; the Pass-2 referee must redo them):**
  - **Correctness & Rigor:** `4/5`. Every step was re-derived (see Round 1) and no gap was found. It cannot be `5/5` until the Lean gate is met. One standard coding step (Lemma 9, TIN) is cited with a sketch in Appendix C.
  - **Originality & Technical Novelty:** `5/5`. As far as the searches found, this is the first DoF converse based on a Brascamp-Lieb-type inequality and the first general-K formula. The ingredients (rational alignment, Hochman, information dimension) are known; their combination with nested hull configurations is new.
  - **Significance & Scope:** `5/5`. It gives a complete a.e. characterization for all (K, M, N) and a closed form in all of Regime 2.
  - **Clarity, Conciseness & Exposition:** `4/5`. The paper is 27 pages. It has a roadmap and the appendices hold routine mechanics, but Section V is dense.
- **Standalone compliance:** no repository, catalog, Lean-identifier or agent-log leakage in `main.tex` or `references.bib`. This was checked by `check_papers.py` (see the build check).
- **Build check:** `python3 scripts/check_papers.py --compile mimo-ic-constant-dof`. Result: see Round 1.

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **"A formula that is a computation, not a closed form."** A strict AE could say that d is defined through an envelope that is not given explicitly, so the theorem only reformulates the problem.
   - *Response.* The reformulation is to a finite, polynomial-time, certifiable linear-algebra problem (Proposition 3). That is the same status as many accepted capacity results, and the WGJ 3-user value itself comes from an algorithmic chain analysis.
   - It yields a closed form in all of Regime 2 (Corollary 1) and for K = 2.
   - It also yields new exact values in the window that was open for K = 4 (Table II).
   - The objection lowers Significance from 5 to at most 4. It is not fatal.
2. **Heavy black boxes.** Correctness depends on applying three deep theorems within their hypotheses.
   - *AJN.* Lemma 4 applies AJN to conditional laws. Its class (Def. 5 of arXiv v2) requires densities with ∫f log(1+f) < ∞, finite second moments and independence. These are supplied by the white Gaussian smoothing and the per-user structure of the conditioning (repair R1 of the second informal referee).
   - *Hochman.* The specialization needs Thm. 1.8's non-degeneracy condition. It holds because the digits are distinct and the series Δ_{i,j}(t) is a nonzero power series.
   - *Feng-Hu.* Thm. 2.8 needs an m-conformal C^1 IFS. Homotheties with a Bernoulli measure qualify.
   - Each of these was checked against the arXiv text (see the source log). A referee who doubts any one of them should find a precise hypothesis failure. None was found.
3. **Achievability is existential.** The self-similar parameter ρ is chosen off a Lebesgue-null exceptional set, and the null set of direct links depends on the cross links. This is standard for a.e. DoF results (as in Ghasemi-Motahari-Khandani, Wu-Shamai-Verdú and Stotz-Bölcskei) and is handled rigorously by Lemma 10 and Tonelli. It is a limitation, not an error.
4. **Novelty overlap.** Brascamp-Lieb-type inequalities might have been used in a DoF converse before.
   - The second informal referee's arXiv API query for abstracts containing both "Brascamp-Lieb" and "degrees of freedom" returned 0 results.
   - The drafting agent's web search for 2024-2026 general-K constant-channel characterizations found only the 2008-2016 literature.
   - No priority claim is made beyond "not found".
5. **Scope.** Fading and the exceptional null set are not covered. The paper states this. It does not weaken the claimed theorem.

Verdict of the drafting agent: none of these is fatal. Item 1 bears on the Significance score only.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

There is no Lean backing yet, and there is no frozen catalog statement for this problem. Verdicts: `CITED` means a published result used as a black box (exempt from local formalization per §1.6). `NUMERIC` means a finite computation certified in exact integer/rational arithmetic. `NONE` means the paper's own result, not yet formalized; these rows are the Lean work queue.

| Stated result in `main.tex` | Backing / evidence | Verdict |
|---|---|---|
| Proposition 1 (elementary properties of f and d; MN/(M+N) <= d <= min(M,N)) | — | `NONE` |
| Theorem 1 (main: converse for H_c outside a proper algebraic set; a.e. achievability) | assembled from Lemmas 1-10, Props. 2-3, Thms. A-C | `NONE` |
| Corollary 1 (Regime 2: d = MN/(M+N) when M/N+N/M <= K-1) | uses Prop. 3(2) | `NONE` (high-priority Lean target: elementary) |
| Corollary 2 (K = 2 recovers Jafar-Fakhereddin) | — | `NONE` |
| Corollary 3 (K = 3, 1 <= M,N <= 10: WGJ value a.e. without spatial extension) | `paper/mimo-ic-constant-dof/code/certify_hull.py --k3 10` (exact integer arithmetic; certified attainability mod 2^61-1); outer bound WGJ Lemma 1 | `NUMERIC` + `CITED` (+ Thm. 1, `NONE`) |
| Corollary 4 (K = 4, 5, M <= 6, M < N, Regime 1: WSJ d* a.e. without spatial extension) | `paper/mimo-ic-constant-dof/code/certify_hull.py --r1 6` (62 cases with M < N <= KM: 0 mismatches; N >= KM is handled analytically in the proof); outer bound WSJ Lemma 4 | `NUMERIC` + `CITED` (+ Thm. 1, `NONE`) |
| Table II (13 certified values) | `certify_hull.py` (default mode: 12 rows; `--large`: (4,19,50), (4,13,34), (5,4,15)). Two-sided: lower bound from certified attainable pairs, upper bound from the dimension count; all rows certified exactly | `NUMERIC` (+ Prop. 3, `NONE`) |
| Lemma 1 (generic feasibility; exceptional set Z) | uses closedness of projections from projective varieties (Shafarevich, Ch. I §5.2) | `NONE` |
| Lemma 2 (lattice, modular functional, nested hull flag) | — | `NONE` (high-priority Lean target: pure linear algebra/combinatorics) |
| Lemma 3 (product-subspace inequality, complex and real) | — | `NONE` (high priority) |
| Theorem A (AJN, Defs. 2-8 and Thms. 3-4) | arXiv:1901.06619v2; IEEE TIT 68(12), 2022 | `CITED` |
| Lemma 4 (layered entropy inequality) | applies Thm. A | `NONE` |
| Lemma 5 (quantization), proof in App. A | — | `NONE` |
| Lemma 6 (restricted projections), proof in App. B | — | `NONE` |
| Lemma 7 (exact dimension bounds information dimension), proof in App. B | — | `NONE` |
| Theorem B (Hochman Thms. 1.7-1.8, specialized) | arXiv:1212.1873v6; Ann. Math. 180 (2014). The specialization (verifying the non-degeneracy condition) is written out in the text | `CITED` (specialization `NONE`) |
| Theorem C (Feng-Hu Thm. 2.8 and Def. 2.9, specialized to homotheties) | arXiv:1002.2036v1; CPAM 62 (2009) | `CITED` |
| Lemma 8 (digit counting) | — | `NONE` |
| Lemma 9 (TIN inner bound with bounded inputs) | El Gamal-Kim Chs. 3 and 6; sketch in App. C | `CITED` |
| Proposition 2 (achievability for fixed generic cross links) | — | `NONE` |
| Lemma 10 (Borel measurability of C_Σ and DoF), proof in App. D | — | `NONE` |
| Proposition 3 (Jacobian criterion; dimension count; mod-p certificate) | — | `NONE` |
| Remark 1 ((3,7,10) not reachable by time-shared single-shot linear schemes), Remark 2 (reciprocity, scale invariance observed) | labelled in the text as not formally verified | `COMPLIANT` |

**Counts.**

| Verdict | Number | Items |
|---|---|---|
| `NONE` | 15 | Theorem 1; Propositions 1-3; Corollaries 1-2; Lemmas 1-8 and 10 (the Lean work queue). Also the specialization step of Theorem B and the logical assembly in Corollaries 3-4 |
| `CITED` | 4 | Theorems A (AJN), B (Hochman), C (Feng-Hu); Lemma 9 (TIN). Corollaries 3-4 additionally cite the WGJ / WSJ outer bounds |
| `NUMERIC` | 3 | Table II; the certified lower bounds in Corollary 3 and Corollary 4 |

**On the arithmetic in `certify_hull.py`.** All arithmetic is exact: Python integers modulo the Mersenne prime 2^61 - 1, and `fractions.Fraction` for the hull and d. A full-rank verdict mod p proves full rank over Q (Prop. 3(3)), so attainability verdicts are proofs. Upper bounds use only the dimension count (Prop. 3(2)), which is rigorous. A failure to certify a point is never used as evidence of non-attainability. The random integer points come from a seeded generator, so runs are reproducible.

Reproduction:

```
cd paper/mimo-ic-constant-dof/code
python3 certify_hull.py           # Table II, 12 rows (a few minutes)
python3 certify_hull.py --large   # Table II rows (4,19,50), (4,13,34), (5,4,15) (~20 s)
python3 certify_hull.py --k3 10   # Corollary 3: 100 cases, 0 mismatches vs WGJ
python3 certify_hull.py --r1 6    # Corollary 4
```

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / file | What was checked |
|---|---|---|---|
| Anantharam, Jog, Nair (2022) | arXiv:1901.06619v2 (26 Sep 2021), full text via pdftotext. Journal version (IEEE TIT 68(12):7665-7684) not read; metadata via Crossref | https://arxiv.org/abs/1901.06619v2 | Def. 1 (eq. (7)), Defs. 2-8 (BL datum with surjective A_j, EPI datum with r_i > 0, class P(r): (7), independence, zero mean, finite second moment), Thm. 3 (M = M_g), Thm. 4 (finiteness iff (14) for r-product subspaces and (15)), Remark 2.2 |
| Hochman (2014) | arXiv:1212.1873v6 (29 Jan 2014). Journal version not read | https://arxiv.org/abs/1212.1873v6 | §1.2, Thm. 1.1, footnote 2 (dim = lower Hausdorff dimension; exact dimensionality via Feng-Hu), parametrization φ_{i,t}(x) = r_i(t)(x - a_i(t)), eqs. (11)-(14), Thms. 1.7 and 1.8 |
| Feng, Hu (2009) | arXiv:1002.2036v1 (10 Feb 2010). Journal version not read | https://arxiv.org/abs/1002.2036v1 | Defs. 2.4, 2.5, 2.7, 2.9; Thms. 2.6 and 2.8 (exact dimensionality for m-conformal IFS with ergodic m; closed balls) |
| Wang, Sun, Jafar (2016) | arXiv:1404.2258v1 (8 Apr 2014), full text. **Journal version (IEEE TIT 62(10):5573-5602) not read**; theorem numbers are from v1 | https://arxiv.org/abs/1404.2258v1 | Introduction and Fig. 1 (Regimes 1-2, counting vs decomposition, "loosely stated conjecture"), model eq. (2) (complex, constant), symmetric DoF definition, Thm. 1, Thm. 2 with P_1, P_2, P_3 and the remark retracting the conference claim, Def. 1 (d*), Lemma 4 (outer bound), Lemma 5, Thm. 4, §7.2 (open window and the GBS evidence) |
| Wang, Gou, Jafar (2014) | arXiv:1109.4350v1 (20 Sep 2011). Journal version (IEEE TIT 60(5):2432-2479) not read | https://arxiv.org/abs/1109.4350 | Abstract (spatial normalization), model (complex, constant; channels drawn from continuous distributions), Def. 1 (DoF*), Lemma 1 (outer bound for arbitrary M_T, M_R without spatial normalization) and its remark, Thm. 1 |
| Ghasemi, Motahari, Khandani (2022) | arXiv:0909.4604v2 (21 Sep 2011). Journal version (IEEE TIT 68(3):1401-1411, 2022) not read; metadata via Crossref | https://arxiv.org/abs/0909.4604 | §II model (**real** channels), Thm. 1 (upper bound), Thm. 2 (KMN/(M+N) a.e.), Remarks 1-4 (exactness for K >= (M+N)/gcd and K <= floor(β)+1) |
| Jafar, Fakhereddin (2007) | Conference preprint arXiv:cs/0510055 only: inner bound (7) and genie outer bound Thm. 1 (case N_1 >= M_2). **The published symmetric formula min{2M,2N,max(M,N)} was not read in the journal version.** It is consistent with (7) and with Thm. 1 for N >= M, and Corollary 2 is proved independently | https://arxiv.org/abs/cs/0510055 | Inner bound (7); Thm. 1 |
| Gou, Jafar (2010) | arXiv:0809.0099 abstract | https://arxiv.org/abs/0809.0099 | Time-varying result for integer R |
| Bresler, Cartwright, Tse (2014) | arXiv:1303.5678 abstract | https://arxiv.org/abs/1303.5678 | Scope: necessary and sufficient conditions; symmetric 3-user and M = N cases |
| Stotz, Bölcskei (2016, TIT 62(7)) | arXiv:1210.2259 abstract page (v4) | https://arxiv.org/abs/1210.2259 | Single-letter DoF formula for vector ICs: lower bound for all channels, upper bound a.e. |
| Wu, Shamai, Verdú (2015) | University repository abstracts (Illinois, Princeton) | Crossref DOI 10.1109/TIT.2014.2366238 | Information-dimension DoF formula for the scalar IC (background only) |
| Cadambe-Jafar (2008); Yetis et al. (2010); Razaviyayn et al. (2012); González et al. (2014); Motahari et al. (2014); Etkin-Ordentlich (2009); Stotz-Bölcskei (2016, TIT 62(11)) | Metadata via Crossref, plus their restatements in WSJ v1 §1 and §7.2 | Crossref | Background citations only; no theorem numbers cited |
| El Gamal, Kim (2011) | Textbook (not re-read for this draft) | — | Cited by chapter for the TIN inner bound, discretization (Sec. 3.4) and the MIMO point-to-point capacity |
| Shafarevich (2013) | Table of contents only (Ch. I §5.2, "The image of a projective variety is closed") | doi 10.1007/978-3-642-37956-7 | Closedness of F_τ in Lemma 1 |

Novelty searches:
- by the informal referees: arXiv API queries listed in the second-referee attempt file;
- by the drafting agent: a web search for 2024-2026 general-K constant-channel characterizations. Nothing beyond the 2008-2016 literature was found.

## Round-by-Round Review Log

### Round 0 (2026-12-12/13, informal attempt-level referees; recorded for provenance)
- **First referee.** Audited the converse at sketch level, introduced the exact Jacobian attainability test, and checked 548 cases against known values with 0 mismatches.
- **Second fresh-context referee.**
  - Converse: CONFIRMED with expository repairs. R1: the conditional laws lie in the AJN class. R2: the per-receiver noise split is distributional.
  - Achievability: CONFIRMED with repair R3, which normalizes power by the essential supremum.
- All three repairs are integrated into `main.tex` (Lemma 4 proof, converse proof, Prop. 2 inputs, Lemma 9).

### Round 1 (2026-12-13, drafting agent, Pass 0/1)
- **Mathematical re-derivation.** The drafting agent re-derived, line by line:
  - Lemma 1;
  - Lemma 2 (modularity, extremal minimizers, uniformity via permutation invariance, nesting identity, choice of slopes);
  - Lemma 3, including the submodularity and √-1-invariance argument for real subspaces;
  - the AJN hypotheses against arXiv v2 Defs. 2-5 and Thm. 4;
  - Lemma 4: block triangularity, the per-time conditioning that keeps users independent, and the bounded-density argument for the conditional laws;
  - the converse normalization and greedy filling;
  - Lemmas 5-8;
  - Prop. 2: the parameter chain δ → l → Q → ρ; γ < 2m; the bookkeeping that the rate equals (γ - β_j)/2;
  - the TIN sketch and Lemma 10;
  - Proposition 3 (tangent-space computation, Sard, group action).

  No gap was found.
- **Changes relative to the attempt files:**
  1. *Case V coding.* It is now justified by decoupling: interference is exactly zero after projection, so point-to-point MIMO codes meeting the per-codeword constraint apply. This avoids Gaussian-codebook expurgation issues.
  2. *Two-sided certification.* The new script `code/certify_hull.py` certifies values on both sides in exact arithmetic. Attainability is certified mod p; non-attainability uses the rigorous dimension count of Prop. 3(2), not randomized rank failures. All Table II rows are certified exactly. For K = 3 with M,N <= 10, the certified lower bound equals the WGJ value in all 100 cases (96 are also two-sided exact by the dimension count alone).
  3. *Corollaries 3-4 upgraded from remarks to numbered results.* Logic: certified attainable pairs give d >= value; Theorem 1(2) gives symmetric DoF >= d a.e.; the published outer bound (WGJ Lemma 1 / WSJ Lemma 4, read in arXiv v1) gives symmetric DoF <= value a.e. Hence d = value, and Theorem 1 gives the sum DoF. This resolves the second referee's concern: no non-attainability certificates are needed, because the published outer bound supplies the upper side.
  4. *Corollary 1 positioning made precise.* Beyond WSJ Thm. 2, Regime 2 contains three parts: the [(3-√5)/2, 2/5) part of their open window (apart from P_3), every ratio in [1/2, 1) whose reduced denominator exceeds 20, and all configurations with M_T > M_R.
  5. *Ghasemi-Motahari-Khandani* is a **real**-channel result (checked in v2 §II). The paper now says so. The complex decomposition lower bound follows independently from Proposition 1.
  6. *(5,4,15).* The earlier attempt files listed vertex (4,12). The certified hull is (0,0), (4,15), since f(M) = min(N, (K-1)M) = 15. The value 60/19 is unchanged.
- **Standalone & formatting check.**
  - IEEEtran 12pt onecolumn with `newtxtext`; no amsthm and no ToC.
  - Abstract: one paragraph of about 250 words, with no citations, refs or displayed equations. IEEEkeywords present.
  - `\thanks`, `\hypersetup` and the Acknowledgment follow the template. The `\thanks` and Acknowledgment state that Lean formalization is in progress and that finite computations are certified in exact arithmetic; they do not claim Lean verification.
  - All 20 BibTeX entries are cited.
- **Build.** Run `python3 scripts/check_papers.py --compile mimo-ic-constant-dof` and `python3 scripts/stamp_paper_dates.py`. Result recorded below.

## Known Limitations / Open Issues for the Pass-2 Referee

1. **Exceptional sets.**
   - The converse holds for H_c outside a proper algebraic set Z. Z is defined via elimination but not computed explicitly.
   - The achievability's null set of direct links depends on H_c (through the Hochman exceptional ρ and Lemma 6) and is not algebraic.
2. **Lemma 4 constants.** The constant C comes from AJN Thm. 4 (finiteness only). No explicit value is available, and none is needed for DoF.
3. **Background sources in abstract form.** Jafar-Fakhereddin's published formula, and the WSJ journal numbering, should be confirmed (see the source log).
4. **Lemma 9.** The TIN coding step is cited with a sketch (threshold decoding plus WLLN on an integrable information density). A referee may prefer a full proof in the appendix.
5. **Fading.** The fading extension from the original attempt is deliberately excluded and mentioned only as an expectation in the Conclusion.
6. **Remark 2.** Reciprocity and scale invariance are observations only. The "several hundred randomized evaluations" were run with the informal referees' one-sided-error scripts, not with `certify_hull.py`.

## Concrete Next Steps

1. Pass-2 fresh-context adversarial referee on `main.tex` and `code/certify_hull.py`.
2. Lean work queue (see `next_steps` in the frontmatter), starting with Lemma 2, Lemma 3, greedy filling, Proposition 1, and Corollaries 1-2.
3. Source checks: Jafar-Fakhereddin (journal), Wang-Sun-Jafar (journal numbering).
4. Coordinator re-verification of every Lean module (`lake build`, `leanchecker`, `#print axioms`) before validation.
