---
paper: mimo-ic-constant-dof
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Pass-2 fresh-context referee (2026-12-13): no mathematical error found in a line-by-line audit (AJN, Hochman and Feng-Hu hypotheses checked against the arXiv texts; Table II recomputed independently in exact arithmetic), but the draft omitted directly relevant prior art. Liu-Yang (IEEE TSP 2016, genie trees) already gave the spatially normalized DoF in closed form throughout Regime 1, including (4,29,11)=8, and decomposition optimality on a subset Q of Regime 2. What remains new: all of Regime 2 for every K, a single convex-hull formula, the AJN converse technique, and single-letter achievability that removes spatial normalization. Scores C3/N4/S4/E3; Full Paper by depth if the gate is met; held at major-update (no Lean backing for any numbered result)."
next_steps: "1) Lean gate: all 15 own numbered results are NONE; start with Lemmas 2-3, greedy filling, Prop. 1, Cors. 1-2, Prop. 3(2). 2) Integrate Liu-Yang (TSP 64(22):5914-5929): read the published version (the referee read arXiv:1309.6727v2), confirm the Thm. 1/Cor. 1 numbering, state whether their Region-II upper bound holds without spatial normalization (if so, Cor. 4 extends to all of Regime 1 at once), and prove or state as a conjecture that d equals their quantity bound in Regime 1 (the referee found agreement in all 42 tested cases). 3) Novelty search: citers of Liu-Yang 2016 and WSJ 2016 (Scholar/Semantic Scholar crawl), and Liu-Yang arXiv:1310.7311 (asymmetric IBC). 4) Exposition: tighten Secs. V-VI, move the Hochman specialization and the Prop. 3 proof to appendices, and spell out the integer-P measurability step for the symmetric-rate statement of Thm. 1(2). 5) Then a further fresh-context referee pass."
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
| Lemma 9 (TIN inner bound with bounded inputs) | El Gamal-Kim Secs. 6.2 and 3.4; self-contained proof in App. C (checked in Round 2) | `CITED` |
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

## Round 2 — fresh-context referee (Pass 2, 2026-12-13)

Independent adversarial referee; did not draft the manuscript. Read `paper/MANUSCRIPT_STANDARDS.md`, the AGENTS.md
Manuscript Protocol, `main.tex`, `references.bib`, `README.md`, this file, `code/certify_hull.py`, and all four attempt
files. No Lean was run (none exists for this paper).

### Disposition

- **`editorial_status`: `major-update`** (unchanged). Never `t-it-ready` while the Lean gate is unmet.
- **Paper type: Full Paper**, by contribution depth, *if* the blockers below are cleared: an a.e. characterization for all
  (K, M, N), the whole of Regime 2 for every K, a converse technique new to DoF problems, and single-letter
  nonlinear achievability. Not a Note.

### Four-axis scores

| Axis | Score | Reason |
|---|---|---|
| Correctness & Rigor | **3/5** | No mathematical error found in a line-by-line audit (below). But no numbered result has Lean backing (§1.6), and correctness rests on three deep external theorems plus a 27-page unformalized argument. Cannot exceed 3 until the gate is met. |
| Originality & Novelty | **4/5** | Lowered from the drafter's 5 by the omitted Liu–Yang 2016 paper (see Finding P1). Still new: Regime 2 outside Liu–Yang's set Q, the single hull formula, the AJN converse, the lattice/hull-flag structure, the single-letter self-similar achievability that removes spatial normalization, and existence of the a.e. DoF limit. |
| Significance & Scope | **4/5** | Resolves the a.e. DoF for all (K, M, N), but the answer is a finite computation, not a closed form, and much of the Regime-1 value table was already known up to spatial normalization. |
| Clarity & Exposition | **3/5** | Proofs are clear and compact, but the positioning omitted the most relevant prior work, and Secs. V–VI are dense. The Hochman specialization paragraph and the Prop. 3 proof belong in appendices. |

### Strongest Case for Rejection

The draft claimed that the general constant-channel K-user MIMO DoF was open and listed (4,11,29), (4,29,11) and
(4,19,50) as open. In fact Liu and Yang (IEEE Trans. Signal Process. 64(22), 2016, genie trees) had already given the
spatially normalized DoF in closed form throughout Regime 1, worked (4,29,11) = 8 as their Example 4, and proved
decomposition optimality on a set Q covering most of Regime 2. What is truly new is therefore the residual of Regime 2
outside Q, the removal of spatial normalization, and the proof technique. All of it rests on an unformalized argument
that chains three deep external theorems (AJN, Hochman, Feng–Hu), and no numbered result is machine-checked. A strict
AE could call the a.e. formula a reformulation ("compute an envelope") rather than an answer, outside Regime 2 and K = 2.

*Referee's view.* Not fatal. The Regime-2 completion for every K and the method are genuine advances. The positioning
error is now partly repaired in `main.tex` (see Fixes) but needs author integration.

### Findings

**P1 (blocking, prior art).** T. Liu and C. Yang, "Genie tree and degrees of freedom of the symmetric MIMO interfering
broadcast channel," IEEE TSP 64(22):5914–5929, Nov. 2016 (DOI 10.1109/TSP.2016.2586747 via Crossref). The K-user IC
is their G-cell IBC with one user per cell. The referee read arXiv:1309.6727v2 (26 May 2016), pp. 1–6 and Fig. 2:
- Region I/II = Regime 2/1;
- quantity bound d^Quan (eqs. (12)–(13));
- Thm. 1 (upper bounds: decomposition on R^I ∩ Q, d^Quan on all of R^II);
- Thm. 2 (achievability, spatially normalized, Def. 1);
- Cor. 1, footnote 8 (extent of Q deferred);
- Table II (Q excludes ξ = 19/10 and 17/9 for G = 4);
- Ex. 4: (G, K, M, N) = (4, 1, 29, 11) gives DoF 8.

Independent check: the referee implemented d^Quan for one user per cell and compared it with the hull formula for
K ∈ {4, 5}, M, N ≤ 9. All 42 Regime-1 cases agree, and all 120 Regime-2 cases equal MN/(M+N). The formula also gives
d^Quan at (4,19,50) = 400/29 and (4,11,29) = 8. This mutual corroboration is good news for correctness, but it moves the
"new values" claim from "new" to "new without spatial normalization".

**P2 (fixed, source numbering).** WSJ journal version (author copy `newport.eecs.uci.edu/~syed/papers/j73.pdf`,
IEEE TIT 62(10)) was read:
- The K = 4 P_1 ∪ P_2 ∪ P_3 result is **Theorem 1** (it is Theorem 2 in arXiv v1).
- The open-window discussion is **Sec. VII-B** (Sec. 7.2 in v1).
- Def. 1 and Lemma 4 keep their numbers.
- The remark that "a stronger conference claim relied on an incomplete argument" (and that the authors "still
  conjecture" d = MN/(M+N) for M_T/M_R > 3/8) appears **only in arXiv v1**. The journal instead says GBS evidence
  contradicts the decomposition value in part of the window.

`main.tex` now cites the journal numbering and content. Note that the v1 conjecture is false at (4,11,29), where
linear zero-forcing alone certifies 8 > 319/40; the journal version already retracts it.

**P3 (fixed, source check).** Jafar–Fakhereddin: the author copy (`~syed/papers/j16.pdf`) was read. Thm. 2 gives
min{M1+M2, N1+N2, max(M1,N2), max(M2,N1)}, which is min{2M, 2N, max(M,N)} in the symmetric case. Cor. 2 now cites
[Thm. 2].

**P4 (fixed, citation precision).** El Gamal–Kim book TOC (local preview PDF): Sec. 3.4 is "Gaussian Channel", Sec. 6.2
is "Simple Coding Schemes", and Sec. 9.1 is "Gaussian Vector Point-to-Point Channel". Lemma 9 now cites Secs. 6.2/3.4,
and Case V cites Sec. 9.1. Appendix C is a complete self-contained proof:
- the ensemble average over the other users' i.i.d. codebooks gives a memoryless channel;
- threshold decoding;
- |ι| ≤ c(1+‖y‖) by bounded inputs and Gaussian noise, so the WLLN applies;
- every codeword lies in the power ball.

No expurgation is needed. Lemma 9 is acceptable as CITED plus proof.

**P5 (fixed, Remark 2 provenance).** The text claimed "several hundred randomized evaluations for K ≤ 5, M, N ≤ 12" and
general scale invariance d(K,qM,qN) = q d. The actual script (`attempts/.../code/second_referee_structural.py`) runs 369
cases (K = 3, 4 with M, N ≤ 12; K = 5 with M, N ≤ 9) and tests only doubling. The remark now says exactly that.

**P6 (fixed, Table I / intro nuance).** WGJ also exhibit DoF* via symbol extensions over constant channels in examples
(Sec. 8.3 of arXiv:1109.4350). Table I now says "in general after spatial extension, in examples by symbol extensions".

**M1 (minor, not fixed).** The last sentence of the proof of Thm. 1(2) ("the same argument applied to the symmetric
rate") hides a reduction to integer P: (d − ε) log P at real P ∈ [k, k+1] follows from (d − ε/2) log k at power k. Spell it
out.

**M2 (minor).** Lemma 1 cites Shafarevich Ch. I §5.2 without a theorem number; add it (only the TOC was inspected).

### Line-by-line mathematical audit (no errors found)

- **Lemma 1.** Closedness by properness of Grassmannian projection. Permutation equivariance: P_σ F_τ ⊆ F_{τσ} with
  (P_σ H)_{ji} = H_{σ(j)σ(i)} checked.
- **Lemma 2.**
  - Sums and intersections of configurations are configurations.
  - F_s is modular, and the largest minimizer exists.
  - Span property.
  - Uniformity via permuted tuples being minimizers contained in the largest one.
  - Nesting identity: F_t = F_s − (t−s)Σ dim V_i plus modularity gives −(t−s)Σ[dim(V+V′) − dim V′] ≥ 0.
  - Choice of t_ℓ, including t_0 < 0 when s_1 = 0.
- **Lemma 3.**
  - (1) Projection of W^ℓ onto the quotient.
  - (2) The lifted configuration, and the direct-sum identity W′ = W^{ℓ−1} ⊕ Σ B U.
  - (3) Submodularity of G on real product subspaces; the largest minimizer is i-invariant, hence complex.
- **Theorem A vs AJN arXiv:1901.06619v2.**
  - Def. 5 (P(r): (7), independence, zero mean, finite second moment).
  - Defs. 2–4, 6, 8; Thm. 3 (M = M_g); Thm. 4 ((14) for r-product V, (15) scaling).
  - Theorem A is a faithful specialization; r_i = 2u_ℓ ≥ 1; A_j surjective by Lemma 3(1); d_i = s_ℓ > 0, c_j = 1; (15)
    holds as K s·2u = 2Kv.
- **Lemma 4.**
  - Block triangularity, and the per-time chain rule with extra conditioning.
  - Γ_t is the same at every receiver and splits user by user, so S_i^{[ℓ]}(t) are conditionally independent given
    Γ_t.
  - G_i^{[ℓ]}(t) is independent of (X_i^n, Γ_{t,i}) because the bases are orthonormal and the noise white. So the
    conditional densities are bounded, (7) holds, and second moments are a.e. finite.
  - The AJN constant is uniform in γ.
- **Converse.**
  - Noise couplings: covariance (εHH* + I − εHH*) and (εAA* + ½I + ½I − εAA*).
  - Orthogonal split R_j ⊕ R_j^⊥.
  - Layer bounds and the subsequence argument.
  - Greedy filling = f.
  - D ≤ M and D + f(D) ≤ N.
- **Lemma 5.** Constants checked: E J_k² ≤ 2 + 2√(2/π) ≤ 4 and E(J + Υ)² ≤ 10. Also checked the difference identity
  I(X; λV+G) = I(V; ·) − I(J; ·).
- **Lemma 6.** Kernel bound E‖Dx + c‖^{−q} ≲ min(σ^{−q}, ‖c‖^{−q}) for q < 2m. Lower-semicontinuity/closedness of
  A_{r0}. Dyadic energy bound. Collision entropy. Mixture concavity.
- **Lemma 7.** Packing by 3^n residue classes at ℓ^∞ distance ≥ 2/λ. Upper semicontinuity for closed balls.
- **Prop. 2.**
  - Coordinates: Φ*HΨ^lo = 0 and Φ*HΨ^hi = E B.
  - Digit counting: n_0 = 2u(K−1) real terms per coordinate.
  - Self-similar I_j with common ratio ρ; truncation bound for ū(I_j).
  - Product local dimension ≥ 2a + 2ut + β_j.
  - Parameter chain δ → l (p_{l+1} ≤ (1+δ)p_l) → Q → ρ (dense admissible set, continuity of t) gives
    γ < 2a + 2θ(u+v) = 2m.
  - Rate (γ − β_j)/2 = a + ut, using β_j = ū(I_j) from Lemma 7.
  - D_j is a linear-surjective image of H_jj, so null sets pull back to null sets.
- **Theorem B vs Hochman arXiv:1212.1873v6.**
  - §1.4: φ_{i,t}(x) = r_i(t)(x − a_i(t)), Δ_{i,j}(t) = φ_{i,t}(0) − φ_{j,t}(0), eqs. (11)–(14).
  - Thm. 1.7 (conclusion for every probability vector off E).
  - Thm. 1.8 (dim E = 0 if Δ_{i,j} ≢ 0 for i ≠ j; r real-analytic into (−1,1)\{0}).
  - The specialization with r(t) = t, a_λ(t) = −λ/t on compact I ⊂ (0,1) is valid. Δ is a power series with first
    nonzero coefficient a digit difference.
- **Theorem C vs Feng–Hu arXiv:1002.2036v1.** Thm. 2.8 for m-conformal C¹ IFS, ergodic m. Def. 2.9: conformal ⇒ weakly
  conformal ⇒ m-conformal for every invariant m (Prop. 5.6(ii) cited there). Homotheties with a Bernoulli measure
  qualify, and no separation is needed.
- **Lemma 10 / Tonelli.**
  - Openness via Scheffé.
  - Achievability as a Borel set; down-closedness; rational R.
  - Monotonicity in P reduces to integer P.
  - Section nullity plus null Z gives a null set.
- **Prop. 3.**
  - Chart equation H^LL + H^LR α = β(H^UL + H^UR α).
  - Tangent map at α = β = 0.
  - Submersion ⇒ nonempty interior ⇒ F_τ = H_c (Zariski closed).
  - Converse via Sard plus the transitive GL-action.
  - Counting: K[x(M−x) + y(N−y)] ≥ K(K−1)x(N−y). Mod-p minor ⇒ nonzero integer.
- **Cor. 1.** The chain (M−x)/(N−y) < 1/ρ, y/x < ρ ⇒ sum < ρ + 1/ρ ≤ K−1 is correct, including x = M.
- **Cors. 3–4.** The logic is sound: certified hull ≥ f ⇒ d ≥ value, then Thm. 1(2) plus the published outer bound ⇒
  d ≤ value. WGJ Lemma 1 (arXiv:1109.4350) states the outer bound "for arbitrary values of M_T, M_R without any spatial
  normalization", and WSJ (journal Sec. VII) says the same for Lemma 4.

**Search for a violated upper bound.** None found:
- Gou–Jafar integer-ratio bound min·R/(R+1) for K > R: 50 cases, 0 violations.
- WGJ for K = 3: 0 mismatches.
- JF for K = 2: 0 mismatches.
- WSJ Thm. 1 P-sets: the formula equals MN/(M+N) there by Cor. 1, or by computation at 3/8 and 8/21 (first referee).
- Liu–Yang Region II: 0 mismatches.

### Independent computations (referee code: `code/referee_crosscheck.py`)

The script is independent of `certify_hull.py`: a different unknown layout, dense numpy elimination mod 2^31 − 1, and a
different seed. Attainability is certified by full rank mod p, and upper hulls come from the rigorous dimension count.

| (K,M,N) | referee d (certified lower = count upper) | hull | paper |
|---|---|---|---|
| (4,11,29) | 8 | (0,0),(8,21),(11,29) | 8 ✓ |
| (4,29,11) | 8 | (0,0),(8,3),(29,11) | 8 ✓ |
| (4,19,50) | 400/29 (vertex (16,42): 1536×1536 Jacobian full rank) | (0,0),(16,42),(19,50) | 400/29 ✓ |
| (5,4,15) | 60/19 | (0,0),(4,15) | 60/19 ✓ |
| (4,2,7) | 7/4 | (0,0),(2,6) | ✓ |
| (4,3,8) | 24/11 | (0,0),(3,8) | ✓ |
| (4,2,3) | 6/5 | (0,0),(2,3) | ✓ |
| (3,3,5), (3,5,9), (3,7,10) | 2, 10/3, 21/5 | as Table II | ✓ |
| (2,3,5), (2,5,3) | 5/2, 5/2 | (0,0),(3,3); (0,0),(2,0),(5,3) | JF ✓ |
| (4,13,34) | count upper hull already gives 442/47 = MN/(M+N) | — | ✓ |

Sweeps:
- K = 2, 3, M, N ≤ 8: 0 mismatches vs JF/WGJ.
- K = 4, 5, M, N ≤ 9: 162 cases, 0 mismatches vs Liu–Yang d^Quan (42 Regime-1 cases) and MN/(M+N) (120 Regime-2
  cases).
- The drafter's `certify_hull.py --k3 10` was re-run: 0 mismatches vs WGJ, two-sided exact in 96/100.

### Fixes applied by the referee

- `references.bib`: added `LiuYang16` (metadata from Crossref).
- `main.tex`:
  - intro sentence on prior knowledge;
  - Table I: Liu–Yang row, WGJ/WSJ rows;
  - prior-work paragraph: journal-version WSJ content and the Liu–Yang summary;
  - barrier paragraph;
  - contributions "Consequences" bullet;
  - Cor. 1 discussion: WSJ [Thm. 1], [Sec. VII-B], and Liu–Yang's Q;
  - Cor. 2 [Thm. 2];
  - Table II status column: (4,11,29), (4,29,11) "known [LY]"; (4,19,50) "known [LY] (spatially normalized)";
    (4,13,34) "not in [WSJ, Thm. 1]";
  - discussion after Table II;
  - El Gamal–Kim section numbers;
  - Remark 2 provenance;
  - Conclusion: labelled observation of agreement with the quantity bound;
  - abstract: replaced "new values such as 8 for (4,11,29)" with the (4,19,50) no-normalization statement, 248 words.
- `README.md`: the plain-language summary no longer claims that the general case was entirely open or that 8 at
  (4,11,29) is new.
- `code/referee_crosscheck.py`: archived referee script.
- Build: `python3 scripts/check_papers.py --compile mimo-ic-constant-dof` reports no error or warning for this slug.
  Tectonic: 0 overfull and 0 undefined (one underfull box in App. D, harmless); 27 pages.

### Primary sources inspected in this round

| Source | Version | What |
|---|---|---|
| AJN | arXiv:1901.06619v2 | Defs. 1–8, Thms. 3–4, (14)–(15), Remark 2.2 |
| Hochman | arXiv:1212.1873v6 | §1.4, eqs. (11)–(14), Thms. 1.7–1.9 |
| Feng–Hu | arXiv:1002.2036v1 | Defs. 2.7, 2.9; Thm. 2.8 |
| Wang–Sun–Jafar | journal author copy j73.pdf (TIT 62(10)) and arXiv:1404.2258v1 | Thm. 1 / v1 Thm. 2, Def. 1, Lemmas 4–5, Thm. 3, Sec. VII-B, v1 remark after Thm. 2 |
| Wang–Gou–Jafar | arXiv:1109.4350 (latest) | Def. 1, Lemma 1 and remark, Lemma 2, Thms. 1–2 |
| Jafar–Fakhereddin | author copy j16.pdf | Cor. 1, Thm. 2 |
| Liu–Yang | arXiv:1309.6727v2; TSP metadata via Crossref | eqs. (10)–(18), Lemmas 1–2, Thms. 1–2, Cor. 1, Table II, footnotes 2, 3, 8; Ex. 4 located |
| El Gamal–Kim | local book preview (TOC) | Secs. 3.4, 6.2, 9.1 titles |

**Novelty search.**
- Web searches for 2016–2026 general-K constant-channel MIMO DoF found nothing beyond WSJ 2016 and Liu–Yang 2016.
- The arXiv API was unreachable from this sandbox.
- A citation crawl of Liu–Yang and WSJ has not been done (blocking item 3 in `next_steps`).

### Remaining blockers

1. Lean gate (§1.6): every own numbered result is `NONE`.
2. Liu–Yang integration: published-version check, Region-II normalization question, and quantity-bound equality.
   Revise the novelty claims accordingly. The referee's edits are a minimal correction, not the final positioning.
3. Citation crawl for 2016–2026 follow-ups.
4. Exposition tightening (Secs. V–VI to appendices where routine) and M1–M2.
