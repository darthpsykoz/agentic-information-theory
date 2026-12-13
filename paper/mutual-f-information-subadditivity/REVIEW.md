---
paper: mutual-f-information-subadditivity
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: statistical-info-theory
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Pass-0/1 draft. It characterizes exactly when mutual f-information is subadditive over product channels: f must be C^1 with f''(1) existing and must satisfy a four-atom inequality (R), so every failure has a 4-state, two-binary-look witness. Consequences: a universal corner-at-1 witness with an exact TV counterexample, the necessary condition f(0)+2f'(1)+f''(1) <= f'(inf) for bounded generators (which rules out Hellinger, JS, triangular discrimination and every bounded self-conjugate f with f''(1)>0), and failure of the power family for alpha < (sqrt5-1)/2 and alpha > 1. The drafting agent re-derived every step and found no gap. Held at major-update because no result is Lean-formalized and the Pass-2 fresh-context referee is pending."
next_steps: "1) Fresh-context adversarial referee (Pass 2). Focus on Theorem 1 Step 2 (existence of f''(1) and the one-variable remainders), Lemma 3 (vertex argument with c fixed), the sufficiency boundary limit, and the asymptotics in Corollary 2 and Proposition 1 (alpha > 1 and alpha < 0). 2) Lean work queue (all NONE rows): Lemma 1 and Lemma 3 first (finite algebra and polytope vertices), then Lemmas 2 and 4, Theorem 1, Theorem 2, Corollaries 1-2 and Proposition 1. 3) Optional: inspect the published CUP 2025 version of Polyanskiy-Wu Sec. 7.8 (only the 16 Aug 2024 author copy was read) and Csiszar 1972 (paywalled; cited only for the existence of the variational notion). 4) Optional: decide whether fewer than four atoms suffice in (R)."
tags: [f-divergences, mutual-f-information, subadditivity, product-channels, conditionally-independent-observations, hellinger, jensen-shannon, total-variation, power-divergences]
---

# Peer Review & Editorial Ledger: `mutual-f-information-subadditivity`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`). The project chose to draft before formalizing, so this paper was drafted despite the §1.6 Lean gate. It stays at this status until the Lean queue below is done and a Pass-2 referee signs off. No catalog Lean statement exists for this problem.
- **Preprint category:** `Note Preprint`, judged by contribution depth.
  - The contribution is focused: one characterization theorem, with its consequences for named divergences.
  - The proofs are short; the PDF has 16 single-column 12pt pages including references.
  - A Pass-2 referee may argue for Full Paper, because the result answers a question posed in a 2025 textbook and studied in a 2026 preprint. The drafting agent keeps Note, because the characterization is a finite-dimensional test rather than a closed form.
- **4-Axis self-scores (drafting agent; the Pass-2 referee must redo them):**
  - **Correctness & Rigor:** `4/5`. Every step was re-derived (Round 1) and no gap remains. The score cannot reach `5/5` until the Lean gate is met.
  - **Originality & Technical Novelty:** `4/5`.
    - New, as far as the searches found: the first necessary-and-sufficient criterion; necessity of C^1 regularity and of f''(1); the bounded-generator inequality; non-subadditivity of Hellinger, JS and triangular discrimination; and the power-family ranges.
    - The tools themselves are standard: likelihood columns, moment polytopes and perspective convexity.
  - **Significance & Scope:** `4/5`. It resolves the characterization question for the product-of-marginals definition and overturns the natural expectation that the standard bounded symmetric divergences behave like KL. The criterion is not closed-form, and the power-family window [(sqrt5-1)/2, 1) remains open.
  - **Clarity, Conciseness & Exposition:** `4/5`. There is a roadmap before the proof, a comparison table in Sec. I, and certified arithmetic in an appendix.
- **Standalone compliance:** no repository, catalog, Lean-identifier or agent-log leakage in `main.tex` or `references.bib`. This was checked by `check_papers.py`.
- **Build check:** `python3 scripts/check_papers.py --compile mutual-f-information-subadditivity`. Result: 0 errors, 0 undefined references/citations, 0 overfull hboxes, 16 pages. The only remaining warnings are underfull hboxes from the URLs in `\thanks`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **"A reformulation, not a characterization."** Condition (R) is an 11-parameter family of inequalities, not a closed-form condition on f like the Latała–Oleszkiewicz criterion for Phi-entropies.
   - *Response:* The reduction from all alphabets and channel pairs to four atoms is exact and two-sided.
   - It yields closed-form necessary conditions: C^1 regularity, existence of f''(1), and the bounded-slope inequality of Corollary 2.
   - Those conditions settle every standard bounded divergence and most of the power family.
   - The objection caps Significance at 4. It is not fatal.
2. **Prior-art overlap.** Polyanskiy–Wu already state that chi^2 and TV are not subadditive. Palomar–Verdú give the lautum identity.
   - *Response:* Both are credited (Table I, Remark 1). The contributions here are different:
     - the first explicit TV counterexample (the author copy of PW gives only an equality example, Exercise I.35);
     - the universal corner witness;
     - every negative result for smooth bounded generators;
     - the characterization itself.
   - Abin–Gohari (Oct. 2026) give only a sufficient C^4 condition. Their positive examples, such as KL + c·Hellinger and 2x log x − (x+1) log((x+1)/2), all have f'(∞) = ∞ and so are consistent with Corollary 2 (Remark 2).
3. **Loophole risk.** Could the counterexamples be degenerate edge cases?
   - *Response:* They are not.
     - All witness channels are strictly positive.
     - The violations come from a structural rare-input mechanism that the proofs of Cor. 2 and Prop. 1 isolate.
     - The triangular-discrimination witness exceeds the sum of informations by about 1.4%.
4. **Correctness depends on delicate limits.** Step 2 of the necessity proof and the asymptotics of Prop. 1 are the most error-prone parts.
   - *Response:* Each was checked by hand.
   - The limits in Cor. 2 and Prop. 1 also agree with 80-digit numerics in the drafting session (see Round 1).
   - The Pass-2 referee should re-derive them independently.
5. **No Lean.** This is a genuine blocker for validation. It is not a mathematical defect.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

There is no Lean backing yet. Verdicts:

- `CITED`: a published input used as stated.
- `NUMERIC`: a finite computation certified in exact rational or interval arithmetic by `code/certify_witnesses.py`.
- `NONE`: the paper's own result, not yet formalized. These rows form the Lean work queue.

| Stated result in `main.tex` | Backing / evidence | Verdict |
|---|---|---|
| Lemma 1 (reduction to conditionally independent observations; gap identity (eq:gap)) | — | `NONE` |
| Lemma 2 (first-order expansions of F and K) | — | `NONE` |
| Lemma 3 (four atoms suffice, moment-polytope vertex) | — | `NONE` |
| Lemma 4 (perspective jumps) | — | `NONE` |
| Lemma 5 (no corner away from 1) | — | `NONE` |
| Theorem 1 (exact characterization (a)⇔(b)⇔(c)) | assembled from Lemmas 1–5 and Theorem 2 | `NONE` |
| Theorem 2 (universal corner witness, limit ≥ κ/800) | analytic proof; arithmetic (q, A_y, m_y, L = 17/400, E\|v\| = 16/400) certified exactly in `code/certify_witnesses.py` Part 1 | `NONE` (analytic) + `NUMERIC` (arithmetic) |
| Corollary 1 (nonsmooth f fail; TV gap = t/800 for t ∈ (0,1/3]) | analytic piecewise-linear argument; exact identity checked at t ∈ {1/3, 1/4, 1/7, 1/100, 10^-6} in Part 1 | `NONE` + `NUMERIC` (spot checks) |
| Corollary 2 (f(0)+2f'(1)+f''(1) ≤ f'(∞); self-conjugate case) | — | `NONE` |
| Example 1 (Hellinger, JS, triangular discrimination violate (eq:bounded)) | elementary evaluation of f(0), f'(1), f''(1), f'(∞) | `NONE` (trivial) |
| Proposition 1 (f_α not subadditive for α < (√5−1)/2 and α > 1) | — | `NONE` |
| Proposition 2 / Table II (nine certified two-state witnesses) | `paper/mutual-f-information-subadditivity/code/certify_witnesses.py` Part 2 (exact rationals for triangular discrimination and f_2; interval arithmetic with 2^-240 outward rounding otherwise; widths < 10^-60; printed bounds rounded down) | `NUMERIC` |
| Remark 1 (KL gap = −I(Y;Z), lautum gap = +I(Y;Z), Jeffreys additive) | Palomar–Verdú 2008 Thm. 3, eqs. (48)–(49); Polyanskiy–Wu Sec. 7.8, eq. (7.51); own two-line computation | `CITED` |
| Remark 2 (Abin–Gohari class has f'(∞) = ∞) | own short argument, labelled "not formally verified" in text | `NONE` (remark) |
| Remark 3 (power family subadditive on [(√5−1)/2, 1]) | conjectural; random-search evidence only | conjecture |
| Sec. I statement of Abin–Gohari Thm. 1 | arXiv:2610.21231v1, Thm. 1, eq. (3) | `CITED` |
| Sec. I Φ-entropy criterion (1/Φ'' concave) | Raginsky 2016, Sec. 2.1 (arXiv v4) | `CITED` |

Counts: 11 `NONE` rows (10 numbered results plus Remark 2), 1 pure `NUMERIC` row plus 2 mixed rows, and 3 `CITED` rows.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Items checked |
|---|---|---|---|
| Abin–Gohari, "On the subadditivity of mutual f-information" | arXiv:2610.21231v1 (15 Oct 2026), full text | https://arxiv.org/pdf/2610.21231v1 | Abstract; Sec. I; Def. 1 (product-of-marginals I_f, Y–X–Z, f on [0,∞)); Thm. 1 (f continuous convex on [0,∞), C^4 on (0,∞), g = x²f'', g'' < 0, eq. (3)); Cor. 1; Ex. 1 (KL + (2α/3)(√x−1)², α ∈ [0,1]; (5/6) x log x + 1 − (x−1)/log x; 2x log x − (x+1) log((x+1)/2); a log-integral example); explicit statement that the results are sufficient conditions, not a characterization; reference list (PW cited as [3, Sec. 7.8]). No journal version was found. |
| Polyanskiy–Wu, *Information Theory: From Coding to Learning* | author copy "itbook-export", dated 16 Aug 2024 (the CUP 2025 published version was not inspected) | https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf | Sec. 7.8, pp. 135–136: eq. (7.47) (KL subadditivity); item 1 (chi² not subadditive in general); item 2 (TV not subadditive, with the "getting stuck" BSC example and Ex. I.35, which is an equality, not a violation); item 3, eq. (7.51) (Jeffreys additivity). The author copy states no explicit open question here; the attribution of the question to PW in Sec. I follows Abin–Gohari's reading of the published book. |
| Palomar–Verdú, "Lautum information" | published IEEE T-IT version, 54(3):964–975, Mar. 2008 (author-hosted PDF) | https://palomar.home.ece.ust.hk/papers/2008/PalomarVerdu_TransIT2008_lautum.pdf | Thm. 3, eqs. (48)–(49): L(X^n;Y^n) − Σ L(X_i;Y_i) = D(P_{Y^n} ‖ Π P_{Y_i}) ≥ 0 for memoryless channels, with equality iff the outputs are independent. This matches Remark 1. |
| Raginsky, "SDPI and Phi-Sobolev inequalities for discrete channels" | arXiv:1411.3575v4 (30 Mar 2016); journal metadata from Crossref | https://arxiv.org/abs/1411.3575 | Sec. 2.1: Phi-entropy subadditivity, which holds iff 1/Φ'' is concave (cited from [39,40] therein); Thm. 3.9 (tensorization). Used only to contrast notions. |
| Abin–Zinati–Gohari–Yassaee–Mojahedian | arXiv:2601.15639v1, abstract only, plus the restatement in Abin–Gohari Sec. I and III | https://arxiv.org/abs/2601.15639 | The variational (G,f)-information notion, which differs from the one studied here. Cited only to separate the notions. |
| Cruz–Calmon–Yu | arXiv:2608.28556v1, abstract | https://arxiv.org/abs/2608.28556 | Tensorization of f-divergences between product measures, a different notion. Cited only to separate the notions. |
| Csiszár 1972, Period. Math. Hungar. | not inspected (paywalled); metadata checked via Crossref (DOI 10.1007/BF02018661); content as restated in Abin–Gohari Sec. I | — | Cited only for the existence of the variational f-informativity notion. |
| Ali–Silvey 1966; Csiszár 1967 | metadata checked (Crossref; Abin–Gohari's reference list gives Csiszár's pages as "229–318", while Crossref and several citing papers give 299–318, which is the value used) | — | Cited only for the definition of the f-divergence. |

Searches (web, 2026-12-13): "mutual f-information" with subadditive, counterexample, Hellinger and conditionally independent; Hellinger, Jensen–Shannon information and product channels; Jiao–Han–Weissman (ISIT 2017) "dependence measures bounding the exploration bias" (no subadditivity content found). None found a prior necessary condition, a prior criterion of type (R), or prior non-subadditivity results for Hellinger, JS or triangular discrimination in the product-of-marginals sense. Priority is "not found in the sources checked".

## Round-by-Round Review Log

### Round 1 (2026-12-13, claude-opus-5-5 drafting agent, Pass 0/1)

**Provenance.** The mathematics comes from three earlier informal agent attempts on this problem: two independent derivations of the criterion and of the corner witness, and a referee pass that confirmed them and found the Hellinger/JS/Le Cam witnesses and the sketched bounded-generator corollary. No human contributors are involved.

**Mathematical correctness.** Every step was re-derived while writing. Additions and corrections relative to the source attempts:
1. **Corollary 2 (bounded generators).** The sketch is now a proof. All five limits are verified term by term, with ε→0 first and s→0 second. The normalized form is rewritten in the unnormalized form f(0) + 2f'(1) + f''(1) ≤ f'(∞).
   - *New consequence:* every self-conjugate f (f(x) = x f(1/x)) with f(0) < ∞ and f''(1) > 0 fails.
   - *Numerical check:* 80-digit numerics for f_{0.6} at s = 0.1 and s = 0.01 reproduce the predicted limit f(0) + k − M − 2g(s) to 9 digits.
2. **Proposition 1 (power family) is new.**
   - *α > 1:* ε^α V → βs² − 2s^{α+1}/(α−1) + 2s^{α+2}/α. This was checked numerically at α = 1.5 and α = 2 (it converges to the predicted value). At α = 1.1 the limit is negative for s = 0.1, as predicted, because s must be below about 4×10^-4.
   - *α < 0:* V → +∞, checked at α = −1, −0.5, −0.1.
   - *α = 0:* via the lautum identity, checked numerically against I(Y;Z) on a random 3-state instance (agreement to 1e-16).
   - The source attempts had only numerical witnesses for α > 1 and for α ≤ 0.
3. **Corollary 1.** The TV identity gap = t/800 is now proved for all t ∈ (0, 1/3] by a per-entry no-sign-change check. The source attempts checked only three values of t.
4. **Remark 1.** For −log x, the (R) violation is exactly c log c − c + 1, which gives the lautum gap I(Y;Z) (Palomar–Verdú Thm. 3) as a corollary of the representation.
5. **Remark 2.** New observation: the Abin–Gohari sufficient class always has f'(∞) = ∞, so no bounded generator is known to be subadditive.
6. **Witness certification.** The referee's Hellinger, JS and power witnesses were float or 80-digit only. They are now certified by stdlib interval arithmetic with rational endpoints in `code/certify_witnesses.py`.
   - New rational parameters were chosen for α ∈ {51/50, 11/10, 3/2, 2}, with (ε, a, b) = (1/1000, 11/222, 1/2), and for α = 3/5, with (10^-6, 3·10^-6, 3/100).
   - The Le Cam exact gap reproduces the referee's rational exactly.
   - Hellinger and JS gaps are half the referee's values, because of the generator normalizations (√x−1)² and ½[...].
   - An independent 70-digit Decimal recomputation (scratch) agrees on all nine rows to 12 digits.
7. **Step 2 of necessity.** The remainders must be taken in absolute value, maximized over the two signs of A_±. This is now explicit in the text. The argument was otherwise correct.

**Catalog note (not for the paper).** The problem file's Latała–Oleszkiewicz bullet (α ∈ [1,2]) concerns Phi-entropy tensorization. Proposition 1 shows that mutual f_α-information is not subadditive for any α ∈ (1,2]. The bullet should not be read as a subadditivity result.

**Standalone & formatting check.**
- IEEEtran 12pt one-column with newtxtext, no amsthm and no table of contents.
- `\thanks` and `\hypersetup` follow the verified exemplar. The verification disclosure is adapted honestly: exact/interval-certified computations, with Lean in progress.
- The abstract has 210 words, no displayed equations and no citations. `IEEEkeywords` is present.
- The 9 BibTeX entries are all cited, with IEEE abbreviations.
- No repository leakage.

### Round 2 (pending, independent fresh-context referee)

- To be completed.

## Known Limitations / Fatal Weaknesses (if any)

- No Lean formalization (blocking).
- Criterion (R) is not closed-form. The minimal number of atoms (2, 3 or 4) is unknown.
- The power-family window [(√5−1)/2, 1) is open. Whether any subadditive f has f'(∞) < ∞ is open.
- The published (CUP 2025) text of Polyanskiy–Wu Sec. 7.8 was not inspected. The positioning relies on the 2024 author copy.

## Concrete Next Steps

1. Fresh-context adversarial referee pass (Pass 2), with focus areas as in `next_steps`.
2. Lean formalization of the NONE rows, starting with Lemma 1 (finite sums) and Lemma 3 (vertices of a 4-constraint polytope).
3. Coordinator re-verification (`lake build`, kernel replay, standard axioms) before validation.
