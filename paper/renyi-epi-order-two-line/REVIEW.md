---
paper: renyi-epi-order-two-line
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
paper_type: note
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Classifies the optimizers of the order-two Rényi EPI on the line (pairs of translates of one common dilate of a single compactly supported profile u, the unique symmetric decreasing maximizer of ||f*f||_2^2/||f||_2^2), so c*(2,1) = 1/(2j^2), certified to 92 places (0.954174469321769...), with a geometrically convergent iteration. Pass-2 fresh-context referee re-derived every proof and re-certified every finite input with independent code (python-flint; different decision procedures; independent 1051-box imbalance partition): no mathematical error. Repairs: prior-art crediting of Jaye–Livshyts–Paouris–Pivovarov (existence, Euler–Lagrange and compact support of the i.i.d. maximizer were theirs) and of Eriksson's 8-digit upper bound; an invalid majorant in App. A Step 5 (value unchanged); missing finite-norm hypothesis in Lemma 3; radius step in Thm 3(a); softened Li citation; dropped an unverified theorem number. Pass-2 scores: Correctness 4 (Lean pending), Novelty 3, Significance 3, Exposition 3 -> Note."
next_steps: "(1) Blocking: Lean 4 formalization (start with the scalar chains of Lemma 9, Lemma 11, Prop. 2, Thm. 3, then Lemmas 1-6); (2) optional: check the published IEEE numbering of JLPP Props. 2.2/3.1/4.1/5.1 and Sec. 6 and the published Bobkov–Chistyakov theorem number; (3) coordinator: register the slug in build.py PAPER_PROBLEMS if not yet done."
tags: [renyi-entropy, entropy-power-inequality, collision-entropy, sharp-constants, extremizers, autoconvolution, riesz-rearrangement, computer-assisted-proof, entropy-inequalities]
---

# Peer Review & Editorial Ledger: `renyi-epi-order-two-line`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). Pass 2 (fresh-context adversarial referee) is complete: no mathematical error was found, and the defects were repaired in place (see Round 2). The Lean gate is not met.
- **Pass-2 referee scores (authoritative):** Correctness 4/5 (Lean pending), Novelty 3/5, Significance 3/5, Exposition 3/5. The paper is a Note. The drafter's self-scores below are kept for the record.
- **Preprint category:** Note Preprint. The contribution is a single, sharp special-case resolution: the extremizers and the value of the fixed-dimension constant at (α, d) = (2, 1). It answers the maximizer form of the uniqueness question of Jaye–Livshyts–Paouris–Pivovarov. It gives no closed form and covers no other order or dimension, and the method is perturbative and computer-assisted. Full-paper status would need a second order (for example α = 3) by the same method, or structural information about u.
- **Drafter self-scores (Pass 1, NOT an independent referee pass):**
  - **Correctness & Rigor:** `4/5`. Every step was re-derived while drafting, and all finite inputs are re-certified by the scripts in `code/` for the single degree-42 trial density. The score is capped at 4 because no Lean formalization exists. Several exact margins are thin: 6.5e-6 in the Fourier gap, 1.07e-4 in the slope, and 2.1e-7 in the cap constant. All are decided exactly.
  - **Originality & Technical Novelty:** `4/5`. This is the first classification of extremizers and the first high-precision value of a sharp fixed-dimension Rényi EPI constant at a finite order α ≠ 1. The equal-scale argument, which combines a trace estimate with a dilation test function, is new as far as the searches below found.
  - **Significance & Scope:** `3/5`. It settles the flagship case (2, 1) and a question left open in JLPP §6 (maximizer version). There is no closed form, it treats one (α, d) pair only, and it gives no transferable structural insight.
  - **Clarity, Conciseness & Exposition:** `4/5` (self-assessed). Rewritten from the attempt-file form, which the earlier referee scored 2/5. It now has a roadmap (Sec. III-A), an obstruction/ingredient discussion (Sec. I-B), and the certificates and box argument in appendices. The proofs remain dense with explicit constants, so a Pass-2 referee may reasonably score 3.
- **Standalone compliance:** `main.tex` and `references.bib` were checked by grep and contain no repository paths, agent or model names, catalog vocabulary or file names. The supplementary code is referred to only through the first-page repository URL.
- **Build check:** `python3 scripts/check_papers.py --compile renyi-epi-order-two-line --strict-bib` gives 0 errors, 0 warnings, 0 undefined references/citations and 0 overfull hboxes for this slug. The only remaining item, if reported, is the build.py registration, which the coordinator handles.

## Strongest Case for Rejection (Mandatory Adversarial Check; Pass-2 referee)

**The new mathematical content is narrower than the framing suggests.**
- Jaye–Livshyts–Paouris–Pivovarov (IEEE T-IT 2020) had already:
  - posed exactly the i.i.d. maximization of j;
  - proved that a symmetric decreasing maximizer exists;
  - derived its Euler–Lagrange equation u*u*u = au + b;
  - proved compact support;
  - computed the profile numerically by the same kind of iteration.
- Eriksson's posting already had an explicit polynomial pair within 1e-8 of c*.

What is left is uniqueness of the maximizer, equality of scales for non-identical pairs, and certified digits. All three are proved by a perturbative, computer-assisted argument around a numerically found degree-42 polynomial. The argument relies on hand-tuned constants (Λ = 2.06, z = 1.914, a degree-10 test polynomial D, I = [−3/4, 3/4], τ = 0.003) and on exact margins as small as 2e-7 (the cap constant), 6.5e-6 (the Fourier gap) and 1.07e-4 (the slope).

This gives no structural insight. There is no closed form, no qualitative property of u beyond those visible numerically, and nothing transfers to α ≠ 2 or d ≥ 2. JLPP's literal question, uniqueness of *solutions* of C_3(f) = af + b, is answered only within an L² ball of radius 1e-3. A referee at IEEE T-IT could reasonably say that this is a certified computation confirming the obvious numerical picture.

**Why it is not fatal for a Note.**
- Equality of scales is a genuine qualitative statement. For pairs with different laws, nothing a priori prevents unequal scales: Cauchy–Schwarz runs the wrong way. Without it, c* = 1/(2j²) is only an upper bound. This reduction, the full classification of optimal pairs, and uniqueness of the maximizer are new.
- Every finite input is exact and reproducible, and it has now been re-certified by a second, independent implementation.
- The scope claims are honest: local uniqueness only, no closed form, and one (α, d) pair.
- Novelty and Significance are both 3, which meets the Note bar but not the Full Paper bar.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

No Lean formalization exists. Numbers are as printed in `main.pdf` (see `labels.json`). `NUMERIC` rows are finite computations certified by exact rational arithmetic, Sturm root counting and `mpmath.iv` interval arithmetic. Each is labelled "numerically proved" in the paper.

| Stated result in `main.tex` | Backing proof / certified script | Verdict |
|---|---|---|
| Theorem 1 (extremizers, c* = 1/(2j²), uniqueness of u, properties of u) | Proof in Sec. VII; uses Lemmas 1–12 and Props. 1–2 | `NONE` (pending Lean) |
| Theorem 2 (92-place enclosure, outward-rounded 94-place endpoints) | Sec. VII + `code/certify_trial.py` (exact decimal decision); independently `code/referee2_trial.py` | `NUMERIC` (the decimal decision) + `NONE` (the analytic reduction to Prop. 1) |
| Theorem 3 (iteration: threshold existence, contraction < 1/5, local uniqueness) | Sec. VII; contraction constant in `code/certify_scale_localization.py` | `NONE` + `NUMERIC` (constants) |
| Proposition 1 (unique symmetric decreasing maximizer; ‖u − v‖ < 1.4e-46; j − J(v) ≤ 1.9e-93) | Sec. V; constants in `code/certify_trial.py` | `NONE` + `NUMERIC` |
| Proposition 2 (equal scales) | Sec. VI; scalar chain in `code/certify_scale_localization.py` and independently `code/referee2_scales.py` | `NONE` + `NUMERIC` (scalar chain) |
| Lemma 1 (rearrangement and attainment) | Sec. II-B; Riesz inequality cited (Lieb–Loss Thm. 3.7); part (c) is JLPP Prop. 2.2 (credited) | `NONE` + `CITED` |
| Lemma 2 (Euler–Lagrange equations) | Sec. II-C; part (b) is JLPP Prop. 3.1 (credited) | `NONE` + `CITED` |
| Lemma 3 (strict monotonicity of q*q and q*q*q) | Sec. II-D | `NONE` |
| Lemma 4 (Burchard's equality theorem, d = 1) | Burchard, Ann. Math. 1996, Thm. 1 | `CITED` |
| Lemma 5 (Fourier facts) | Sec. II-F | `NONE` |
| Lemma 6 (majorization) | Sec. II-F | `NONE` |
| Lemma 7 (trial certificate (a)–(g)) | `code/certify_trial.py` ((a)–(e)), `code/certify_scale_localization.py` ((f)–(g)); independently `code/referee2_trial.py`, `code/referee2_scales.py` | `NUMERIC` |
| Lemma 8 (imbalance U/V < 1.05) | App. A (analysis) + `code/certify_imbalance.py` (946 + 188 boxes); independently `code/referee2_imbalance.py` (1051 adaptive boxes) | `NONE` (analysis) + `NUMERIC` (boxes) |
| Lemma 9 (localization) | Sec. IV-C; constants in `code/certify_scale_localization.py` | `NONE` + `NUMERIC` |
| Lemma 10 (spectral bound 0.1) | Sec. V-A; trace remainder in `code/certify_trial.py` | `NONE` + `NUMERIC` |
| Lemma 11 (quadratic bound, κ = 0.42) | Sec. V-B; constants in both scripts | `NONE` + `NUMERIC` |
| Lemma 12 (dilation test) | Sec. VI; slope, projection and transfer bounds in `code/certify_scale_localization.py` | `NONE` + `NUMERIC` |

Remarks:
- Remark 1 (local versus global uniqueness of Euler–Lagrange solutions) states explicitly that global uniqueness is open.
- Remark 2 (geometric decay of collocation residuals) is labelled heuristic and not proved.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

Verified 2026-12-14 through Crossref, OpenAlex, zbMATH, Semantic Scholar, arXiv and author pages. IEEE Xplore, JSTOR and AMS pages were not accessible, so the published PDFs of the IEEE and Annals papers were not opened.

| Reference | Version inspected | URL or local file | Items checked |
|---|---|---|---|
| Jaye–Livshyts–Paouris–Pivovarov (IEEE T-IT 66(5):2898–2903, 2020) | arXiv:1904.08038v2 (10 Dec 2019), full text | https://arxiv.org/pdf/1904.08038v2 | Prop. 4.1 (generalized Gaussian not extremal; proof in d = 1, p = 2, n = 2); Sec. 6 iteration and the quoted sentence "We do not know if the solution of C3(f) = af + b is unique (modulo natural invariants in the problem)". Published numbering not checked (non-blocking). |
| Ram–Sason (IEEE T-IT 62(12):6800–6815, 2016) | arXiv:1601.06555v3 (20 Jul 2016), full text | https://arxiv.org/pdf/1601.06555v3 | Thm. 1 constant α^{1/(α−1)}(1 − 1/(nα'))^{nα'−1}, eq. (31); c = 27/32 at α = 2, n = 2; restatement of the Bobkov–Chistyakov constant (their eq. (9), citing [BC, Thm. I.1]) |
| Bobkov–Chistyakov (IEEE T-IT 61(2):708–714, 2015) | Metadata and abstract (OpenAlex, Crossref, zbMATH); constant via the verbatim restatement in Ram–Sason v3 | DOI 10.1109/TIT.2014.2383379 | c_α = e^{-1}α^{1/(α−1)}, Thm. I.1 (second-hand, from Ram–Sason) |
| Bobkov–Marsiglietti (IEEE T-IT 63(12):7747–7752, 2017) | arXiv:1609.04897v3 abstract | arXiv API | exponent (r+1)/2 with constant 1 (r = Rényi order) |
| J. Li (Studia Math. 242(3):303–319, 2018) | arXiv:1704.02634v2 abstract; journal-ref | arXiv API, Crossref | refinement of the Bobkov–Marsiglietti EPI; reverse Rényi EPI for log-concave vectors. The h_2 reverse statement follows the use of Li (2018) in the companion log-concave paper. |
| Savaré–Toscani (IEEE T-IT 60(5):2687–2693, 2014) | arXiv:1208.1035v1 metadata | Crossref, arXiv API | bibliographic data only (context citation) |
| Rioul (Entropy 20(9):641, 2018) | arXiv:1807.02622v2 metadata | Crossref, arXiv API | bibliographic data only (context citation) |
| Madiman–Melbourne–Xu (IMA Vol. 161, 2017, pp. 427–485) | arXiv:1604.04225v2 metadata | Crossref, arXiv API | bibliographic data only (context citation) |
| Marsiglietti–Melbourne (IEEE T-IT 65(3):1387–1396, 2019) | arXiv:1710.00800v3 metadata | Crossref, arXiv API | bibliographic data only (context citation) |
| Burchard (Ann. Math. 143(3):499–527, 1996) | Author preprint dated 23 May 1994 | https://www.math.utoronto.ca/almut/preprints/riesz.pdf | Thm. 1 verbatim: functional ∬χ_A(y)χ_B(x−y)χ_C(x), strict triangle condition on radii, conclusion A = a + αE, B = b + βE, C = c + γE with c = a + b. Lemma 4 uses exactly this form in d = 1. Published wording not compared (non-blocking). |
| Lieb–Loss, *Analysis*, 2nd ed. (AMS GSM 14, 2001) | Metadata; theorem number via citation in JLPP v2 | DOI 10.1090/gsm/014 | Riesz rearrangement inequality as Thm. 3.7 (second-hand) |
| Beckner (Ann. Math. 102(1):159–182, 1975); Brascamp–Lieb (Adv. Math. 20(2):151–173, 1976) | Metadata (zbMATH, Crossref) | DOIs in references.bib | bibliographic data (sharp Young inequality, context only) |
| Eriksson (AIRR ARR-2026-67SN2D3KKY88XA4D v1, 13 Dec 2026; DOI 10.5281/zenodo.25160808) | Landing page (abstract, theorem summaries, screening note) | https://airr.science/papers/ARR-2026-67SN2D3KKY88XA4D/ | Claims 171/200 = 0.855 ≤ c* (Thm. 3(a)) and c* < 0.954175 from a degree-6 polynomial witness (Thm. 4(b)). It does not characterize extremizers and states the 1D extremizer is open. "Not peer reviewed"; the archive is run by the author. Cited as unrefereed. |

**Pass-2 additions (2026-12-14):**

| Reference | Version inspected | Items checked |
|---|---|---|
| All 13 DOIs in references.bib | Crossref API records | titles, authors, venue, volume, issue, pages and year all match the .bib entries |
| Jaye–Livshyts–Paouris–Pivovarov | arXiv:1904.08038v2, full text (delegated read, quotes checked) | problem (2.1); Prop. 2.2 (existence, Riesz via [LL, Thm. 3.7], which confirms the Lieb–Loss number second-hand); Prop. 3.1 (EL); Prop. 4.1; Prop. 5.1 (compact support); Sec. 6 quote verbatim. Published IEEE numbering is still unchecked. |
| Burchard | author preprint, 23 May 1994, pp. 1–3 read directly | Thm. 1 verbatim: ∬χ_A(y)χ_B(x−y)χ_C(x); \|α−β\| < γ < α+β; A = a+αE, B = b+βE, C = c+γE with c = a+b. Matches Lemma 4. Published Annals text not compared. |
| Ram–Sason | arXiv:1601.06555v3, pp. 1–3 and 11–14 read directly | eq. (9): BC constant (1/e)α^{1/(α−1)}, cited as "[9]"; Theorem 1, eq. (10); Theorem 2 improves only for unequal N_α, so 27/32 remains the uniform two-summand constant. The BC theorem number was dropped from the paper. |
| Bobkov–Chistyakov | author-page PDF: not opened (TLS certificate failure; not bypassed) | constant second-hand via Ram–Sason v3 |
| J. Li | arXiv:1704.02634v2 abstract page | reverse Rényi EPI for log-concave vectors, a conjecture confirmed in two cases; the paper's sentence was softened to this |
| Eriksson | Zenodo PDF v1 (DOI 10.5281/zenodo.25160808) and landing page (delegated read) | title matches the .bib; 0.855 ≤ c₂(1) < 0.954175 over independent pairs; degree-6 witness, re-evaluated exactly here as 0.954174478743; extremizers stated open; does not cite JLPP |
| Barnard–Steinerberger | arXiv:1903.08731v2 (delegated) | three inequalities, none of them j |
| Georgiev–Gómez-Serrano–Tao–Wagner | arXiv:2511.02864v3 (delegated) | autoconvolution problems 6.2–6.6 and 6.17; none is j |

**Novelty searches (2026-12-14):**
- "sharp constant Rényi entropy power inequality order 2 dimension one extremizer collision entropy 2025"
- "autoconvolution L^2 ||f*f||_2 ||f||_1 ||f||_2 nonnegative extremal constant real line"
- the Madiman–Wang conjecture plus "counterexample follow-up"
- OpenAlex "Rényi entropy power inequality" since 2024 (first 50 of 4207 hits)
- all papers citing JLPP (4 hits, none relevant)

These found no prior classification of extremizers or high-precision value of c*(2,1).
- The autoconvolution literature treats different functionals: White, Canad. Math. Bull. (minimum of ||f*f||_2 on an interval); Matolcsi–Vinuesa (sup-norm); arXiv:2611.12685 (Martin–O'Bryant ratio).
- Wu–Yu, IEEE T-IT 72(2) 2026, is sharp only when one summand is Gaussian.

## Round-by-Round Review Log

### Round 1 (2026-12-14, Pass-1 drafter)

- **Mathematical correctness:** The draft re-derives every step of the source argument and of the imbalance exclusion. It incorporates the earlier independent referee's repairs:
  - normalization U + V = 2 in attainment;
  - M ≤ min(U, V) by Young's inequality;
  - the U ≤ 2 requirement for the domination bound;
  - the imbalance exclusion proved in full (App. A) rather than imported;
  - local-only uniqueness of Euler–Lagrange solutions (Remark 1);
  - thin margins reported with their exact values (Sec. VIII, App. B).
- **Unification on one trial density.** All certified inputs now use one trial density, the degree-42 polynomial (n = 21). This includes the localization, trace, Fourier, scale-test and support-length checks, not only the enclosure. So a single file `code/trial_degree42.txt` supports every lemma. The Newton search in `code/search_trial.py` reproduces the file bit-for-bit; it is not part of the proof.
- **Repaired while drafting:**
  1. The scale-chain coefficient: 0.42·0.975 = 0.4095, so the a²+b² coefficient is 0.20475 (not 0.205). The margin 0.12475 > 0.12 is unchanged.
  2. The imbalance witness 0.954187 is now justified by the trial itself (c* ≤ 1/(2J(v)²) < 0.954175), with no external quartic witness.
  3. A new exact bound, 2400, on the dilation multiplier replaces the crude 1e5.
  4. A local-uniqueness statement for fixed points (Theorem 3(c)) is added. It follows from the contraction argument.
- **Literature:** see the log above. The Eriksson posting is cited as unrefereed and placed in Table I.
- **Formatting:** IEEEtran 12pt one-column, no amsthm, abstract of one paragraph under 250 words without displays or citations, IEEEkeywords, `\thanks` metadata, `% PAPER-DATE` line, `\markboth` short title, `\hypersetup`, and the verbatim Alphabet disclaimer in the Acknowledgment, which also states that Lean is pending.

### Round 2 (2026-12-14, Pass 2: fresh-context adversarial referee)

The referee did not write the paper. Every proof was re-derived by hand, and every finite input was re-certified with new code (`code/referee2_trial.py`, `code/referee2_scales.py`, `code/referee2_imbalance.py`). The new code shares nothing with `certify_*.py` and uses different decision procedures: python-flint `fmpq_poly`, `fmpz_poly.complex_roots`, `arb` balls, `acb.integral`, exact Taylor-shift bounds on subintervals instead of Bernstein/Sturm, and an adaptively generated box partition.

**Checks (all PASS unless stated):**

- **Definitions and normalization.** With N_2 = (∫f²)^{-2}, Φ = 1/(M²(U^{-2}+V^{-2})), Φ(f,f) = 1/(2(J/U)²), and J/U is invariant under dilation. The Section II-A identity J/U = exp(h_2(X) − h_2(X+X')) checks out. j is a supremum over densities of finite norm.
- **Lemma 1 (attainment; concentration-compactness).**
  - Translations: rearrangement kills them (Riesz, Lieb–Loss Thm. 3.7). Dilations: the normalization U+V = 2 kills them.
  - Concentration and vanishing: Young gives M ≤ min(U,V) and c* < 0.96, which bounds both norms and M away from 0.
  - Compactness: the domination φ = min((2|x|)^{-1}, |x|^{-1/2}) lies in L^{4/3}. Helly selection plus dominated convergence give L^{4/3} convergence, and Young (4/3, 4/3; 2) then gives L² convergence of f*g.
  - Mass escaping to infinity: Fatou and the mass-restoration identity show it strictly lowers Φ. I re-derived that identity; the denominator is M²(m_g^{-4}‖f‖^{-4} + m_f^{-4}‖g‖^{-4}).
  - Part (c) is identical.
- **Lemma 2 (Euler–Lagrange).** I re-derived the first variation 4⟨φ, (1−ω) + ωf/U − f*g*g/M⟩ with ω = V²/(U²+V²), and the i.i.d. version. Continuity follows from L²*L², and compact support from 1−ω > 0.
- **Lemma 3.** The overlap-function and layer-cake argument is correct. **Defect:** continuity needs ‖q‖ < ∞, which was not a hypothesis. *Fixed* by adding it.
- **Lemma 4 (Burchard).** I read the author preprint (23 May 1994), Theorem 1, verbatim. The functional is ∬χ_A(y)χ_B(x−y)χ_C(x). The hypothesis is |α−β| < γ < α+β; this strict triangle condition is symmetric in the three radii. The conclusion is A = a+αE, B = b+βE, C = c+γE with c = a+b. Lemma 4 is exactly its d = 1 case.
  - In Theorem 1(ii) I checked that |A_α| > 2δ together with |B_β|, |C_γ| ∈ (2ρ−δ, 2ρ] implies the strict triangle condition (a' > δ/2 suffices). The centre-coincidence argument over nested level families is sound.
  - Only the set version is used, so Burchard's function theorem, which needs strict monotonicity, is not required.
- **Lemmas 5 and 6.**
  - Parseval, |sin kθ| ≤ k sin θ, periodization (cross terms ≥ 0), and absolute convergence of the f_k g_k² series are all correct.
  - The majorization proof (rearrangement, then Abel summation twice) is correct.
- **Lemma 9 (localization).**
  - M ≥ J(v)(1−e²)/√(1+e²) ≥ J(v)(1−1.5e²). This is exact: the difference is e⁴(7/4 − 9e²/4).
  - The support lengths are ≤ 1.7778 < 2.06.
  - The cap algebra is correct; B and Q re-derived.
  - ∂H/∂ξ = 2ξ(2η² − R) ≥ 0.5376 > 0.53.
  - The thin gap max_e H_e − (ΛM_e−1)/2 ≤ 0.00085350 < 0.00086 was re-certified independently.
  - The bound at 0.73 is 0.3194 < 0.33 < 0.3435.
  - The final triangle inequality gives 0.08983 < 0.09.
- **Lemma 10 (trace).**
  - I re-derived the Hilbert–Schmidt identity L/2 + 1/4 using supp A ⊂ 2I, and the norms of the images of e₁ and e₂.
  - The independent exact remainder is 0.0097063 < 0.01.
- **Lemma 11 (κ = 0.42).**
  - Expansion coefficient 6: correct, via ⟨w*w, h*h⟩ = ‖w*h‖² for even functions.
  - Projection √3/2·a²: correct, since 1 − 1/L = 1/3.
  - √3 + √1.5 < 3: correct.
  - Linear terms: both off-support sign arguments are correct.
  - J(v) − 0.300267 = 0.4236 > 0.42.
- **Proposition 1.** a ≤ 4ε√L/0.42 = 1.341e-46 < 1.4e-46. j − J(v) ≤ 4Lε²/0.42 = 1.889e-93 < 1.9e-93. The uniqueness step is not circular: Lemma 11 with w = u uses only the Euler–Lagrange inequality of a maximizer.
- **Lemma 12 and Proposition 2 (equal scales).**
  - I re-derived m_q'(s), the transfer bounds, and the polarization identity M = ½(J(f)+J(g) − ‖Z‖²).
  - With t = 2e I recomputed ‖Z‖² ≥ 2.34e² − 0.216e(a+b) − 6.4e(a²+b²), giving M ≤ j − 1.170e² + 0.108e(a+b) − (0.20475 − 3.2e)(a²+b²).
  - Remaining margins: 1.5j + 0.08 ≤ 1.166 ≤ 1.17; 0.12475 ≥ 0.12; 0.108² = 0.011664 < 0.0192.
  - Independent values: slope margin 1.0685e-4; projection error 0.0251797 < 0.026; ‖D‖² = 0.589962 < 0.591.
  - The multiplier sup |yD'(y/s)|/s² is in fact ≤ 1.561. The paper's 2400 is valid but loose, and it is left unchanged so that the paper stays consistent with the drafter's certificate.
- **Lemma 8 / Appendix A (imbalance).** I re-derived Steps 1–7, including:
  - P_2 = sin³ζ/(3πB);
  - the deletion bound;
  - the cap-lowering integral, which gives (2x−τ) rather than 2(x−τ);
  - validity of the three-term majorant (2D < p, d > 0);
  - the square-completion value Dmab/(ab+m).

  **Defect:** the Step 5 majorant (Y, min(R,2Y) − Y) is not a valid majorant when R > 2Y, because its total 2Y can be below Σg_k² ≤ R. The bound XY + p·min(q,Y) is nevertheless correct. *Fixed* by using the majorant (Y, …, Y, R − kY), k = ⌊R/Y⌋, which gives the same value. Step 6 does not depend on t ≤ 1.17, and the heading was changed accordingly.

  An independent certificate (adaptive bisection, ζ chosen per box by float coordinate ascent and rounded to Z/4096, arb constants, exact rational decisions) excludes [1.05, 4.6] with 1051 boxes, 1043 of which use Step 6. Step 1 (4.6² / (1 + 4.6²) = 0.95487 > C_0) and the Step 2 constants (2^{3/2} − 1 < 1.83, monotonicity of 1 + 1.83τ² − τ³) check out.
- **Theorem 3.**
  - Threshold existence and unique maximizer (Cauchy–Schwarz) check out, as does Ψ(u) = u.
  - **Gap:** Lemma 3 was applied on all of I without noting that the radius ρ ≥ 1/2, which gives 3ρ > 3/4. *Fixed*.
  - The contraction re-derivation gives b' ≤ 1.695a ≤ 2a and then b' ≤ 0.191091a. Part (c) is fine.
- **Theorem 2 (92 digits).** I recomputed J(v) exactly from `trial_degree42.txt` by an independent symbolic route: P2 = p*p and P3 by Taylor expansion of p(s−τ), checked by 2∫₀²P2 = m² and ∫pP3 = m⁴rJ.
  - The rigorous residual sup is ≤ 1.13604e-47, below the ε = 1.15e-47 used.
  - Endpoints: the printed ℓ₋ ≤ 1/(2(J + 4Lε²/0.42)²) and the printed ℓ₊ ≥ 1/(2J²). Both are the 94-place floor and ceiling, so the rounding is outward.
  - floor(10^92·) agrees at both ends, and the 93rd place does not, so exactly 92 places are certified.
  - Side finding: the drafter's `code/README.md` printed J(v) with ~60 meaningless trailing digits, an mpmath dps = 50 artifact. The paper is not affected. The README is annotated.
- **Parabola and Table I values.** Exact sympy gives J/U = 167/231 for the parabola, so 53361/55778 is correct. Eriksson's degree-6 witness evaluates to 0.954174478743 exactly.

**Prior-art findings and fixes (novelty-relevant):**
1. **Jaye–Livshyts–Paouris–Pivovarov already posed exactly the i.i.d. maximization of j** (their problem (2.1) with n = 2, p = 2, d = 1). They proved existence of a radially decreasing maximizer (Prop. 2.2), its Euler–Lagrange equation (Prop. 3.1), and compact support (Prop. 5.1); these are arXiv v2 numbers. The draft presented Lemma 1(c) and Lemma 2(b) without credit and cited JLPP only for Prop. 4.1. *Fixed:* Section I, Table I, the Contributions, and remarks after Lemmas 1 and 2 now credit JLPP. The proofs are kept for completeness, since the two-law versions need them anyway.
2. **Eriksson's upper bound is already within 1e-8 of c*** (degree-6 polynomial, 0.9541744787…). The draft's table entry "c* < 0.954175" understated it. *Fixed* in the table, the text and the Contributions. The new value content is the matching lower bound, i.e. the identification of c*, and the 92 digits.
3. The autoconvolution literature does not contain j, as reported by a delegated search:
   - Barnard–Steinerberger, arXiv:1903.08731v2 / J. Number Theory 207 (2020);
   - Georgiev–Gómez-Serrano–Tao–Wagner, arXiv:2511.02864v3, Problems 6.2–6.6 and 6.17;
   - Crmarić–Kovač–Rupčić, arXiv:2611.12685v2;
   - de Dios Pont–Madrid, arXiv:2106.13873v1;
   - White;
   - Matolcsi–Vinuesa, Martin–O'Bryant, Boyer–Li and Jaech–Joseph, as summarized in those sources.

   They treat sup f*f, the Martin–O'Bryant ratio ‖f*f‖₂²/(‖f*f‖₁‖f*f‖_∞), min-overlap, minimum of ‖f*f‖₂ on an interval, or fixed-kernel quadratic forms; none is sup ‖f*f‖₂²/(‖f‖₁²‖f‖₂²). Exact-number searches for 0.72388 and 0.9541744 found nothing.

**Citation fixes:**
- "Bobkov–Chistyakov [Thm. I.1]": the theorem number was only second-hand, and Ram–Sason v3 cites it as "Theorem 1". The number was dropped.
- Li (2018): the specific inequality e^{h_2(X+Y)} ≤ e^{h_2(X)} + e^{h_2(Y)} was not verified against Li's text. It was replaced by a statement supported by the abstract (Li studies reverse Rényi EPIs for log-concave vectors).
- Contributions: the local-uniqueness sentence was narrowed to even, unit-norm solutions supported in a fixed interval, matching Theorem 3(c).
- Section I-B: the claim that the trace estimate gives "existence" was corrected; existence comes from Lemma 1.

**Build:** `python3 scripts/check_papers.py --compile renyi-epi-order-two-line --strict-bib`: "Checked 147 manuscripts: 0 error(s), 0 warning(s)."

**Pass-2 referee scores:**
- **Correctness 4/5.** No mathematical error was found, and all finite inputs were independently re-certified. The defects found were hypothesis or wording gaps, all repaired. The score is capped at 4 because Lean is pending.
- **Novelty 3/5.** Below the drafter's 4, because the maximization problem, existence and the Euler–Lagrange equation are JLPP's, and the upper value was known to 8 digits (Eriksson). The new results are:
  - uniqueness of the maximizer;
  - the equal-scales theorem, which reduces the two-law constant to the i.i.d. one and is the technically hardest part;
  - the full classification of optimal pairs via Burchard;
  - the rigorous identification and 92-digit value;
  - the convergent iteration.
- **Significance 3/5.** It settles one (α, d) case of a natural sharp-constant question and answers JLPP's uniqueness question for maximizers. There is no closed form, and the method is perturbative and computer-assisted, with little transfer.
- **Exposition 3/5.** The paper is correct and complete but dense with tuned constants. The roadmap helps.

Each axis is ≥ 3, so the paper qualifies as a **Note**. Status stays `major-update`, gated by Lean.

## Known Limitations / Fatal Weaknesses (if any)

- The existence and Euler–Lagrange equation of the i.i.d. maximizer are due to JLPP (now credited). The 8-digit upper value is due to Eriksson.
- No closed form for u, j or c*. Global uniqueness of even solutions of u*u*u = au + b is open.
- Only (α, d) = (2, 1) is treated.
- No Lean formalization; correctness rests on the written proofs, the earlier independent referee audit of the source argument, and the certified scripts.

## Concrete Next Steps

1. Done (Round 2): fresh-context Pass-2 referee, with independent re-certification in `code/referee2_*.py`.
2. Lean 4: start with the finite scalar chains (Lemma 9 constants, κ = 0.42, Proposition 2, the Theorem 3 contraction), then the analytic lemmas.
3. Coordinator: register the slug in `build.py` `PAPER_PROBLEMS`, rebuild the site, and re-run `scripts/stamp_paper_dates.py --check`.
