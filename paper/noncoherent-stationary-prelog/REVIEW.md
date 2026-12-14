---
paper: noncoherent-stationary-prelog
editorial_status: major-update
paper_type: full-paper
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Round 2 fresh-context referee: every proof (Thms 1-2, Cors 1-3, Prop 1, Lemmas 1-9) audited line by line and no mathematical error found. The stationary transfer (order of limits, N-uniform constants, O(N log N) losses on N ~ log^2 P windows) and the average-power converse are sound. Salim-Slock PIMRC 2008 Thm 1 (eqs. (4)/(29)), bound (27) and step (26) confirmed false against the author copy. Scores C4 (Lean gate unmet) / N4 / S4 / E4; Full Paper. Held at major-update by the Lean gate and one minor citation check."
next_steps: "1. Lean 4 formalization under PaperProofs of the 17 numbered results, or demotion of unformalized items to labelled remarks (blocking, Sec. 1.6). 2. Inspect van den Essen (2000) Prop. B.2.7 directly, or replace it by a standard refined-Bezout reference after inspecting that (e.g. Fulton, Intersection Theory, Example 8.4.6); it is currently cited exactly as Koliander et al. (2014, arXiv v2, Lemma 7 proof) use it (minor). 3. Lapidoth (2005) full text: now non-blocking; Koch's 2009 thesis Sec. 4.2 (read) restates the SISO pre-log as a peak-power result and says the general pre-log is unknown, which is a faithful restatement. Read it if a legitimate route appears. 4. Optional strengthening of Prop. 1: prove I(H;Y|X) >= (RT mu - o(1)) n log P for the T-stream Gaussian input; this would refute Salim-Slock eq. (26) for every T < R, not only when T(R-T) < R. 5. Coordinator: check_papers, stamp check, build.py registration."
tags: [noncoherent-communication, mimo, simo, stationary-fading, capacity-pre-log, degrees-of-freedom, band-limited-doppler, average-power, jacobian-method]
---

# Peer Review & Editorial Ledger: `noncoherent-stationary-prelog`

## Editorial Verdict

- **Status:** **In review/revision** (`major-update`). This is Pass 0/1 (drafting and self-audit) only. The project decision is to draft first and formalize in Lean later, so the Lean gate (§1.6) blocks validation, together with a fresh-context referee pass and two residual primary-source checks.
- **Preprint category (proposed): Full-Paper Preprint.** The decision rests on contribution depth, not page count:
  - (i) The paper gives the first exact stationary pre-logs with more than one receive antenna, in two regimes. These include the complete SIMO answer for band spectra, a question the T-IT paper of Morgenshtern et al. (2013) called "elusive".
  - (ii) It extends the Koch–Lapidoth converse from peak to average power, which settles average = peak for one receive antenna.
  - (iii) It refutes a published closed form and locates the failing step precisely.
  - (iv) It introduces a reusable architecture: a quantitative Jacobian–entropy lemma, an explicit uniformly conditioned witness, and a spectral-average transfer. Together these allow a window length that grows with the SNR, which is the missing step between the block-model Jacobian method and the stationary model.

  A referee may still argue for a Note (see Strongest Case for Rejection).
- **4-axis self-scores (drafting agent; a fresh referee must rescore):**
  - **Correctness & Rigor:** `4/5`. Every step was independently re-derived while writing (see Round 1); no gap remains. Not `5/5`, because the rubric requires Lean or certified numerics for numbered results and all own results are `NONE`.
  - **Originality & Technical Novelty:** `4/5`. No stationary pre-log beyond SISO/MISO was found in the literature (searches listed below). The quantitative Jacobian lemma sharpens Koliander et al.'s qualitative Lemmas 7–9, and that is credited.
  - **Significance & Scope:** `4/5`. The paper resolves the stationary SIMO question for band spectra and the small- and large-Doppler MIMO regimes, and it corrects the literature. Only interval spectra are covered; the intermediate regime (T ≥ 2) and peak power remain open.
  - **Clarity, Conciseness & Exposition:** `4/5` (self). The source attempts scored 2/5 on exposition, and this draft was rebuilt from scratch. It has a roadmap before each proof, a comparison table and a figure, explicit constants throughout, and routine proofs (coding lemma, Jacobian lemma, witness algebra) moved to Appendices A–C.
- **Standalone compliance:** A manual read and the `check_papers.py` patterns find no repository, catalog, agent or path references in `main.tex` or `references.bib`.
- **Build check:** `python3 scripts/check_papers.py --compile noncoherent-stationary-prelog` reports no errors for this slug: 0 errors, 0 undefined references or citations, 0 overfull hboxes. `python3 scripts/stamp_paper_dates.py --check` passes. The PDF has 23 pages.

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **Narrow spectral class.** The exact results need a spectrum positive a.e. on a single interval, and the general-F question is not answered. *Response:* single-band spectra (Jakes, flat Doppler) are the physically central case, and the converse holds for every F. Section VII explains why general supports need a different transfer (O(N) loss).
2. **Gap in the middle.** For T ≥ 2 the regime 1/T − 1/R < μ < 1 − 1/R is open (Fig. 1). *Response:* this is stated plainly, and a conjecture is formulated with the obstruction to a converse identified. Both ends are exact, and the SIMO case is complete.
3. **Known tools.** The pieces are a Bessel/concavity log-det inequality, Slepian-type tone approximation, and the Morgenshtern/Koliander Jacobian method with Bézout and finite-to-one entropy. Each is "known in spirit". *Response:* their combination is not routine. The block-model proofs fix the block length and use only E log|det J| > −∞. Making the loss O(N log N) with N growing with P needs (a) a witness whose conditioning is uniform in N, which is new and not generic, since equal spectra are a measure-zero coloring, and (b) the explicit homogeneity bound. Koliander et al. explicitly list the equal-coloring case as open.
4. **Average = peak for SISO (Cor. 3) may be considered folklore.** Asyhari–Koch–Guillén i Fàbregas (2020) call it "believed", citing Lapidoth's conclusion. The novelty wording is cautious ("as far as we can tell"), and Lapidoth (2005) must be read in full before validation.
5. **Salim–Slock is a conference paper.** Refuting it alone would be thin. Here it is a corollary of the main theorems, not the contribution.

If Novelty or Significance is rescored to 3, the paper should be reclassified as a Note.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

The entry module `InfoTheory.PaperProofs.NoncoherentStationaryPrelog` passed the scoped Lake build, kernel replay, and standard-axiom guard. The spectral bounds use real frequency lifts and an explicit proof that the complex tones are invariant under integer shifts. The proofs use Mathlib and introduce no `CITED` hypotheses. The numerical sanity checks in `code/prelog_checks.py` carry no `NUMERIC` verdict.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (superadditivity) | — | `NONE` |
| Lemma 2 (coding lemma) | — | `NONE` |
| Theorem 1 (average-power converse) | — | `NONE` |
| Theorem 2 (achievability, band spectra; incl. eq. (infrate)) | — | `NONE` |
| Corollary 1 (exact pre-log at both ends) | — | `NONE` |
| Corollary 2 (stationary SIMO) | — | `NONE` |
| Corollary 3 (one receive antenna, average = peak) | — (lower bound is CITED, see below) | `NONE` |
| Proposition 1 (Salim–Slock eq. (4), (26)) | — | `NONE` |
| Lemma 3 (key log-det inequality) | `InfoTheory.PaperProofs.NoncoherentStationaryPrelog.logdetWeightBound` proves the eigenvalue Jensen and summation step from the row and column identities for the Bessel weights. The Gram operator and its spectral decomposition remain pending. | `WEAKER` |
| Lemma 4 (tone approximation) | — | `NONE` |
| Lemma 5 (conditional entropy) | — | `NONE` |
| Lemma 6 (quantitative Jacobian–entropy bound) | — | `NONE` |
| Lemma 7 (ideal witness, constant σ₀(C)) | `InfoTheory.PaperProofs.NoncoherentStationaryPrelog.witnessBlock_shift` verifies the shifted square minor index rule. `InfoTheory.PaperProofs.NoncoherentStationaryPrelog.witnessBound` derives the exact σ₀(C) estimate from the two norm bounds. The Fourier grouping and operator estimates supplying those bounds remain pending. | `WEAKER` |
| Lemma 8 (spectral-average representation), positive semidefinite comparison and entrywise bound | `InfoTheory.PaperProofs.NoncoherentStationaryPrelog.spectralAverage_covariance_le`, `InfoTheory.PaperProofs.NoncoherentStationaryPrelog.averagedTone_sub_le_sup` | `MATCH` |
| Lemma 8, Gaussian realization | `InfoTheory.PaperProofs.NoncoherentStationaryPrelog.spectralAverage_residual_factor` proves the exact matrix identity using the positive square root of the residual. The joint distribution of the independent standard complex Gaussians and the asserted law of the link remain pending. | `WEAKER` |
| Lemma 9 (good carrier) | — | `NONE` |
| Remarks 2–5, Conjecture 1 | labelled as not part of the main results | n/a |
| Input: SISO peak-power pre-log 1−μ | Lapidoth (2005), via Koch–Lapidoth ISIT'05 eq. (10) and Koch thesis eq. (4.14) | `CITED` |
| Input: MISO peak-power pre-log | Koch–Lapidoth ISIT'05 Cor. 13; Koch thesis Cor. 4.15 | `CITED` |
| Credit: peak-power bound n_R(1−μ) | Koch–Lapidoth ISIT'05 Cor. 12, eq. (31); Koch thesis Cor. 4.14, eq. (4.59) | `CITED` |
| Benchmark: Etkin–Tse lower bound | Etkin–Tse 2006 Thm. 7, eq. (28) | `CITED` |
| Benchmark: SIMO block / MIMO generic block | Morgenshtern et al. 2013 Thm. 1 eq. (10); Koliander et al. 2014 eq. (5) | `CITED` |
| Tool: Bézout bound on isolated zeros | van den Essen 2000 Prop. B.2.7 (as used in Koliander et al. Lemma 7) | `CITED` |
| Tool: area formula; Sard; Jensen's formula | Evans–Gariepy Sec. 3.3; Milnor 1965; Rudin Ch. 15 | `CITED` |
| Tool: Gaussian mixing ⇔ covariance → 0; ergodicity ⇔ continuous spectrum; products/powers of mixing maps | Cornfeld–Fomin–Sinai Ch. 14; Walters Ch. 1 | `CITED` |

The 15 own numbered results contain one exact subrow and three partial rows. Twelve numbered results remain `NONE`. The eight published-input rows retain `CITED` in the manuscript ledger.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Salim–Slock, PIMRC 2008 | Eurecom author copy (publication 2650), full text | `https://www.eurecom.eu/publication/2650/download/cm-publi-2650.pdf` | Model (1)–(3), incl. average power E‖X‖² ≤ n_t with SNR/n_t scaling, and measure-μ Doppler support; C convention (5); Thm. 1 = eq. (4); lower bound (7); decomposition (9); (10), (21)–(22) rank claims; (24); (26) and its heuristic; (27)–(29). Values: eq. (4) gives 1−μ for n_t=1 and 4/3 at (2,3,1/6). |
| Morgenshtern et al., IEEE T-IT 59(7) 2013 | arXiv:1204.2775v2 (2 Mar 2013) | `https://arxiv.org/abs/1204.2775v2` | Sec. I ("capacity pre-log is known only in the SISO [8] and MISO [9, Thm. 4.15] cases … seems elusive"); eq. (1); Thm. 1 / eq. (10) with Property (A); conclusion (stationary case open). Journal metadata via Crossref (pp. 4213–4229). |
| Koliander et al., IEEE T-IT 60(12) 2014 | arXiv:1310.2490v2 (5 Nov 2014) | `https://arxiv.org/abs/1310.2490v2` | Abstract; eq. (5) with conditions T < N/Q and R ≥ T(N−1)/(N−TQ); Sec. I-B (equal Z open); Sec. I-D (Bézout, finite-to-one entropy, subharmonic); Lemmas 7, 8, 9; Sec. VII (equal colorings open, stationary models future work). Journal pages via web search (7760–7781). |
| Koch–Lapidoth, ISIT 2005 | ETH ISI archive copy | `https://www.isiweb.ee.ethz.ch/papers/arch/tkoch-alap-2005-2.pdf` | Eq. (9)–(10) (SISO pre-log under peak power); Cors. 11–13 (eqs. (30)–(32)). Pages 661–665 via Crossref. |
| Koch, PhD thesis, ETH 2009 | Author-page PDF | `https://www.tsc.uc3m.es/~koch/files/Koch_PhDThesis.pdf` | Sec. 4.6: eq. (4.13)–(4.14), Thm. 4.13 (peak), Cor. 4.14 eq. (4.59), Cor. 4.15 eq. (4.60). "Diss. ETH No. 18339" taken from Morgenshtern et al.'s reference list. |
| Etkin–Tse, IEEE T-IT 52(4) 2006 | Published version (author-page mirror) | `https://shiftleft.com/mirrors/www.hpl.hp.com/personal/Raul_Etkin/papers/highSNR_IT06.pdf` | Sec. VI-A, Thm. 7, eq. (28): a lower bound only, with min(n_t,n_r) antennas. The formula symbols were lost in text extraction; the form min(n_t,n_r)(1 − min(n_t,n_r)μ) is confirmed by Salim–Slock eq. (7) and Asyhari et al. eq. (23). |
| Asyhari–Koch–Guillén i Fàbregas, Entropy 22(9):971, 2020 | Published (MDPI open access) | `https://www.mdpi.com/1099-4300/22/9/971` | Sec. 3, eqs. (21)–(24); "To the best of our knowledge, the capacity pre-log of MIMO fading channels is unknown"; "It is believed that the two pre-logs are in fact identical (see the conclusions in [3])". |
| Koch–Lapidoth, "Gaussian fading is the worst fading" | arXiv:cs/0601009v2 | arXiv | Abstract and Sec. I: peak-power SISO only. Checked for novelty of Cor. 3; not cited. |
| Lapidoth, IEEE T-IT 51(2) 2005 | **Not read in full.** No legitimate full-text route found (ETH Research Collection is metadata only; a third-party copy of unclear provenance was not used). | — | Statement used only through faithful restatements: Koch–Lapidoth ISIT'05 eq. (10), Koch thesis eq. (4.14), Asyhari et al. eq. (21) and text. Round 2: downgraded to non-blocking. Koch thesis Sec. 4.2 (read) restates it as a peak-power result and says the general pre-log is unknown. |
| Round 2 additions | Koch thesis (author PDF), Secs. 4.2 and 4.6, App. B.3; Koliander et al. arXiv:1310.2490v2, proof of Lemma 7, Step (ii-b); Asyhari et al. arXiv:1103.0205v2 (ISIT 2011); Koch–Kramer arXiv:1108.2187v2, Sec. II; Salim–Slock author copy (re-read) | URLs as above; arXiv | (4.4), (4.13)–(4.14), Thm. 4.13 proof (peak-power route); the "weak Bézout [16, Prop. B.2.7]" usage; the "believed identical" sentence; average-power remark limited to fading-number results; SS eqs. (2), (4), (22), (24), (26), (27), (29). |
| Liang–Veeravalli, Zheng–Tse, Marzetta–Hochwald, Telatar, Lapidoth–Moser | Bibliographic data cross-checked against the reference lists of Morgenshtern et al. and Koliander et al. and Crossref | — | Cited only for standard background statements (1 − Q/L; M*(1 − M*/L); coherent bound; log log growth). |
| van den Essen 2000, Prop. B.2.7 | Not read; cited as used in Koliander et al., Lemma 7 | — | Bézout bound for isolated zeros. Round 2: the usage was confirmed in Koliander et al. v2 (Lemma 7, Step (ii-b)); direct inspection of the book is still pending (minor). |
| Ngo–Yang–Guillaud, arXiv:2009.11556; Karzand–Zheng, arXiv:1401.2169 | arXiv abstracts | arXiv | Novelty search (block models only). Karzand–Zheng is cited for the Grassmannian heuristic. |
| Salim–Slock SPAWC 2007 (Eurecom 2226) and Eurecom 2366 | Author copies, abstracts and introductions | eurecom.fr | Earlier pilot-based MIMO pre-log claims; not cited. Their formula min(M,N)(1 − M/D) is of the same Etkin–Tse type. |

**Searches (2026-12-13).**
- Stationary noncoherent SIMO/MIMO pre-log with band-limited Doppler, 2014–2026.
- Follow-ups by Koliander, Riegler, Durisi and Koch.
- The Asyhari et al. reference trail.

No stationary SIMO or MIMO pre-log beyond SISO/MISO was found, and no average-power version of the n_R(1−μ) converse.

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

- **Sources.** The paper is drafted from three source write-ups:
  - the original proof (converse; banded witness; transfer sketch);
  - a follow-up with the tone witness, the multi-band sketch and the conjecture;
  - a referee report that confirms the transfer, with a self-contained quantitative Jacobian lemma, explicit constants and six presentation repairs.

  The referee's correction is adopted: the original source does cite Morgenshtern et al.
- **Mathematical correctness.** Every step was re-derived while writing. Gaps and imprecisions found and fixed:
  1. **Range of m.** The sources state max over 1 ≤ m ≤ T. The banded witness needs q = R − m ≥ 1, so Theorem 2 is stated for m ≤ min{T, R−1}. The case m = R (only relevant when T ≥ R) is a labelled remark (d = 0, diagonal C).
  2. **Witness constant.** "Generic C" is replaced by an explicit admissibility condition: all shifted-band square minors C[𝒞+t, 𝒞] are nonsingular. Their nonvanishing is proved by the diagonal monomial. The constant is σ₀(C) = min{s₁/(2(‖C‖_F+1)), 1/2}, and ‖C‖_F replaces the source's max column sum, which did not bound the operator norm as written. The group decomposition and the matching i ↦ i+t (both cases A₀ ≥ 0 and A₀ < 0) were re-verified.
  3. **Conditional entropy.** Restated for any input on m antennas with E‖X‖² ≤ NP. The residual term is NPδ² (the sources had P·P⁻⁴/2 for the specific input). Fischer + AM-GM + log(1+t) ≤ t are made explicit.
  4. **Tone lemma.** Added the requirement ε ≤ (1−μ)/2, needed for the retained-frequency count and for |cos| ≤ cos πε, and the explicit count (μ+2ε)M + 1.
  5. **Branch entropy (Lemma 6(c)).** Proved by a log-sum inequality fiberwise plus the area formula, instead of an identity involving a conditional discrete entropy. This avoids measurability issues. The step "J(·,c) ≢ 0 for a.e. c" is derived from E log|J| > −∞ and Fubini.
  6. **Transfer.**
     - Perturbation bound made explicit: ‖Δ‖ ≤ πN⁻³(‖C‖_F + √(RN)).
     - Normalisation: σ_min(Λ) ≥ N⁻².
     - ‖γ₀‖² ≤ mN + ‖C‖²_F N⁵, giving c₁N log N with exponent 9.
     - The carrier lemma gives explicit ε_N = (1+1/N) Leb(A_N)^{1/2}/ℓ.
     - The non-kept witness index j = d is explained.
  7. **Coding lemma.** Integrability of the block information density is proved. Ergodicity follows from Gaussian mixing (Riemann–Lebesgue), the N-step shift, products and Birkhoff. A per-codeword power expurgation is added, so the results hold under both power-constraint conventions. Padding handles other blocklengths.
  8. **Salim–Slock.**
     - The (26) contradiction, I(H;Y) ≥ Rμ vs T(R−T)μ, needs T(R−T) < R. It is stated only under that hypothesis, e.g. T = 1 or (2,3); the source phrasing was more general.
     - Eq. (4) coincides with the true pre-log at isolated μ > 1/2 (e.g. R = 2, μ = (1+√(1/2))/2), so "Theorem 1 is false" is stated for the small-Doppler regime, where it fails at every μ.
     - Added: for T = R = 1 and μ > 1/2, eq. (4) exceeds the converse.
     - The convention issue (C_I vs operational) is handled through Lemma 1.
  9. **Theorem 1 constants** recomputed: C(P) ≤ R(1−Leb S_c) log(1+P) + log(1+log(1+P)) + R log(e/c) + 1.
  10. **Corollary 3** needs ergodic fading (F without atoms), as in Koch's hypotheses; this is stated.
- **Novelty & literature check.** See the log above. Cor. 3 novelty is worded cautiously pending Lapidoth (2005).
- **Standalone & formatting.**
  - IEEEtran 12pt onecolumn, no amsthm.
  - The abstract is a single paragraph (249 words) with no displayed equations and no citations.
  - IEEEkeywords present; \thanks and Acknowledgment metadata follow the exemplar pattern.
  - The formal-verification status is stated as "Lean 4 formalization pending".
  - The sanity-check code is mentioned in one paragraph as illustrations only.
- **Bibliography.** IEEE-abbreviated, with complete fields where available. PIMRC 2008 location (Cannes, France, 15–18 Sep. 2008) confirmed by web search; Durisi–Morgenshtern–Bölcskei (2012) and Cover–Thomas were dropped as uncited. Every entry is cited.

### Round 2 — fresh-context referee (2026-12-13, independent agent; did not draft the paper)

**Disposition.** `major-update`, recommended type **Full Paper**. The only blocking item is the Lean gate. No mathematical error was found.

**Scores (T-IT bar).**

| Axis | Score | Reason |
|---|---|---|
| Correctness & Rigor | 4/5 | No gap after a line-by-line audit. Not 5 because all 17 numbered results are `NONE` under §1.6. |
| Novelty | 4/5 | These are the first exact stationary pre-logs with R ≥ 2, together with the average-power version of the Koch–Lapidoth converse. The searches below found no prior statement of either. |
| Significance | 4/5 | Settles the stationary SIMO question that Morgenshtern et al. (2013) call "elusive", for band spectra. Settles average = peak for R = 1, which Asyhari–Koch–Guillén i Fàbregas (2020) and Koch (2009, Sec. 4.2) leave open. Corrects a published closed form. |
| Exposition | 4/5 | Has a roadmap, a comparison table, a figure, and routine proofs in appendices. 23 pp. at 12pt single column is proportionate; nothing needs moving. |

**Strongest case for rejection.**
- The exact answers cover only single-band spectra and the two extreme regimes. The achievability uses Gaussian inputs, so peak-power MIMO stays open.
- Each ingredient is short:
  - the converse is a Bessel-plus-concavity log-det inequality with a standard binning step;
  - the new Jacobian step is Jensen's formula applied to a homogeneous polynomial;
  - the witness is an explicit banded Fourier construction.
- A strict AE could therefore call the paper a clever assembly rather than a new theory.

I do not find this fatal:
- The pieces are needed together, with N-uniform constants, to reach growing windows. No prior work does this.
- The results answer questions stated as open in two T-IT-level sources.

If a later referee rescores Novelty or Significance to 3, reclassify as a Note.

**Drafter-flagged items.**

1. **Lemma 6(c): area formula and nondegeneracy for a.e. c.** Correct.
   - Regular values are co-null by Sard. Preimages of regular values are isolated, so their number is at most 2^D by Bézout. The density formula and the fiberwise log-sum step are right.
   - One gap in rigor: absolute integrability of −q log q under the area formula was not stated.
   - *Fixed in main.tex.* Step (d) now records E|log|J(Γ)|| < ∞, since log⁺|J| is integrable for a polynomial. Fubini then gives J(·,c) ≢ 0 and E|log|J(V,c)|| < ∞ for a.e. c, which makes every integral in (c) absolutely convergent.
2. **Carrier lemma (Lemma 9) and group decomposition (Lemma 7).** Both correct; re-derived independently.
   - Lemma 9: Lebesgue differentiation gives Leb(A_N) → 0. A union bound handles the q+1 witness tones, and Markov's inequality handles the bad count. ε_N is explicit.
   - Lemma 7, both cases A₀ ≥ 0 and A₀ < 0 checked:
     - every unoccupied equation stays in its segment;
     - the groups partition the unknowns and the equations;
     - |ℛ_s| ≥ |𝒞_s| follows from L ≥ Rb;
     - 𝒞_s + t ⊂ ℛ_s with t ∈ [0,q];
     - admissible minors are generic by the diagonal monomial.
   - Numerically confirmed for (m,R) ∈ {(1,2),(1,4),(2,3),(2,5),(3,4),(3,6)}, b ∈ {1,2,3}, L ∈ {Rb, Rb+1, Rb+b−1, 2Rb+1}. σ_min was identical across all N and always at least σ₀(C) (`code/referee2_checks.py`, part A).
3. **Corollary 3 (average = peak for R = 1).** Correct.
   - The cited results (Koch 2009, Cor. 4.15, read) assume spatially independent, stationary and ergodic fading, which matches the hypothesis "F has no atoms".
   - Koch's thesis (4.4) identifies capacity with lim (1/n) sup I for this model, so the operational reading is consistent.
   - Novelty wording: Koch (2009, Sec. 4.2, read) says "The pre-log for general MIMO fading channels is unknown. It was computed under a peak-power constraint for the SISO Gaussian case". Asyhari–Koch–Guillén i Fàbregas (ISIT 2011 version arXiv:1103.0205v2, read; same sentence as in the Entropy 2020 version) say "It is believed that the two pre-logs are in fact identical".
   - Koch–Kramer (arXiv:1108.2187v2) say their results extend to average power, but those are fading-number results for regular fading, not pre-logs.
   - The cautious "as far as we can tell" wording is appropriate and needs no change.
4. **van den Essen Prop. B.2.7.** Located as used: Koliander et al. (arXiv:1310.2490v2), proof of Lemma 7, Step (ii-b), invoke "a weak version of Bézout's theorem [16, Prop. B.2.7]" for the number of isolated zeros of degree-2 polynomial systems. That is exactly how the paper uses it. The book itself was not accessible, so this is listed as a minor next step.
5. **Lapidoth (2005).** No legitimate full text was found. The only copy is on a third-party aggregator (typeset.io) and was not used. Koch's thesis restatement (read in full for Secs. 4.2 and 4.6 and App. B.3) is faithful, so this is downgraded to non-blocking. App. B.3 also confirms the drafter's barrier claim: the Koch–Lapidoth converse goes through the peak-power bound of Thm. 4.2 (noisy prediction error at SNR = A²/σ²).

**Line-by-line audit.** OK unless stated otherwise.
- **Lemma 1.** Chain rule, independence, stationarity and Fekete.
- **Lemma 2.**
  - The information density is integrable.
  - The block process is mixing: Riemann–Lebesgue, then Gaussian mixing, then the N-step shift and products.
  - The threshold decoder satisfies E[∏ e^ι | Y] = 1.
  - Expurgation by the 3×-mean Markov argument, and padding.
- **Theorem 1.**
  - The coherent bound via a rank-T AM-GM step.
  - Lemma 3 via the Fredholm identity and Bessel's inequality. Jensen's inequality is used with the leftover weight placed at 0, and Σ_j ω_kj = Leb(S) because a_k ∈ V.
  - The binning bound with E[|Y_k(r)|² | B_k] < e^{B_k+1}, the geometric maximum-entropy bound, and Jensen.
  - Constants recomputed: R log(e/c) + 1 + log(1 + log(1+P)). Correct.
  - Limits: P → ∞ first, then c ↓ 0, with Leb(S_c) ↑ μ by monotone convergence.
- **Lemma 4.**
  - The binomial window has flat top on [a, a+N−1] and |ĝ| ≤ (N+a)|cos πν|^a.
  - The count |𝒫| ≤ (μ+2ε)M + 1 is valid for ε ≤ (1−μ)/2. Also checked numerically on 20,000 random instances with 0 violations.
- **Lemma 5.**
  - Fischer's inequality, AM-GM on W(x), and log(1+t) ≤ t on the complement.
  - tr K_x = ‖x‖² from the unit diagonal of T_N(F).
  - Residuals are independent across i and zero-mean, so the cross terms vanish.
  - δ ≤ (N+a)P⁻³ ≤ P⁻², so the residual term is RNP⁻³.
- **Lemma 6.**
  - (a)–(b): unitary split, dropping the noise, and the complex scaling Jacobian ρ^D.
  - (c): see item 1.
  - (d): J is homogeneous of degree D. The t^D coefficient is J(γ₀)/‖γ₀‖^D. Jensen's formula with the rotation-invariant t gives E log|t − r| ≥ −γ_E/2, and |det Q*J₀| = ∏σ_l.
  - Monte Carlo (part D): the bound holds with a wide margin.
- **Lemmas 8–9 and the completion.**
  - The Cauchy–Schwarz domination is correct, and the entrywise error is πN⁻³.
  - At the witness, H^{(r,i)} = c_ri a_{(r−i)b}. The index j = d is used but not kept, which is legitimate.
  - Λ-normalization: the columns match Ω𝒥_𝒢 exactly.
  - ‖Δ‖ ≤ πN⁻³(‖C‖_F + √(RN)). The input block uses Cauchy–Schwarz over i; the fading block uses the Frobenius norm.
  - σ_min(Λ) ≥ N⁻², ‖γ₀‖² ≤ mN + ‖C‖²_F N⁵, and hence 2 log(s/‖γ₀‖) ≥ −9 log N − O(1).
  - D ≤ RN, because Rmd < qN.
  - Part C confirms with true spectral averages of a non-flat density: ‖Δ‖ ≤ 7.4·10⁻⁴, far below the bound, and σ_min unchanged to 4 digits.
- **Order of limits in Theorem 2.**
  - β, ε, η and C are fixed while P → ∞. N_P does not depend on them, and θ = θ(N) exists for large N.
  - Every loss divided by N log P vanishes: (N log N)/(N log P), a/N, ε_N, and log(1+NP)/log P − 1.
  - Then ε ↓ 0 and β ↑ min{μ, q/(mR)}.
  - When R(1 − mμ) < 0 the bound is vacuous but still true.
- **Corollaries 1–2.** The algebra is correct, including m ≤ min{T, R−1}.
- **Proposition 1.**
  - The identity I(H;Y) = I(X;Y) − I(X;Y|H) + I(H;Y|X) holds.
  - I(X;Y|H) = n I(X₀;Y₀|H₀) for i.i.d. input given H.
  - The lower bound on I(H;Y|X) via (eq:condent) and E log‖U₀‖² > −∞.
  - The C_I convention is handled through Lemma 1.

**Salim–Slock (PIMRC 2008, Eurecom author copy 2650, re-read in full).** Model: (1) with √(SNR/n_t) scaling and a *per-symbol* constraint (2) E‖X[k]‖² ≤ n_t, average power. The following fail:

| Item | Statement | Why it fails |
|---|---|---|
| (a) Thm. 1 = eq. (4) = eq. (29) | pre-log is k(1−kμ), k = min(n_t, n_r, 1/(2μ)) | false for every μ ∈ (0, 1/T − 1/R], T < R; e.g. 4/3 vs. 2 at (2,3,1/6) |
| (b) Upper bound (27) | pre-log ≤ min(n_t,n_r)[1 − min(n_t,n_r)μ] | same counterexample; for SIMO it gives 1 − μ < min{1, R(1−μ)} |
| (c) Step (26) | I(H;Y) ≤ nμn_t(n_r−n_t) log SNR | violated, by (eq:IHY), whenever T(R−T) < R |
| (d) Steps (22)/(24) as statements for every input, when n_t ≥ 2 | rank count nn_tμ, and I(Y;H\|X) evaluated as nn_rn_tμ log SNR | an input using one antenna gives at most (R(μ+2ε)+o(1))N log P (new Remark 2, second point) |

- (b): their own text for n_r ≥ n_t combines (24) and (26) into n_t − μn_t².
- (d) is new in this round.
- At T = R = 1 and μ > 1/2, (4) gives 1/(4μ), which exceeds their own (27) and Theorem 1. The paper's remark records this.
- The paper's wording is factual and respectful ("incorrect", "the error lies in the upper bound").

**Fixes applied this round.**
1. Lemma 6(d)/(c): integrability sentence (item 1).
2. Prop. 1 proof: states that the input meets the *per-symbol* constraint [SS08, eq. (2)], since E‖X_k‖² = P/2 for every k.
3. Remark after Prop. 1: "Two" points became "Three". The added point is item (d) of the Salim–Slock table above, with the bound proved by Lemmas 4–5 with m = 1.
4. `code/prelog_checks.py`: lemma numbers in the docstring and printout corrected to the paper's numbering (witness = Lemma 7, key inequality = Lemma 3, tones = Lemma 4). Output regenerated.
5. Added `code/referee2_checks.py` and its output (independent checks A–F), and listed them in README.

The paper was recompiled with `check_papers.py --compile noncoherent-stationary-prelog`: no errors, undefined references or overfull boxes for this slug, and 23 pp. `stamp_paper_dates.py --check` returned rc 0.

**Standalone and format.** OK:
- no leakage terms, no amsthm and no \tableofcontents;
- all 21 bib entries are cited;
- the abstract is 249 words, with no equations or citations;
- IEEEkeywords, \markboth, \thispagestyle{plain}, \thanks metadata and the Alphabet disclaimer are present;
- the Lean status is disclosed honestly ("pending").

**Further literature searched (2026-12-13).**
- Stationary SIMO/MIMO pre-log with band-limited Doppler, 2008–2026.
- Average-power pre-log for stationary Gaussian fading.
- Koch–Kramer (relay; arXiv:1108.2187v2).
- Durisi–Morgenshtern–Bölcskei (arXiv:1107.2527; continuous-time, introduction only).
- Karzand–Zheng (arXiv:1401.6512, abstract only; correlatively changing model).
- Dörpinghaus et al. (block).

None gives a stationary pre-log beyond SISO/MISO, or an average-power version of the R(1−μ) bound.

One optional context point: Koliander et al. note that Liang–Veeravalli (2004) treat the equal-coloring MIMO block model with a lower bound that is tight only for a single antenna. The paper could mention this next to its equal-coloring remark.

**Remaining issues.** Lean gate (blocking); van den Essen inspection (minor); optional Prop. 1 strengthening; optional Liang–Veeravalli remark.

## Known Limitations / Fatal Weaknesses (if any)

- Only single-band spectra on the achievability side. The general-F pre-log is open.
- The intermediate regime 1/T − 1/R < μ < 1 − 1/R is open for T ≥ 2 (Conjecture 1).
- Under a peak-power constraint, Theorem 2 is not established (Gaussian inputs); the MIMO exact values are therefore average-power statements.
- The Lean gate is not met; the analytic tools involved are far from the present formal lemma base.

## Concrete Next Steps

1. Fresh-context adversarial referee pass (Round 2) per §3.
2. Read Lapidoth (2005) in full through a legitimate route; confirm the peak-only scope and the C_I convention.
3. Check van den Essen (2000) Prop. B.2.7.
4. Lean 4 formalization under PaperProofs, or demotion per §1.6.
5. Coordinator: kernel re-checks (when Lean exists), `stamp_paper_dates.py --check`, `check_papers.py --compile noncoherent-stationary-prelog`, build.py registration (category `channel-capacity` is an existing label).

## Erratum log

- 2026-12-13 (claude-opus-pr-triage, issue #31): the abstract was written in plain ASCII, so the PDF printed "minT, R(1-mu)", "minm, R(1-m mu)" and "min1, R(1-mu)" (LaTeX dropped the braces) and "mu" as a word. Rewrote the math in inline math mode. Also qualified "strictly above the single-antenna value" with $0<\mu<1$ (at $\mu\in\{0,1\}$ both values coincide). No change to any result. `scripts/check_papers.py` now rejects bare braces, Greek-letter words and ASCII math in abstracts.
