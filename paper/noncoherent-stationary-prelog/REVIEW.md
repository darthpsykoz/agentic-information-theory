---
paper: noncoherent-stationary-prelog
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Pass 0/1 draft. Every proof re-derived while writing and no mathematical gap found. The paper gives an average-power converse min{T,R(1-mu)} for every spectrum and achievability max_m min{m,R(1-m mu)} for band spectra. It obtains exact stationary MIMO pre-logs at small and large Doppler, the SIMO pre-log min{1,R(1-mu)}, average=peak for one receive antenna, and a precise refutation of Salim-Slock 2008 Thm. 1. Self-scores C4/N4/S4/E4; proposed Full Paper. Held at major-update by the Lean gate (all 17 own numbered results NONE), a fresh-context referee pass, and two unread primary sources (Lapidoth 2005 full text; van den Essen Prop. B.2.7)."
next_steps: "1. Fresh-context adversarial referee pass (Round 2), with priority on Lemma 6 (area formula, regular values, integrability in step (c)), Lemma 9 (choice of carrier), Lemma 7 (group decomposition) and the reading of Salim-Slock eq. (26) used in Prop. 1. 2. Read Lapidoth (2005) in full via a legitimate route and confirm (i) the SISO pre-log is proved under peak power only, (ii) the conclusion only conjectures average=peak, and (iii) the C_I convention; this is needed for Corollary 3's novelty wording. 3. Check van den Essen (2000) Prop. B.2.7, currently cited through Koliander et al. (2014). 4. Optionally confirm theorem numbering in the journal versions of Morgenshtern et al. (2013) and Koliander et al. (2014) (arXiv v2 read). 5. Lean 4 formalization under PaperProofs of the numbered results, or demotion of unformalized items to labelled remarks; the analytic tools (area formula, Bezout, Gaussian mixing) are outside the current lemma base. 6. Coordinator: stamp check, check_papers, build.py registration."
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

No Lean formalization exists yet (project decision: draft first). `NONE` marks the paper's own results, and `CITED` marks published inputs used in proofs. No result relies on numerics: `code/prelog_checks.py` contains sanity checks only, so there are no `NUMERIC` rows.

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
| Lemma 3 (key log-det inequality) | — | `NONE` |
| Lemma 4 (tone approximation) | — | `NONE` |
| Lemma 5 (conditional entropy) | — | `NONE` |
| Lemma 6 (quantitative Jacobian–entropy bound) | — | `NONE` |
| Lemma 7 (ideal witness, constant σ₀(C)) | — | `NONE` |
| Lemma 8 (spectral-average representation) | — | `NONE` |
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

Counts: 17 own numbered results, all `NONE`; 8 cited-input rows, all `CITED`; 0 `NUMERIC`.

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
| Lapidoth, IEEE T-IT 51(2) 2005 | **Not read in full.** No legitimate full-text route found (ETH Research Collection is metadata only; a third-party copy of unclear provenance was not used). | — | Statement used only through faithful restatements: Koch–Lapidoth ISIT'05 eq. (10), Koch thesis eq. (4.14), Asyhari et al. eq. (21) and text. **Blocking item 2.** |
| Liang–Veeravalli, Zheng–Tse, Marzetta–Hochwald, Telatar, Lapidoth–Moser | Bibliographic data cross-checked against the reference lists of Morgenshtern et al. and Koliander et al. and Crossref | — | Cited only for standard background statements (1 − Q/L; M*(1 − M*/L); coherent bound; log log growth). |
| van den Essen 2000, Prop. B.2.7 | Not read; cited as used in Koliander et al., Lemma 7 | — | Bézout bound for isolated zeros. **Blocking item 3.** |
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

### Round 2 (pending, independent fresh-context referee)

- To do: an independent line-by-line audit, with special attention to the items in `next_steps`.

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
