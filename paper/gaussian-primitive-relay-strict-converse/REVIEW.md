---
paper: gaussian-primitive-relay-strict-converse
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Note track. Fresh-context Pass 2 (2026-12-13) re-derived every step of Lemmas 1-9, Propositions 1-2, Theorems 1-2 and Corollary 1, re-ran both interval programs (byte-identical output) and audited their bin checks and rounding directions: no mathematical error found. Fixed a misattribution (the EGN Lemma 1 coincidence is with the Wu-Barnes-Ozgur ISIT 2017 asymmetric bound; WBO 2019 is the equal-noise case), the BWO theorem number for the conditional coupling, an implicit disintegration step in Lemma 1, and an upward-rounded margin in Section I. Referee scores C4/N4/S3/E4. Held at major-update only because the analytic lemmas have no Lean backing (Sec. 1.6 gate)."
next_steps: "(1) Lean 4 PaperProofs module for the analytic chain, or an explicit editorial ruling for this computer-assisted Note: easiest first are Lemma 9 (field identities), Lemma 2 consequence, Lemma 8 (finite-support Gibbs plus convexity), Proposition 1 given the lemmas, and the Theorem 1 epsilon-limit logic; the measure-theoretic transport steps (Lemmas 1, 4, 7) are the hard part. (2) Optional: cite J. Liu, Minoration via mixed volumes and Cover problem (published version) and Wu-Ozgur, Cut-set bound is loose for Gaussian relay networks, after checking the published versions. (3) Coordinator: stamp_paper_dates --check, check_papers --compile, register slug, rebuild site."
tags: [relay-channel, primitive-relay-channel, gaussian-channel, converse, cutset-bound, optimal-transport, i-mmse, covers-relay-problem, certified-computation]
---

# Peer Review & Editorial Ledger: `gaussian-primitive-relay-strict-converse`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after drafting Pass 0/1 and the Round 2 fresh-context referee pass; blocked only by the Lean gate.
- **Preprint category:** `Note Preprint`. The contribution is one focused qualitative theorem (the strengthened cutset bound is never tight off the DF regime) with a reusable stability method and certified quantitative margins at nine points. It does not determine the capacity anywhere, and the margins are 1e-7 to 5e-5 bits, so it is not a Full Paper by contribution depth.
- **Round 2 fresh-context referee scores (2026-12-13):** Correctness 4/5 (no error found; Lean gate unmet), Novelty 4/5, Significance 3/5, Exposition 4/5; disposition `major-update`, Note track. Details in Round 2 below.
- **4-axis self-scores by the drafting agent (not a referee verdict):**
  - **Correctness & Rigor:** `4/5`. Every step was re-derived while drafting (log below). Both certificates were re-run and reproduce. Not `5/5` under §1.6: the analytic lemmas are proved only in the text.
  - **Originality & Technical Novelty:** `4/5`. No published outer bound strictly below `C_EGN` for this channel was found (searches below). The transport–I-MMSE integral inequality (Lemma 4), the synthetic observation with exact conditional independence (Lemma 6), and the MMSE cost bound plus exact unbiasedness are new as far as we could determine. Each is elementary once stated.
  - **Significance & Scope:** `3/5`. It settles a natural question that the EGN/WBO line leaves open (is the strengthened cutset bound ever the capacity?) on the entire non-DF regime. Against this, the margins are tiny, and the method is perturbative and cannot give a macroscopic gap (Section VI).
  - **Clarity, Conciseness & Exposition:** `4/5`. Section I answers the four positioning questions with a comparison table. The converse is presented as nine short lemmas, one proposition and two theorems. Algebra and certificate mechanics are in the appendices. About 13 pages single-column.
- **Standalone compliance:** no repository paths, internal file names, agent names or catalog language in `main.tex` / `references.bib`. The code is referred to only as "supplementary verification code". The script docstrings were edited to reference the paper rather than internal files.
- **Build check:** `python3 scripts/check_papers.py --compile gaussian-primitive-relay-strict-converse`: no errors for this slug (0 undefined references/citations, 0 overfull hboxes). See Round 1.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Size of the effect.** The benchmark improvement is 3.4e-5 bits, and the margins fall to 1.8e-7 bits at (10,10,10). A referee could call this "strictness by compactness": it shows the bound is not the capacity but says nothing about where the capacity is. The benchmark interval is still 0.0746 bits wide.
- **No structural insight into optimal schemes.** The contradiction is between a virtual extremizer and an emulated channel. It does not suggest a better scheme or a better single-letter bound.
- **Trust base.** The analytic chain is long (conditional transport with measurable selection, an iterated split coupling with a `K → ∞` limit, KL chain rules, a trial decoder), and none of it is machine-checked.
- **Why it is (probably) overcome for a Note.** (a) The question "is `C_EGN = C_WBO` the capacity at some non-DF point?" is natural and open in the published literature since 2019/2022, and the answer "never" is a clean qualitative statement on the whole regime, not a point evaluation. (b) The proof isolates a reusable principle: near-equality in a Gaussian transport bound forces dimension-free near-Gaussianity (Lemma 4), and exact conditional independence then makes a synthetic observation affordable. (c) The certified numbers make the statement concrete and are re-certified by two independent programs. If a referee scores Novelty or Significance `<= 2`, the honest fallback is archival with the result kept in the attempt log.
- **Loophole risk.** None of the degenerate kind. The theorem holds for every block length, every finite input law on the power ball and every measurable relay map, on the open non-DF regime. The per-codeword versus average-power distinction is handled in Remark 2 by a standard expurgation-plus-concavity argument.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (Gaussian coupling with correlation `e^{h_n}/sqrt(2πe)`; conditional version) | cited form of Bai–Wu–Özgür 2023 Thm. 2.1; short proof in text via scaled Talagrand + measurable selection (Villani Cor. 5.22) | `CITED` + `NONE` (Lean queue) |
| Lemma 2 (monotonicity of the Gaussian information deficit) | none; proof in text (I-MMSE + linear-estimator MMSE bound + degradation) | `NONE` (Lean queue) |
| Lemma 3 (pinning: `d_min ≤ d ≤ k ≤ min(1,k_max)`, information pinning) | none; proof in text (follows the auxiliary construction of Bai–Wu–Özgür Lemma 4.1) | `NONE` (Lean queue) |
| Lemma 4 (transport–I-MMSE inequality) | none; proof in text | `NONE` (Lean queue) |
| Lemma 5 (a priori bounds on `m`, `L`) | none; proof in text | `NONE` (Lean queue) |
| Lemma 6 (conditional independence, unbiasedness, MMSE cost of `B`) | none; proof in text. Numerical sanity checks only: `code/orthogonality_toy_binary.py`, `code/orthogonality_toy_3pt.py` (not proofs) | `NONE` (Lean queue) |
| Lemma 7 (emulated Gaussian channel) | none; proof in text | `NONE` (Lean queue) |
| Lemma 8 (trial decoder) | none; proof in text | `NONE` (Lean queue) |
| Proposition 1 (per-SNR test) | none; combination of Lemmas 2, 3, 6–8 | `NONE` (Lean queue) |
| Theorem 1 (strictness on the whole non-DF regime) | none; proof in text from Proposition 1, Lemmas 4–5, 9 | `NONE` (Lean queue) |
| Remark 1 (closed form of `Δ*`) | follows from Lemma 9; float sanity check `code/delta_star_check.py` | (remark) |
| Theorem 2 (certified margins, Table II) | `code/converse_certificate.py` + `code/ivdec.py` (80-digit directed-rounding decimals), independently `code/independent_interval_check.py` (exact rationals rounded outward to 2^-220). Conditional on the `NONE` rows above. | `NUMERIC` |
| Proposition 2 (benchmark RPC rate ≥ 0.632871 bits) | achievability: EGN achievable-rates Thm. 3, eqs. (8)–(9), with `U = Q` (cited); value: `code/rpc_lower_bound_certificate.py` and `code/independent_interval_check.py rpc` | `CITED` + `NUMERIC` |
| Corollary 1 (benchmark interval) | Theorem 2 + Proposition 2 | `NUMERIC` (conditional as above) |
| Lemma 9 (algebraic identities) | none; hand proof in Appendix A; exact rational spot checks in `code/delta_star_check.py` (216 triples) and re-derived symbolically by hand while drafting | `NONE` (Lean queue; easy target) |
| Remark 2 (average power constraint) | standard argument, not a numbered result | (remark) |

### Reproduction commands and runtimes (run by the drafting agent on 2026-12-13, Apple Silicon, CPython 3)

Run from `paper/gaussian-primitive-relay-strict-converse/code/`:

| Command | Output (key lines) | Wall time |
|---|---|---|
| `python3 converse_certificate.py` | nine lines `INTERVAL CERTIFIED`; benchmark: `eps=2.38e-05 nats ... sum>=1.930327e-4 vs delta<=1.904049e-4 (289 bins)` | 92 s |
| `python3 independent_interval_check.py` | `RPC on/off rate >= 0.6328717 bits`; nine lines `CERTIFIED`; benchmark: `sum>=1.932903e-04 delta<=1.904049e-04 bins=388` | 7.4 s |
| `python3 rpc_lower_bound_certificate.py` | `RPC rate (bits) : [6.328711922136e-1, ...]`; `CERTIFIED: R_RPC >= 0.632871 > R_CF <= 0.631517 bits` | < 1 s |
| `python3 delta_star_check.py` | `max relative |brute - closed form| = 4.12e-11; min Delta* = 1.014e-06 (>0)`; `exact identities on 216 rational triples: True` | ~10 s |
| `python3 orthogonality_toy_binary.py` | `E[X (Dhat - D)] ≈ -6.7e-17`; control `E[X D] = 0.570` | ~5 s |
| `python3 orthogonality_toy_3pt.py` | `max |E[Dhat|X,J,A] - D| = 7.0e-10`; control `4.62` | ~10 s |

The outputs in `code/*.out.txt` were regenerated by these commands and match the earlier attempt-level outputs byte for byte in all certified numbers.

Uncertified exploration quoted in Section VI ("2.39–2.42e-5 nats"): `search_eps(1,1,1, grid(T,300,p))` from `converse_certificate.py` in floating point for `T ∈ {1, 1.5, 3}`, `p ∈ {1.2, 1.5, 2}`; values 2.3918e-5 … 2.4126e-5.

Trusted base of the numeric results: CPython `decimal` (directed rounding for +,−,×,÷; exp/ln/sqrt at 80 digits widened by 1e-75 relative), `fractions.Fraction`, and the code-to-mathematics correspondence (audited, not formal). Floats are used only to choose parameters.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| El Gamal, Gohari, Nair, "A strengthened cutset upper bound…" | **Published** IEEE T-IT 68(8):5013–5043, Aug. 2022 (author-hosted copy with IEEE header and Xplore footer) | `https://isl.stanford.edu/~abbas/papers/A%20Strengthened%20Cutset%20Upper%20Bound%20on%20the%20Capacity%20of%20the%20Relay%20Channel%20and%20Applications.pdf` | Prop. 2, eq. (29) (exact formula, condition `S12 ≤ S13+S23+S13S23`); Gaussian product-form model and "average power constraint P", `S12=P/Nr`, `S13=P/N1`, `S23=2^{2C0}−1`; Remark 14 (DF bound (31), coincidence for `S12 ≥ Λ`); CF bound (32); Thm. 5 = WBO bound (33) and Lemma 1 (coincidence with Prop. 2); Thm. 9 (auxiliary receiver strictly tighter for the different channel (34)–(35)); Remark 10 (Zhang); refs [28]–[30] bibliographic data |
| El Gamal, Gohari, Nair, "Achievable rates for the relay channel with orthogonal receiver components" | Authors' extended manuscript (CUHK host); ITW 2021 proceedings version not opened (metadata from DOI record) | `https://chandra.ie.cuhk.edu.hk/pub/papers/NIT/Prim-Rel-LB.pdf` | Thm. 3, eqs. (8)–(9) and the distribution `p(u)p(x|u)p(yr,y1|x)p(v|u,yr)`; Remark 2; Sec. 3 Gaussian model; Sec. 3.1 "Gaussian inputs with randomized power control", eqs. (15)–(17), Fig. 2 only at `S13=0.2`, `S23=0.6`. The paper cites the Gaussian outer bound as "[EGGN21, Proposition 4]" (earlier numbering). A journal version (IEEE T-IT 2026) could not be located by search; the manuscript cites the extended manuscript and the ITW paper. |
| Bai, Wu, Özgür, "Information constrained optimal transport…" | arXiv:2008.10249v1; published IEEE T-IT 69(4):2059–2073, Apr. 2023 metadata via citing reference lists | `https://arxiv.org/pdf/2008.10249v1` | Prop. 2.1 (Talagrand), Thm. 2.1 (sharpened Talagrand, tight for isotropic Gaussians; = our Lemma 1), Thm. 2.3 (conditional), Sec. IV: Prop. 4.1 (SDPI), Lemma 4.1 (auxiliary `Z̄` coupled with `Y`), the relay bound (92); Round 2 re-read v1 (only arXiv version): Thm. 2.1 is `W2² ≤ E‖Z‖² + n − 2n sqrt(e^{2h/n}/(2πe))`, tight for isotropic Gaussians (= unconditional Lemma 1); the conditional form is **Thm. 2.3** (manuscript cite updated to "Thms. 2.1 and 2.3"); Sec. IV treats unequal noise variances (relay noise N, destination noise 1) and recovers the WBO bound via (92). |
| Wu, Barnes, Özgür, "'The capacity of the relay channel': Solution to Cover's problem in the Gaussian case" | arXiv:1701.02043v4 (8 Oct 2018, accepted version), full text (Round 2) | `https://arxiv.org/pdf/1701.02043` | Model eq. (1): per-codeword constraint `‖x^n(m)‖² ≤ nP`; Thms. 1.1–1.2 are for the **symmetric** channel (equal noise variances); Sec. I-A states the asymmetric extension is in their ISIT 2017 paper [8]. Round 2 consequence: EGN Thm. 5/Lemma 1 cite the ISIT 2017 paper (EGN ref. [27]), not the T-IT paper (EGN ref. [28]); manuscript attribution corrected. |
| Wu, Barnes, Özgür, "The geometry of the relay channel" (ISIT 2017) | Metadata via Crossref (pp. 2233–2237, doi 10.1109/ISIT.2017.8006926) and EGN ref. [27]; paper itself not opened | `https://api.crossref.org/works?query.bibliographic=...` | Added in Round 2 as the source of the general (unequal-noise) bound that EGN Thm. 5 restates; cited only for attribution. |
| Wu, Özgür, Xie, "Improving on the cut-set bound via geometric analysis of typical sets" | Journal metadata (T-IT 63(4):2254–2277, Apr. 2017) via EGN ref. [29] and author-hosted journal PDF listing | `https://www.eecis.udel.edu/~xwu/cutset.pdf` (listed, not read in full) | cited generically for the typical-set geometry approach |
| Barnes, Wu, Özgür (Allerton 2017) | Metadata via EGN ref. [5] | — | cited generically (binary symmetric case) |
| Liu, Özgür (T-IT 2020) | Metadata (bib entry reused from another manuscript in this collection) | — | cited generically (reverse hypercontractivity bounds) |
| Gohari, Nair, "Outer bounds for multiuser settings: The auxiliary receiver approach" | Metadata via DBLP (T-IT 68(2):701–736, 2022, doi 10.1109/TIT.2021.3128136) | `https://dblp.uni-trier.de/rec/journals/tit/GohariN22.html` | cited generically (auxiliary receivers) |
| Zhang, "Partial converse for a relay channel" | Metadata (T-IT 34(5):1106–1110, Sep. 1988, doi 10.1109/18.21243) via EGN ref. [30] and index records | — | cited generically; EGN Remark 10 describes its content |
| Kim, "Capacity of a class of deterministic relay channels" | arXiv cs/0611053 abstract page and IEEE metadata (T-IT 54(3):1328–1329, 2008, doi 10.1109/TIT.2007.915921) | `https://arxiv.org/abs/cs/0611053` | capacity when the relay output is a function of input and destination output |
| Kim, "Coding techniques for primitive relay channels" (Allerton 2007) | Metadata (bib entry reused); cited by EGN achievable-rates manuscript as [Kim07] for the primitive model | — | cited generically |
| Cover (1987), Cover–El Gamal (1979), van der Meulen (1971) | Metadata; Cover's problem as restated in BWO 2023 Sec. IV and EGN Sec. II-C | — | cited generically |
| Guo, Shamai, Verdú (2005) | arXiv cs/0412108 abstract; journal metadata T-IT 51(4):1261–1282 | `https://arxiv.org/abs/cs/0412108` | I-MMSE relation, vector form, arbitrary finite-power inputs |
| Talagrand (1996) | DOI record (GAFA 6:587–600, doi 10.1007/BF02249265) | `https://www.doi.org/10.1007/BF02249265` | transport inequality `W2² ≤ 2D` for the standard Gaussian |
| Villani (2009), Cor. 5.22 | Not opened; statement as restated in citing papers (measurable selection of optimal plans for measurable families of marginals, continuous cost) | arXiv:2402.04159 (Lemma 4.20), arXiv:1505.03721 (Sec. 4) | measurable selection used in Lemmas 1, 4, 7 |
| El Gamal, Kim, *Network Information Theory* (2011), Ch. 3 | Book not opened; the 2010 lecture notes (arXiv:1001.3404v1, local copy) describe the discretization procedure for Gaussian channels | local `~/Downloads/1001.3404v1.pdf` | discretization argument for Gaussian extensions of DM coding theorems |

**Catalog-statement correction (not in the manuscript).** The open-problem description cites the Gaussian bound as "Prop. 5 in the journal version / Prop. 2 in arXiv v3". In the published version it is **Proposition 2, eq. (29)** (checked above). A previous referee pass reported arXiv:2101.11139v3 Prop. 2 as eq. (30); not re-checked here because the manuscript cites only the published numbering.

**Novelty search (2026-12-13).** In addition to the searches recorded at attempt level ("Gaussian primitive relay channel upper bound strictly tighter than Wu Barnes Özgür"; "primitive relay channel Gaussian capacity new upper bound 2024 2025 arXiv orthogonal receiver components"; "orthogonal receiver components Gohari Nair 2026"), this pass searched for the journal version of the EGN achievable-rates paper and re-read EGN 2022's conclusion and Thm. 9. EGN 2022's strict-improvement results concern other channels. Bai–Wu–Özgür 2023 recovers the same bound. A 2026 arXiv paper on the primitive diamond relay (arXiv:2610.12034, abstract only, from the earlier referee log) reports a Gaussian bound that coincides with the existing one. No published strict improvement below `C_EGN` for the Gaussian product-form channel was found.

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

- **Sources.** The converse combines three earlier unrefereed attempt-level arguments (the benchmark stability converse, the transport–I-MMSE integral inequality with the `B ↔ B*` coupling, and the MMSE-cost/orthogonality refinements), plus a referee report that confirmed them and re-certified the numbers with independent code. All referee repairs were applied:
  - the improvement factors over the earlier attempt-level margins (39× to 3.5×10⁸×) are not quoted in the manuscript at all, since those margins are unpublished;
  - the citation is EGN **Prop. 2, eq. (29)** (published);
  - the achievability is EGN achievable-rates **Thm. 3, eqs. (8)–(9)** with `U = Q`, cited, not a sketch;
  - the `C0 → 0` slope remark is stated as an elementary computation, and the heuristic that randomized power control does not change the CF slope is **omitted**;
  - Case B of the earlier projection/EPI argument is not used.
- **Mathematical correctness (re-derived while writing).**
  - Lemma 1: scaled Talagrand algebra (`λ = sqrt(2πe) e^{-h_n}` gives exactly `1/λ`); conditional version via measurable plans + Jensen; independence of `G` from `F`.
  - Lemma 2: I-MMSE derivative per `J`; `mmse ≤ 1/(1+γ)` via `λV_γ` with `‖X‖ ≤ 1`, `⟨X,G⟩ = 0`; degradation for `γ > γ'`.
  - Lemma 3: `h(Z|X,J) = h(Z|X) − H(J|X)` (J a function of Z); `r = i(X;Y) + H_n(J|Y) − H_n(J|X)` using `J − X − Y`; `k ≤ 1` via `⟨Z,G⟩ = ⟨N,G⟩`; the `Y'` construction and the expansion of `‖Y' − αZ‖²` term by term (cross terms with `X`, `G'` vanish; `⟨G,N⟩ = ⟨G,Z⟩`; `(√S13 − α√S12)²‖X‖² ≤ (√S13 − α√S12)²`); information pinning.
  - `κ(t) = ½ ln(m e^L / d)` with the constant averaged variance `σ² = m(t)`.
  - Lemma 4: sufficiency of the normalized sum; `A_j^c` entropy and second moment; KL identity `Δm_{j−1} − (L_j − L_{j−1})`; `L_j − L_{j−1} ≥ Δ m_j` (m nonincreasing); `⟨Z, G_j⟩` decomposition (`⟨M_{j−1},G_j⟩ = 0`, `⟨Z − M_j, G_j⟩ = 0` by conditional independence of `G_j` and `Z` given `F_j`); first term `√Δ m_{j−1}`; Cauchy–Schwarz gives `√Δ m_j`. Joint independence of the `G_j` from `S` with fresh seeds, which avoids the measurable-Brenier-map issue noted at attempt level. Riemann limit (a limit, so the right-sum direction is irrelevant). Deficit form via `L = ∫ m`. Gaussian equality case.
  - Lemma 5: (i) per-`s` linear estimator and concavity; (ii) `(e^L)' = d e^{2κ} ≥ d`; (iii) Cauchy–Schwarz plus convex sublevel-set argument, with `φ(0) = d_min ≤ k_max`.
  - Lemma 6: `z^T x` coefficient `√S12 − √S12 = 0`; product form of the posterior including `1{f(z)=j}`; tower property over `σ(X,J,A) ⊂ σ(X,J,A,B)`; `σ²` is a constant, so linearity gives `E[Θ̂|X,J,A] = Θ`; chain rule for (3) and `mmse ≤ 1/(1+S12)`.
  - Lemma 7: Gaussian posterior under the reference law; KL chain rule (same `B` kernel under both laws); mean bound `w‖Θ̂ − Θ‖²/(2σ²q) ≤ κ2`; Talagrand for `N(c,qI)`; `U | (S,A) ~ N(√(qS12) X, I)` since `Z̄ − Θ = σ²√S12 X`; `‖Û − U‖ ≤ √(2κ1) + √(2σ²κ2/w) ≤ √(2(1+σ²/w)κ)`.
  - Lemma 8: Gibbs inequality with the `U`-posterior as trial decoder (X finitely supported); convexity of the log-mgf `ψ_j`; `‖x̂‖ ≤ 1`; finiteness of expectations (linear growth of `ℓ` in `|u|`).
  - Proposition 1: combination; the left side is nondecreasing in `q`, the right side nondecreasing in `(m, κ)`.
  - Theorem 1: existence of `t*` by strict integral comparison; `g(x) ≥ 2x`; `m(t*) ∈ [d_min/(1+T), 1]`; limits `β → 0`, `δ → 0` from `k_max(0) = a` (Lemma 9) and continuity.
  - Theorem 2: bin logic as in the code: `L_i^+` certificate, `s_i^-`, `s_i^+` (with `d ≤ k_max`, monotonicity of `x/(1+x t_i)`), check (9), monotone integrand bound, and strict final comparison. Cross-checked against `converse_certificate.py::certify` and `independent_interval_check.py::certify`.
  - Lemma 9: identities (1)–(2) re-derived by hand (the `ρ < 1` factorization, `V_0 − 2αρ√a = 1 + S13 − Pθ(Λ+1)/Λ`, and the difference `(1+S13)S12(Λ − S23)/Λ − P(Λ+1)/Λ = 0`); `Δ*` case analysis; benchmark `Δ* = ½ ln(8/7)`.
  - Remark 2: expurgation by Markov; time-sharing concavity of `C_pc` in `P` (rational combinations plus monotonicity); continuity on the open half-line.
  - Section VI diagonal claim: with the crude cost, `a(1 + aS) > 1 ⇔ 2(3S+2) > (S+2)² ⇔ S < 2`.
  - Proposition 2: rate formula from EGN Thm. 3 with `U = Q`; `V` constant when `Q = 0` is allowed by `p(v|u,yr)`; `I(Q;Z1) = I(Q;Y1)` at `S12 = S13`; closed forms `A`, `B`; `R_CF = ½ log2(12/5) = 0.6315172`.
- **Outward rounding of printed constants.**
  - `C_EGN` values are rounded to the nearest 7th digit. The benchmark value `0.70751875 → 0.7075187` is a display only.
  - The upper bounds `C ≤` are rounded **up**: the exact `C_EGN − ε/ln 2` was computed at 50 digits and ceiled at `1e-7`.
  - The margins `ε/ln 2` are rounded **down**: `3.43`, `4.58`, `1.37`, `5.92`, `1.81`, `2.74`, `3.03`, `7.77`, `2.06`.
  - The lower bounds `0.632871` and `0.0154603` and the `0.4232125` minimum are rounded **down**. `R_CF ≤ 0.631518` is rounded **up**.
- **Standalone formatting.**
  - IEEEtran 12pt one-column, `newtxtext`, no `amsthm`, `\IEEEPARstart`, short-title `\markboth`, `\thispagestyle{plain}`.
  - The abstract is one paragraph of 249 words, with no displays, cites or refs.
  - `IEEEkeywords` are present. `\thanks`, `\hypersetup` and the Acknowledgment follow the exemplar pattern; the Acknowledgment states that the analytic lemmas are not Lean-formalized.
  - There are 20 bib entries, all cited, IEEE-abbreviated.
- **Compile.** `python3 scripts/check_papers.py --compile gaussian-primitive-relay-strict-converse` reports no error for this slug. `stamp_paper_dates.py --check` was run; the result is in the drafter's report.

### Round 2 — fresh-context referee (2026-12-13, independent adversarial referee, Pass 2)

Audit order: standards and template, then `main.tex`, `references.bib`, `README.md` and the code, line by line, before any source attempt was opened. Every derivation below was redone by hand.

**Scores (four axes).** Correctness **4/5**: no mathematical error found, but §1.6 is unmet because no analytic lemma has a Lean backing. Novelty **4/5**. Significance **3/5**. Exposition **4/5**. **Disposition:** `major-update`, Note track (`paper_type: note` on eventual validation). A Full Paper is out of reach: the paper is one focused qualitative theorem, the margins are perturbative, and no capacity value is determined.

**Strongest Case for Rejection.**
- *The effect is tiny.* The benchmark gain is 3.4e-5 bits, and the gain at (10,10,10) is 1.8e-7 bits. The argument is a compactness-style stability argument. It gives no new single-letter bound and no hint about optimal schemes, and the capacity interval at the benchmark still has width 0.075 bits.
- *An AE could call it "strictness, not a bound".*
- *The trust base is long and unformalized.* It includes conditional optimal transport with measurable selection, an iterated split coupling, two KL chain-rule decompositions and a trial decoder.
- *Why this objection does not kill a Note.*
  - (i) The question answered is natural, and no published source answers it. EGN 2022 shows auxiliary-receiver strictness only for a different channel (Thm. 9, channel (34)–(35)); BWO 2023 and EGN Lemma 1 show only that the two best methods *agree*. The answer "never tight on the whole open non-DF regime" is a clean structural statement, not a point evaluation.
  - (ii) The method has reusable parts. These are the transport–I-MMSE integral inequality, which turns a correlation deficit into dimension-free near-Gaussianity of the posterior, linearly and uniformly in n, and the synthetic observation with *exact* conditional independence. Together they give a generic way to show that a Gaussian-extremizer outer bound is not attained.
  - (iii) It is not a loophole result: it holds for every n, every codebook on the power ball and every measurable relay map, and average power is handled.
- *Verdict on the objection.* Significance 3 is the honest score. A score of 4 would need either a macroscopic gap or a new single-letter bound.

**Drafter-flagged items.**
- (a) **Lemma 4.** Verified. Specific points:
  - The normalized sum is sufficient, so `m(t_j)` and `L(t_j)` are identified correctly.
  - The KL identity is `(2/n)E D(P_{A^c|F}‖γ) = Δm_{j−1} − (L_j − L_{j−1})`, and it is bounded above by `Δ(m_{j−1} − m_j)` because m is monotone.
  - Write `G_j = φ(F_{j−1}, A_j^c, ξ_j)`, where `ξ_j` is fresh randomness independent of `(S, Z, G_A's, ξ_{<j})`. Then `G_j ⟂ Z | F_j`, because `σ(F_{j−1}, A_j^c) = σ(F_j)`. In addition, `G_j | (F_{j−1}, ξ_{<j}) ~ γ_n`, because `ξ_{<j}` is independent of `(Z, G_{A,j}, F_{j−1})`. Since `(S, G_{<j})` is a function of `(F_{j−1}, ξ_{<j})`, the vectors `S, G_1, …, G_{K+1}` are mutually independent. The same argument covers `G_{K+1}` from Lemma 1.
  - The decomposition of `⟨Z, G_j⟩` and the bound `⟨Z, G_j⟩ ≥ √Δ m_j` hold.
  - k does not depend on K, so the right-endpoint Riemann sums of the bounded monotone function `m²` pass to the limit and the direction of the sum does not matter.
  - The Gaussian equality case checks.
- (b) **Lemma 6(1)–(2).** Verified for arbitrary measurable f.
  - The joint density of `(X, Z, A, B)` with respect to counting × Lebesgue³ factorizes as `P(x) u(x,b) · v(z,a,b)`, because the `z^T x` coefficient is `√S12 − √S12 = 0`. Restricting to `{f(z) = j}` gives a product-form regular conditional law of `(X, Z)` given `(A, B, J)`, with a.s. positive normalizer.
  - Part 2 uses the tower property over `σ(X,J,A) ⊂ σ(X,J,A,B)` and `E[Z|X,A,B,J] = E[Z|A,B,J]`. `σ²` is a deterministic constant, so linearity gives `E[Θ̂ | X,J,A] = Θ` exactly.
- (c) **Lemma 7.** Verified. B has the same kernel given `(S,A,Z)` under P and P̃, namely `N(Z + w√S12 X, wI)` with `G_B` independent of A. Both KL chain rules are therefore valid. The Gaussian posterior mean and variance under P̃ check. The Donsker–Varadhan linear-test bound gives `‖Θ̂ − Θ‖² ≤ 2σ²qκ₂/w`. Talagrand for `N(c, qI)` gives `‖B − B*‖² ≤ 2qκ₁`. Also `U | (S,A) ~ N(√(qS12) X, I)`, and the final Cauchy–Schwarz step holds.
- (d) **Bin checks and rounding.** Both programs were re-run: `converse_certificate.py` (105 s) and `independent_interval_check.py` (10 s), together with `rpc_lower_bound_certificate.py` and `delta_star_check.py`. All four outputs are byte-identical to the stored `.out.txt`. The code audit found:
  - `k_max` is used as an upper end (`gapk.hi`, then `(sk·sk).hi`; in the second program `G.hi` with the assertion `G > −1`) and `d_min` as a lower end. Every use is monotone in the safe direction: δ, β and `s^+` go up; the `L^+` certificate gets harder; `s^-` and the sum go down. Lemma 5(iii) stays valid with any `d' ≤ d` and any `k' ≥ k`.
  - The bin check takes `lhs.lo > rhs.hi` (the second program compares squares only after `g.lo > 0`).
  - Bin endpoints are identical exact decimals or rationals for adjacent bins, so the bins partition `[0, T_max]` exactly.
  - Discarded bins only lower the sum, and the final test is strict (`total.lo > delta.hi`).
  - `ivdec`: decimal `exp`/`ln`/`sqrt` are correctly rounded at 80 digits and then widened by `1e-75` relative.
  - The independent program uses directed fixed-point Taylor, atanh and erf series with tail bounds, and an `isqrt` enclosure with assertions. Its √-free form of `k_max` uses only the exact identity `ρ√a = √(S12 S13)/Λ`, re-derived here.
  - Printed numbers: the upper bounds in Table II are rounded up and the margins rounded down (rechecked to 40 digits). The intro sentence said "4.6e-5" against a certified 4.588e-5, which rounds up a lower-bound quantity; it now reads 1.81e-7 to 4.58e-5.
- (e) **"Tiny margin".** Addressed above. It caps Significance at 3 but is not fatal for a Note.
- (f) **Primary sources.** See the updated log rows.
  - *EGN 2022, published version* (Stanford-hosted IEEE copy, T-IT 68(8):5013–5043). Prop. 2 eq. (29), Remark 14 with (31), CF eq. (32), Thm. 5, Lemma 1 and Thm. 9 all match. **Finding:** EGN Thm. 5 and Lemma 1 restate EGN ref. [27], the ISIT 2017 paper "The geometry of the relay channel". WBO 2019 (EGN ref. [28]) states its Thm. 1.2 only for equal noise variances (checked in full text, arXiv v4). The manuscript said "coincides with the bound of [WBO19]" for all `(S12, S13)`. This is corrected in Section I, and the ISIT 2017 entry was added to the bibliography (Crossref-verified). Table I keeps WBO 2019, because the benchmark is symmetric.
  - *EGN achievable-rates paper* (CUHK manuscript). Thm. 3 eqs. (8)–(9) and the law `p(u)p(x|u)p(yr,y1|x)p(v|u,yr)` were verified verbatim. With `U = Q`, the bound reduces exactly to the manuscript's displayed rate `R_RPC`. No journal version was found by search, and the ITW 2021 DOI was confirmed through Crossref.
  - *BWO 2023.* Thm. 2.1 was verified; the conditional statement is Thm. 2.3, and the citation is fixed.
  - *Villani Cor. 5.22.* The book could not be fetched. The statement was taken from the restatement in arXiv:2402.04159 (Lemma 4.20): Polish spaces, continuous cost bounded below, measurable family of marginals, measurable optimal selection. The squared Euclidean cost qualifies.

**Other line-by-line checks (all passed).**
- Fano normalization.
- Lemma 1 scaled-Talagrand algebra.
- Lemma 2 (I-MMSE per J, the linear-estimator bound, and the two cases of the display).
- Lemma 3:
  - `h(Z|X,J)`, `d ≥ a e^{−2ε}`, `k ≤ 1`;
  - the `Y'` expansion term by term;
  - the `k_max` base is ≥ √a for every ε ≥ 0, so squaring is legitimate;
  - information pinning.
- The `κ(t)` formula.
- Lemma 5(i)–(iii), including the sublevel-interval argument.
- Lemma 6(3).
- Lemma 8: Gibbs with trial posterior `P(x|j)e^ℓ`, the convexity direction, and `‖x̂‖ ≤ 1` from the per-codeword constraint.
- Proposition 1.
- Theorem 1:
  - strict integral comparison;
  - `g(x) ≥ 2x`;
  - `m(t*) ∈ [d_min/(1+T), 1]`;
  - the ε → 0 limits.
- The Theorem 2 bin logic against both scripts.
- Lemma 9(1)–(3), redone symbolically, including the `ρ < 1` factorization and the `V0 − 2αρ√a` simplification.
- The Remark 1 closed forms and the benchmark value `½ ln(8/7)`.
- The Section VI diagonal claim, which simplifies to `½ ln(a(1+aS))`; the display was simplified.
- The `C0 → 0` slopes `S12/S13` and `S12/(1+S12+S13)`.
- Proposition 2: rate formula, closed forms and `R_CF = ½ log2(12/5)`.
- Remark 2 (expurgation plus concavity) is acceptable as an unnumbered-strength remark.

**Fixes applied this round.**
- `main.tex`:
  - The WBO attribution (ISIT 2017 vs. T-IT 2019) in Section I and in the strongest-prior-result paragraph.
  - The Lemma 1 citation now reads "Thms. 2.1 and 2.3".
  - The Lemma 1 proof states the disintegration of `P_F ⊗ π_φ` into `P_{F,V}` and a kernel. This step was implicit, and Lemmas 4 and 7 reuse it.
  - The margins sentence (1.81e-7 to 4.58e-5; the interval is referenced via Corollary 1, which also removed an overfull hbox).
  - The abstract now writes `3.4×10^{-5}` instead of `3.4e-5`.
  - The Section VI diagonal expression was simplified.
- `references.bib`: added `WuBarnesOzgur17ISIT`.
- **Recompile:** `python3 scripts/check_papers.py --compile gaussian-primitive-relay-strict-converse` gives no errors or warnings for this slug (0 undefined, 0 overfull). `stamp_paper_dates.py --check` exits 0. The abstract is still 249 words, and every bib entry is cited.

**Leakage and format.** No repository, catalog or agent-name leakage. IEEEtran 12pt one-column, no `amsthm`, `IEEEkeywords`, `\thanks` metadata, the Alphabet disclaimer verbatim, and the Lean status stated honestly in the Verification paragraph and the Acknowledgment.

**Remaining blockers.**
1. The §1.6 Lean gate for Lemmas 1–9, Proposition 1 and Theorem 1. Theorem 2 and Corollary 1 are `NUMERIC` but conditional on those lemmas. Without either Lean backing or an explicit editorial ruling, Correctness cannot reach 5/5.
2. Optional and non-blocking:
   - Related work could mention J. Liu's mixed-volume approach to Cover's problem (EGN Remark 13) and Wu–Özgür, "Cut-set bound is loose for Gaussian relay networks". Check the published versions first.
   - The ITW 2021 page range `1--6` is from the bib only; Crossref lists no pages.

## Known Limitations / Fatal Weaknesses

- The analytic lemmas (Lemmas 1–9, Proposition 1, Theorem 1) are not Lean-formalized (§1.6 gate). The paper is held at `major-update` for this reason.
- Margins are tiny, and the method is perturbative. No macroscopic improvement is possible along this route (Section VI).
- WBO 2019 was checked only through its abstract and EGN's restatement (EGN Thm. 5 + Lemma 1, published). This is not a proof dependency.
- The EGN achievable-rates paper is cited in its extended-manuscript form. If an IEEE T-IT version exists (the catalog mentions 2026), its theorem numbering should be re-checked.
- Measurable selection (Villani Cor. 5.22) is cited from restatements, not from the book.

## Concrete Next Steps

1. Fresh-context adversarial referee pass (Pass 2), with these suggested checks:
   - (a) Lemma 4, with particular attention to the conditional-independence and joint-independence claims for the `G_j` and to the `K → ∞` limit.
   - (b) Lemma 6(1)–(2) for arbitrary measurable `f` and the use of a constant `σ²`.
   - (c) Lemma 7's KL chain rule and the claim that `B` is generated by the same kernel under both laws.
   - (d) The direction of every inequality in the bin check (9) against both scripts.
   - (e) The novelty claim against any 2023–2026 literature on Gaussian primitive relay outer bounds.
   - (f) Novelty/Significance against the "tiny margin" objection.
2. Lean formalization (new PaperProofs module) of at least Lemma 9 and the finite/algebraic parts, or an explicit editorial ruling for this computer-assisted Note.
3. Coordinator: `stamp_paper_dates.py --check`, `check_papers.py --compile gaussian-primitive-relay-strict-converse`, register the slug in `PAPER_PROBLEMS`, rebuild the site.
