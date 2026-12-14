---
paper: two-way-relay-strict-converse
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: network-info-theory
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Note track, Pass 0/1 draft. It proves that the cut-set bound is strictly loose for the symmetric full-duplex Gaussian TWRC at every S>0, for adaptive encoders under expected power. It gives certified gaps at six SNRs, e.g. C_sym(1) <= 1/2 - 2.2794e-7 bits; the earlier 2.2795e-7 was rounded the wrong way. Every analytic step was re-derived while drafting and both interval certifiers reproduce. Held at major-update because the analytic chain has no Lean backing (Sec. 1.6 gate) and no fresh-context referee pass has been done on the manuscript."
next_steps: "(1) Fresh-context adversarial referee pass (Pass 2) on main.tex: re-derive Lemmas 1-7 and Proposition 1, re-run the three scripts, audit outward rounding, and score the four axes. (2) Lean 4 PaperProofs module, or an explicit editorial ruling for this computer-assisted Note. Easiest first: the Theorem 1 algebra (u(0)L_f expansion, a<=1 iff gamma<=4S/b), the covariance inequality and KL identity of Lemma 4, the Proposition 2 tangent computation and the Remark 2 maximization. Lemmas 1, 6 and 7 (transport, Gaussian mixtures, I-MMSE) are the hard part. (3) Optional non-blocking source checks: Rankov-Wittneben ISIT 2006 full text; the ETT 2010 journal version of Avestimehr-Sezgin-Tse; the NCL T-IT 2010 journal version (arXiv v1 read). (4) Consider tightening to <=15 pages. (5) Coordinator: stamp_paper_dates --check, check_papers --compile, register slug, rebuild site."
tags: [two-way-relay-channel, gaussian-channel, converse, cut-set-bound, physical-layer-network-coding, i-mmse, optimal-transport, certified-computation]
---

# Peer Review & Editorial Ledger: `two-way-relay-strict-converse`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after drafting Pass 0/1. It is blocked by the Lean gate and by the missing fresh-context referee pass on the manuscript.
- **Preprint category:** `Note Preprint`.
  - The contribution is one focused qualitative theorem: the cut-set bound is never tight for the symmetric full-duplex Gaussian TWRC.
  - It comes with a short self-contained perturbative converse and certified margins at six SNRs.
  - The margins are 8.5e-14 to 2.3e-7 bits, and the capacity is not determined anywhere. By contribution depth this is a Note, not a Full Paper.
- **4-axis self-scores by the drafting agent (not a referee verdict):**
  - **Correctness & Rigor:** `4/5`.
    - Every step was re-derived while drafting (log below).
    - Both certificates reproduce, and outward rounding of every printed number was re-checked. Two printed lower bounds in the source material were rounded the wrong way and are corrected here.
    - Not `5/5` under §1.6, because the analytic lemmas are proved only in the text.
  - **Originality & Technical Novelty:** `3–4/5`.
    - We found no published outer bound below the cut-set bound for the single-pair full-duplex Gaussian TWRC.
    - The architecture is new as a whole: the dependence identity, the exponential-family posterior with weighted-difference probes plus I-MMSE, and mirrored perturbations plus convexity plus dimension-free noise replacement.
    - The individual tools are standard: I-MMSE, Talagrand, Donsker–Varadhan, log-sum-exp convexity.
  - **Significance & Scope:** `3/5`.
    - It settles a natural qualitative question that the half-bit literature left open, and it covers adaptive encoders.
    - Against this, the margins are tiny, the method is perturbative, and only the symmetric case is treated.
  - **Clarity, Conciseness & Exposition:** `3/5`.
    - Section I answers the four positioning questions and has a benchmark table. The proof is seven short lemmas plus a master inequality, and the certificate mechanics are in an appendix.
    - It runs to 17 single-column pages, somewhat above the typical Note length; the proofs are dense.
- **Standalone compliance:** checked. `main.tex` and `references.bib` contain no repository paths, internal file names, agent names or catalog language. The code is referred to only as "supplementary verification code", and the script docstrings reference the paper's numbered results rather than internal files.
- **Build check:** `python3 scripts/check_papers.py --compile two-way-relay-strict-converse` gives no errors for this slug: 0 undefined references or citations, 0 overfull hboxes. `python3 scripts/stamp_paper_dates.py --check` passes (see Round 1).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Size of the effect.** The best certified gap is 2.28e-7 bits, at S=1, and the gaps fall to 8.5e-14 bits at S=100. The S=1 interval is still about 0.102 bits wide. A referee could call this "strictness by compactness": it proves non-tightness but says nothing about where the capacity lies.
- **Thin novelty over standard tools.** P1 (mmse <= 2I/snr) is a textbook corollary of I-MMSE monotonicity. P3 is in the spirit of Polyanskiy–Wu Wasserstein-continuity estimates. Talagrand, Donsker–Varadhan and log-sum-exp convexity are all standard.
- **Narrow scope.** Only the symmetric case is treated. Shared randomness and unequal SNRs are not treated, and the per-codeword constraint is covered only because it implies the expected one.
- **Trust base.** The analytic chain is long and not machine-checked. It involves conditional transport with measurable selection, chronological entropy bookkeeping with feedback, and a posterior factorization through the chronological likelihood.
- **Why it is (probably) overcome for a Note.**
  - (a) "Is the cut-set bound tight for the Gaussian TWRC at some finite SNR?" is a natural open question since the 2010 half-bit results. The answer "never, at any S>0, even with adaptive encoders" is a clean qualitative statement, not a point evaluation.
  - (b) The proof isolates a reusable mechanism. Near-tightness of separate cut constraints forces conditional dependence of independent messages given the transcript. An exponential-family posterior then makes this dependence cheap to destroy by weak probes, and convexity makes it impossible for the probes to carry it.
  - (c) The numbers are re-certified by two independent programs.
  - If a referee scores Novelty or Significance `<= 2`, the honest fallback is archival, with the result kept in the attempt log.
- **Loophole risk.** None of the degenerate kind. The theorem holds for every block length, every deterministic causal code and every S>0, and the obstruction is structural, coming from relay noise in a Gaussian MAC.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (conditional Gaussian coupling, `E‖Q−Q'‖² ≤ 2I(Q;F)`) | Talagrand 1996 (cited) + measurable selection (Villani Cor. 5.22, cited); short proof in text | `CITED` + `NONE` (Lean queue) |
| Lemma 2 (I-MMSE probe bound `mmse ≤ 2J/γ`) | GSV 2005 Thm. 2 eq. (22) (cited); proof in text | `CITED` + `NONE` (Lean queue) |
| Lemma 3 (structure: `x ≥ 0`, `η ≤ 2x`, chronological expansion, `|E⟨X_A,X_B⟩| ≤ nκ`, `I(M_A;M_B|H) ≥ nG`) | none; proof in text | `NONE` (Lean queue) |
| Lemma 4 (dependence `≤ K(J_1+J_2)`) | none; proof in text. Sanity checks only (not proofs): `code/converse_certificate.py` `sanity()` on 2000 random discrete posteriors | `NONE` (Lean queue) |
| Lemma 5 (one-arm entropy bound) | none; proof in text | `NONE` (Lean queue) |
| Lemma 6 (noise replacement, both directions) | none; proof in text (uses Lemma 1, DV inequality proved in text) | `NONE` (Lean queue) |
| Lemma 7 (midpoint/degradation) | none; proof in text | `NONE` (Lean queue) |
| Proposition 1 (master inequality + monotonicity + Fano) | none; combination of Lemmas 3–7 | `NONE` (Lean queue) |
| Theorem 1 (strict for every S>0) | none; explicit design `β=0,t=b,μ=1,ϑ=1/4`, polynomial identity `u(0)L_f = 1+b²(b+S)γ³+b³Sγ⁴` (re-derived by hand while drafting) + continuity | `NONE` (Lean queue; algebra is an easy target) |
| Theorem 2 (certified gaps, Table II) | `code/converse_certificate.py` + `code/ivdec.py` (80-digit directed-rounding decimals); independently `code/independent_interval_check.py` (exact rationals, outward to 2^-320). Conditional on the `NONE` rows above. | `NUMERIC` |
| Remark 1 (asymptotic margin `G0²/(4(b²S+2G0))`, heuristic deficit size) | labelled "not formally verified"; first-order algebra re-derived by hand | (remark) |
| Proposition 2 (time-sharing envelope `(1+2S)/(4e ln2)`) | DF rate: GTN 2008 Remark 1 (cited); lattice rate: NCL 2010 Thm. 1 (cited); tangent algebra in text; values `code/achievability_check.py` | `CITED` + `NONE` + `NUMERIC` |
| Corollary 1 (intervals at S=1, S=10) | Theorem 2 + Proposition 2 / lattice rate; values `code/achievability_check.py` | `NUMERIC` (conditional as above) |
| Remark 2 (GGB region never beats `½log₂(½+S)` at the symmetric point) | closed-form maximization in text; interval values in `code/achievability_check.py` | (remark) |

### Reproduction commands and runtimes (run by the drafting agent on 2026-12-13, Apple Silicon, CPython 3)

Run from `paper/two-way-relay-strict-converse/code/`:

| Command | Output (key lines) | Wall time |
|---|---|---|
| `python3 converse_certificate.py` | sanity line; six lines `violated=True`; S=1: `LHS>=3.603143e-03  RHS<=3.583641e-03 ... - 2.2794E-7 bits` | 0.08 s |
| `python3 independent_interval_check.py` | six lines `side+violation=True`; S=1: `LHS_lo=3.6031425e-03  RHS_hi=3.5836415e-03 ... gap_bits>=2.2794e-7`; largest certifying x per design 2–4% above stated | 0.5 s |
| `python3 achievability_check.py` | S=1: `envelope>=0.398053384 (envelope - DF >= 1.813e-03)`; S=10: `lattice>=1.696158711`; all `lattice - GGB` differences positive | < 1 s |

The outputs in `code/*.out.txt` were produced by these commands. Floats are used only to choose designs (an earlier search, not shipped). The trusted base of the numeric results is CPython `decimal` (directed rounding for +,−,×,÷; exp/ln/sqrt at 80 digits widened by 1e-75 relative), `fractions.Fraction`, and the code-to-mathematics correspondence. That correspondence was audited, not formalized: the drafting agent checked each line of both scripts against equations (G), (r), K and the side conditions in `main.tex`.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Nam–Chung–Lee 2010 | arXiv:0902.2438v1 (full text); journal metadata (T-IT 56(11):5488–5494, DOI) via Crossref | https://arxiv.org/abs/0902.2438 | Sec. II model (full-duplex, adaptive encoders, per-codeword power), cut-set (1)–(3), Thm. 1 eq. (4); references [4]–[6] for the RW06/Knopp restatement |
| Wilson–Narayanan–Pfister–Sprintson 2010 | arXiv:0805.0012v2 (abstract, Thm. 5); journal metadata via Crossref | https://arxiv.org/abs/0805.0012 | rate `½log(½+snr)` per transmitter; MAC/BC two-phase model |
| Gündüz–Tuncel–Nayak 2008 | Allerton 2008 author copy (full text, Imperial College) | https://t4awstest.cc.ic.ac.uk/media/imperial-college/research-centres-and-groups/ipc-lab/GTNAllerton08a.pdf | Remark 1 DF region (1)–(3); Prop. 1 (cut-set); Prop. 2 (restricted encoders); Prop. 3 (CF within ½ bit, equal noise variances); eq. (16) CF rate |
| Avestimehr–Sezgin–Tse 2008/2010 | arXiv:0808.3145v1 (Allerton 2008, full text); ETT 2010 journal version NOT inspected (Crossref metadata only) | https://arxiv.org/abs/0808.3145 | Thm. 1 (linear deterministic TWRC capacity = cut-set, achievable); Thm. 2 (Gaussian within 3 bits) |
| Rankov–Wittneben 2006 | NOT inspected (no open copy found); IEEE abstract via search, and restatement in NCL Sec. I ("AF, DF, CF ... extended and applied to the TRC") | DOI 10.1109/ISIT.2006.261638 | cited only for that historical statement (non-blocking) |
| Rankov–Wittneben 2007 | Crossref metadata only | DOI 10.1109/JSAC.2007.070213 | cited only as half-duplex protocols (title) |
| Knopp 2006 | IZS 2006 author copy (EURECOM, full text) | https://www.eurecom.fr/publication/1894/download/cm-knopra-060222.pdf | abstract: half-duplex two-way relaying, network coding at relay |
| Kim–Mitran–Tarokh 2008 | Crossref metadata + abstract | DOI 10.1109/TIT.2008.929913 | half-duplex DF protocols |
| Kim–Devroye–Mitran–Tarokh 2011 | Crossref metadata | DOI 10.1109/TIT.2011.2165132 | half-duplex protocols (title) |
| Zhang–Liew–Lam 2006 | Crossref metadata | DOI 10.1145/1161089.1161129 | physical-layer network coding (title) |
| Ghasemi-Goojani–Behroozi 2014 | arXiv:1408.4100v1 (full text); ITW 2014 pp. 132–136 metadata via Crossref; proceedings PDF not inspected | https://arxiv.org/abs/1408.4100 | §IV Thm. 2, regions (9), (10), (12); transcription of `A(α)`, `B(α)` re-checked |
| Yuan–Xin–Liew–Li 2019 | arXiv:1704.04641v3 (abstract, Sec. I); journal metadata via Crossref | https://arxiv.org/abs/1704.04641 | two-pair model; genie-aided bound tighter than cut-set |
| Wu–Özgür 2018 | published T-IT version (NSF PAR copy; 15 pp. from p. 1023) + arXiv:1606.01374v1 abstract | https://par.nsf.gov/servlets/purl/10064051 | cut-set loose for Gaussian primitive relay channel |
| Wu–Özgür–Xie 2017; Wu–Barnes–Özgür 2019; Barnes–Wu–Özgür 2017; El Gamal–Gohari–Nair 2022 | bibliographic entries as verified for the companion preprint; EGN arXiv:2101.11139 abstract re-read | — | cited only for "cut-set bound loose for one-way relay channels" |
| Guo–Shamai–Verdú 2005 | arXiv:cs/0412108v1 | https://arxiv.org/abs/cs/0412108 | Thm. 2, eq. (22): vector I-MMSE under `E‖X‖² < ∞` |
| Talagrand 1996; Villani 2009 | standard (as in companion preprint) | — | Gaussian T2 inequality; Cor. 5.22 measurable selection |
| Donsker–Varadhan 1983 | Crossref metadata; the variational inequality used is proved in the text | DOI 10.1002/cpa.3160360204 | attribution only |
| Companion preprint (Gaussian primitive relay) | same author, Dec. 2026 draft | companion URL | cited for context only; not merged (per referee recommendation) |

**Novelty searches (Dec 2026, by the source attempts and re-done while drafting):**
- Full-duplex Gaussian TWRC outer bounds tighter than the cut-set bound.
- "Cut-set not tight" two-way relay.
- Restricted-encoder bounds (GTN Prop. 2).
- Two-pair genie bounds (Yuan et al.).
- One-way relay strict bounds (Wu–Özgür line, EGN).

No outer bound below the cut-set bound was found for the single-pair full-duplex Gaussian TWRC with adaptive encoders.

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

- **Mathematical correctness.** Every step was re-derived while writing.
  - *Lemma 3.* Fano direction; `h(D|M,Z) = 2nh0` via the causal translate; `h(Y_k|M) ≥ nh0` by conditioning on `(M, Z, other downlink noise)`; Jensen for `L(Y|M_B) ≤ nh0 + nC(S−p)`; Cauchy–Schwarz for `κ`; and the identity `I(M_A;M_B|H) = I(M_A;H|M_B)+I(M_B;H|M_A)−I(M;H)`, re-derived from the chain rule and `M_A ⊥ M_B`.
  - *Lemma 4.*
    - Posterior exponent `−(1−2βγ)⟨x_A,x_B⟩`, from the uplink `−1` and `+βγ` per probe.
    - Symmetrized KL `= −(1−2βγ) tr Cov`, using equal marginals and `r ≪ q`.
    - Covariance inequality, which is algebraically equivalent to `−C ≤ (V_A+V_B)/2` for every real β.
    - `K` re-derived.
  - *Lemma 5, steps (i)–(v).* Unit Jacobian; downlink terms `2nh0` in the `(W,T,D)` expansion; `c_A, c_B` re-expanded; `L_f`; `(iv)` via `Z+λN → Z → D | M`; the combination re-summed to the stated inequality.
  - *Lemma 6.*
    - Coupling via `I(Q;M,D) = I(Q;D|M)`.
    - Tangent inequality derived from convexity of `ln q + ½‖·‖²`.
    - `E‖s(U')‖² ≤ n` by conditional Jensen.
    - Mixture-convexity bound `E KL(p_D‖q_D) ≤ nη`.
    - DV with `g ≥ 0` (proved in text by tilting).
    - `E e^{ϑ‖s(U')‖²} ≤ (1−2ϑ)^{−n/2}`.
  - *Lemma 7.* mid ± δ coefficients re-expanded; the degradation identity `h(mid|D) = nh0 + I(S+;S+ + Q'/a | D)` re-derived.
  - *Proposition 1.* Combination re-summed to `J1+J2 ≤ 2n r(x)`; monotonicity of every term in `x` checked for a fixed design (with fixed `ϑ`).
  - *Theorem 1.* `u(0)L_f = 1 + b²(b+S)γ³ + b³Sγ⁴` re-expanded; `a ≤ 1 ⟺ γ ≤ 4S/b`; continuity at `x = 0` with `ϑ = 1/4` fixed.
  - *Proposition 2.* Common-tangent algebra re-derived (slopes `1/(2e)` at both points, values ¼ and ½).
  - *Remark 2.* Stationary point `α*² = S/(1+S)` is a maximum; closed form re-derived.
- **Outward-rounding audit (finding).** The source attempts printed some lower bounds rounded *up*. All printed lower bounds are now floor-rounded (both scripts patched to print floor-rounded gaps):
  - `2.2795e-7` (the `%.4e` of the interval lower end 2.27946e-7) is now **2.2794e-7**;
  - `1.1441e-10` is now **1.1440e-10**;
  - `3.1884e-9` is now **3.1883e-9**;
  - the S=10 lattice lower bound `1.69616` (true value 1.6961587) is now **1.69615**.

  The appendix enclosures at S=1 are quoted as `≥ 3.603142e-3` (floor of 3.6031425e-3) and `≤ 3.583642e-3` (ceiling of 3.5836415e-3).
- **Repairs carried over from the attempt-level referee report:**
  - The `m`-copy versus I-MMSE comparison is presented only as a floating-point remark, not as a certified "previous gap".
  - The asymptotic margin is stated as `G0²/(4(b²S+2G0))`, the referee's correction, inside a remark labelled not formally verified.
  - The GGB formula is stated as an *upper bound* on the region's symmetric rate.
  - No comparison column against non-interval prior numbers appears in the paper.
- **Literature.** See the source log above. Wilson et al. use a two-phase (MAC + BC) model; the paper cites them only for the lattice rate.
- **Standalone and formatting.** IEEEtran 12pt draftclsnofoot onecolumn, `newtxtext`, no amsthm, `\IEEEPARstart`, `\markboth` short title, `\thispagestyle{plain}`, abstract 242 words without equations or citations, IEEEkeywords, `\thanks` metadata with companion and repository URLs, Alphabet disclaimer verbatim, 24 bib entries all cited.
- **Issues identified and resolved:**
  1. Overfull displays: split with `align*`/`gather*`.
  2. Notation clash: Lemma 2 conditioning value renamed to `ξ`, since `η` denotes the noise-visibility deficit.
  3. Euler's number is typeset as `\mathrm{e}`; the probe gain is called `ω`.
  4. Intro wording on CF within ½ bit restricted to equal downlink noise variances (GTN Prop. 3 hypothesis).

### Round 2 (pending — independent fresh-context referee)

- To do: an independent line-by-line audit, a re-run of all three scripts, and four-axis scores.

## Known Limitations / Fatal Weaknesses (if any)

- Tiny margins; the architecture is perturbative and cannot give a macroscopic gap (Discussion).
- Symmetric case only. Shared randomness among nodes is not covered.
- The analytic chain is not formalized in Lean 4.
- At 17 pages the manuscript is above the typical Note length.

## Concrete Next Steps

1. Fresh-context adversarial referee pass (Round 2).
2. Lean 4 PaperProofs module for the elementary algebra (Theorem 1 expansion, Lemma 4 finite-dimensional facts, Proposition 2, Remark 2), or an editorial ruling on the Lean gate for this computer-assisted Note.
3. Optional: read the Rankov–Wittneben 2006 and AST ETT 2010 full texts.
4. Coordinator verification: `stamp_paper_dates --check`, `check_papers --compile`, slug registration, site rebuild.
