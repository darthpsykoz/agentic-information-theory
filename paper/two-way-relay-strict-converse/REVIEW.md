---
paper: two-way-relay-strict-converse
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Note track, after a fresh-context Pass 2 (2026-12-13). The referee re-derived Lemmas 1-7, Proposition 1, Theorem 1 (the beta=0, t=b, mu=1, theta=1/4 design gives a positive margin at every S>0), Proposition 2 and Corollary 1, and re-ran all three scripts. No mathematical error affects a stated result. One statement-level slip was fixed: the design condition a<=1 admitted a<-1, where the midpoint lemma fails, so it now reads 0<a<=1 and both certifiers check a>0. Other fixes: model now says deterministic codes; Lemma 2 credited as the conditional form of GSV Cor. 2; script printouts now use directed rounding. Referee scores C4/N4/S3/E3. Held at major-update only by the Lean gate (Sec. 1.6)."
next_steps: "(1) Lean 4 PaperProofs module for the analytic chain, or an explicit editorial ruling for this computer-assisted Note. Easiest first: Theorem 1 algebra (u(0)L_f expansion, 0<a<=1 iff gamma<=4S/b), the Lemma 4 KL identity and covariance inequality, the Proposition 2 tangent computation, Remark 2. Hard part: Lemmas 1, 2, 6, 7 (transport, I-MMSE, Gaussian mixtures). (2) Optional, non-blocking: one sentence that private randomness reduces to the deterministic case via super-messages (sketched in Round 2, unverified); re-read the GTN Allerton 2008 copy (403 for the Round 2 referee); AST ETT 2010 and NCL journal versions. (3) Coordinator: stamp_paper_dates --check, check_papers --compile, register slug, rebuild site."
tags: [two-way-relay-channel, gaussian-channel, converse, cut-set-bound, physical-layer-network-coding, i-mmse, optimal-transport, certified-computation]
---

# Peer Review & Editorial Ledger: `two-way-relay-strict-converse`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`). The fresh-context Pass 2 was completed on 2026-12-13 (referee scores C4/N4/S3/E3, Note; see Round 2). The paper is now blocked only by the Lean gate (§1.6).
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

### Round 2 — fresh-context referee (2026-12-13, independent agent, Pass 2)

The referee audited `main.tex` line by line before opening the source attempts in `attempts/two-way-relay-channel-capacity/`. Those attempts were read afterwards, only to compare findings.

**Scores (IEEE T-IT rubric, §2).**

| Axis | Score | Reason |
|---|---|---|
| Correctness & Rigor | **4/5** | No mathematical error affects any stated result; one statement-level slip was fixed (finding 1). Capped below 5 only by §1.6: Lemmas 1–7, Proposition 1 and Theorem 1 have no Lean backing. |
| Originality & Novelty | **4/5** | First strict converse for the single-pair full-duplex Gaussian TWRC that we could find. The architecture is new: a dependence identity forced by near-tightness, an exponential-family posterior removed by weighted-difference probes priced by I-MMSE, and mirrored arms with log-concavity and noise replacement. The individual tools are standard. |
| Significance & Scope | **3/5** | Settles a natural qualitative question left open since the 2010 half-bit results, with adaptive encoders. Against this: the gaps are 10⁻¹⁴–10⁻⁷ bits, the method is perturbative, and only the symmetric, deterministic-code case is treated. |
| Clarity & Exposition | **3/5** | Section I answers the four positioning questions and has a benchmark table. The proofs are correct but dense; Section V introduces nine auxiliary symbols with little motivation for the design. About 14 pages before the references, so acceptable for a Note. |

**Disposition.** Note Preprint. `editorial_status: major-update`, held by the Lean gate alone.

**Strongest Case for Rejection.**
- *Size of the effect.* The best gap is 2.28×10⁻⁷ bits, and the S=1 interval [0.39805, 0.5] is no narrower in practice. A strict AE could call this an existence result with no engineering or quantitative content. The paper concedes that the architecture cannot give a macroscopic gap.
- *Generic tools.* Talagrand's T2 inequality, I-MMSE and its corollary mmse ≤ 2I/snr, Donsker–Varadhan, and log-sum-exp convexity are standard. Lemma 2 is the conditional form of GSV Cor. 2, and is now credited as such. The transport/I-MMSE style is shared with the author's companion primitive-relay preprint, although the architecture there differs (pinning and emulation, versus probes and arms here).
- *Trust base.* The chain is long and unformalized, with measurable selection, chronological entropy bookkeeping under feedback, and a posterior factorization through the causal likelihood.
- *Narrow scope.* Symmetric SNRs only; deterministic codes only.
- *Why it is overcome for a Note.*
  - The question is natural, and the answer "never tight at any S>0, even with adaptive encoders" is clean.
  - The mechanism is reusable: near-tightness of two separate cuts forces conditional dependence, which an exponential-family posterior makes cheap to destroy, and log-concavity makes it impossible for the probes to carry it.
  - Every step re-derived without error.
  - It is not a loophole result: the obstruction is the relay noise in a Gaussian MAC.
  - Novelty and Significance are both ≥ 3, so archival is not warranted.

**Line-by-line audit (all re-derived independently).**
- *Model and Fano.* Fano gives `I(M_j;Y_k^n|M_k) ≥ (1−P_e)nR_j ln2 − ln2`, so (eq:fano) and the closure argument are correct. A per-codeword constraint implies the expected one. Fano is applied for each direction separately, so the joint-error definition of NCL is also covered.
- *Lemma 1.*
  - `E D(P_{Q|F}‖γ_n) = I(Q;F)` because the marginal of Q is γ_n.
  - Talagrand T2, measurable selection (Villani Cor. 5.22) and the kernel construction are sound.
  - In Lemma 6, Q' is independent only of (M,D), not of everything. This is enough, because only the laws of (U',D) enter, and s(U') = −E[Q'|U',D] holds in the coupled space since P_{M,D,Q'} is a product.
- *Lemma 2.*
  - GSV arXiv cs/0412108v1 was read: Thm. 2, eq. (22), is the vector I-MMSE identity, assuming only E‖X‖²<∞.
  - Conditioning on H=ξ is legitimate: N is independent of (M,H), and V is finitely valued given ξ.
  - mmse is monotone by degradation. The bound mmse ≤ 2I/γ is the conditional vector form of GSV Cor. 2 (eqs. (48)–(49)); a citation was added.
- *Lemma 3.*
  - (1): `h(D|M,Z)=2nh0` because Y^{i−1} is a function of (M,Z,D^{i−2}). Also `h(Y_k|M) ≥ nh0`, the max-entropy bound and `η ≤ 2x` all check.
  - (2): the chronological expansion checks: the downlink noise at time i is independent of (Y^i,D^{i−1},M), and given (M, past) the uplink term is h(Z_{R,i}).
  - (3): μ_i, Jensen, `p ≤ b(1−e^{−2x})`, and Cauchy–Schwarz first in expectation and then over i all check.
  - (4): the identity was re-derived from entropies using M_A ⊥ M_B, and `I(M;H) ≤ nC(2S+2κ)` holds.
- *Lemma 4.*
  - The cross terms are uplink −⟨x_A,x_B⟩ and +βγ from each probe, so the exponent is −(1−2βγ)⟨x_A,x_B⟩; x_A depends on (m_A,d) only.
  - The symmetrized KL equals −(1−2βγ) tr Cov. q has full support, so q ≪ r and r ≪ q.
  - s = (1+β²)(V_A+V_B) − 4βC, and `−C ≤ s/(2(1+β)²)` ⟺ `−C ≤ (V_A+V_B)/2`.
  - `I(M;T_1,T_2|H) ≤ J_1+J_2` uses conditional independence of the probes given (M,H). K checks.
- *Lemma 5.*
  - (i): the Jacobian is 1, `h(T|H) = nh0 + J_1`, and the downlink terms in the (W,T,D) expansion are 2h0 because (W^i,T^i) determines Y^i.
  - (ii): c_A and c_B were re-expanded; the current Z_i and N_{1,i} are independent of the current inputs.
  - (iii), (iv) and (v) check. Data processing `Z+λN_1 → Z → D | M` holds.
  - The combination was re-summed to exactly the stated bound.
- *Lemma 6.*
  - The tangent inequality from convexity of `ln q_D + ½‖·‖²` checks, and so do both Cauchy–Schwarz steps and `E‖s(U')‖² ≤ n`.
  - Joint convexity uses the same mixing weights P(m|D) for p_D and q_D, which holds since Q' ⊥ (M,D).
  - For the DV step, `D(P_{U,D}‖P_{U',D}) ≤ I(Q;M,D) = I(Q;D|M)`, and `E e^{ϑ‖s(U')‖²} ≤ (1−2ϑ)^{−n/2}`.
  - Both directions give exactly R_ϑ.
- *Lemma 7.*
  - mid = a(X_A+X_B)+Q' and δ = ω(1+β)/(2√v)(X_A−X_B) were re-expanded.
  - Midpoint convexity checks, and so does `E‖X_A−X_B‖² ≤ 2n(S+κ)`.
  - The degradation step needs 0<a≤1 (finding 1).
- *Proposition 1.*
  - Summing gives `J_1+J_2 ≤ 2n r(x)` with R_ϑ(η), and `η ≤ 2x` with R_ϑ nondecreasing.
  - G is nonincreasing and r is nondecreasing for fixed ϑ, so every code has deficit > x*.
- *Theorem 1.*
  - With β=0, t=b, μ=1: α=√γ, c_A=−bγ^{3/2}, c_B=−√γ, L_f=1+bγ, and `u(0)=1−bγ+b²γ²+b²Sγ³` (using 1+S=b).
  - The product `u(0)L_f = 1+b²(b+S)γ³+b³Sγ⁴` was re-expanded.
  - a>0 always, and `a ≤ 1 ⟺ 1+bγ/4 ≤ b ⟺ γ ≤ 4S/b`.
  - The bracket tends to G(0)/2 > 0 as γ→0, for **every** S>0, because `(1+S)² > 1+2S`. With ϑ=1/4, `σ² = 4η+2ln2`, so `R_{1/4}(2x) → 0` and continuity gives x*>0.
  - The constant ε(S) is not uniform: as S→0, G(0) ~ S²/2, and as S→∞ the bracket requires γ ≲ G(0)/(b²S). The theorem claims only existence for each S, so it is correct as stated.
- *Remark 1.* Maximizing `γG0/2 − γ²(G0/2+b²S/4)` gives `G0²/(4(b²S+2G0))`, which is 1.206×10⁻³ at S=1; `G(0) ~ S²/2` checks.
- *Proposition 2.*
  - `1+2P_1 = ½+P_2 = e` and `P_2−P_1 = e/2`, so θ/4 + (1−θ)/2 = (1+2S)/(4e).
  - Both slopes are 1/(2e), with values ¼ and ½, so the line is a common tangent; strict concavity gives strict improvement on (P_1,P_2).
  - The per-node average power is exactly S.
- *Corollary 1.* `3/(4e ln2) = 0.3980533…` ≥ 0.39805 and `½log₂10.5 = 1.6961587…` ≥ 1.69615, both rounded down. At S=10 the envelope of max(DF, lattice) is the lattice curve, because S > P_2.
- *Remark 2.* `α*² = S/(1+S)` was re-derived, with denominator 2S(1−α*). The value `½log₂((S+α*(1+S))/2)` and the strict inequality `⟺ α*<1` check.

**Certificates (re-run 2026-12-13).**
- All three scripts reproduced their stored outputs byte for byte *before* the display fix below.
- Rigor was audited:
  - `ivdec`: decimal +,−,×,÷ use directed rounding. exp, ln and sqrt are correctly rounded by the decimal module and widened by 1e-75 relative, which is ample.
  - The independent checker uses dyadic outward rounding, isqrt brackets, an artanh series with a geometric tail, and an alternating bracket for 1−e^{−y} (valid for y<1).
- The design values match Table II, and the formulas match (eq:G), (eq:r) and K term by term.
- Margins at S=1: LHS ≥ 3.6031425e-3 and RHS ≤ 3.5836415e-3. The gaps in Table II are floor-rounded; the decimal and rational programs agree on all six rows.

**Findings and fixes applied in this round.**
1. **Design condition admitted a < −1** (statement-level; no stated number affected). The design required only `a ≤ 1`. With β up to 1/(2γ) and large t, a can be below −1; for example γ=10⁻³, β=500, t=10³ gives a ≈ −7.9. There the degradation step of Lemma 7 fails. *Fix:* the design condition and Lemma 7 now read `0<a≤1`; Theorem 1 notes a>0; Theorem 2's proof and Appendix A list `0<a≤1`; both certifiers now assert a>0. All Table II designs have a≈1−O(γ)>0, and Theorem 1 has a>0.
2. **Non-directed display rounding in script printouts** (cosmetic; the paper's numbers were already correct):
   - `converse_certificate.py` printed `LHS>=3.603143e-03`, rounded *up* from 3.6031425e-3, and `RHS<=3.583641e-03`, rounded *down*.
   - The independent checker printed float-rounded ends, and `achievability_check.py` used `%.9f`.
   - *Fix:* all printouts now use floor for lower ends and ceiling for upper ends, and the `.out.txt` files were regenerated. README expectations (`- 2.2794E-7 bits`, `envelope>=0.398053384`) still hold. The reproduction-table lines quoted in Round 1 above show the old format.
3. **Credit for Lemma 2.** It is the conditional vector form of GSV Cor. 2 (eq. (49)); a sentence was added.
4. **Scope wording.** The model now says "deterministic measurable maps", and the Discussion now says "deterministic encoders and decoders… We have not treated private or common randomness".
   - The referee's sketch, not verified and not in the paper: private terminal randomness reduces to deterministic super-messages. The reason is that `I(M_A;Y_B|M_B) ≤ I(M_A,Θ_A;Y_B|M_B,Θ_B)`, and Lemmas 2, 4 and 6 only need finite second moments, not finitely many messages.
   - Relay randomness and common randomness are less immediate.
   - This scope is standard; NCL's model is also deterministic.
5. **Overclaim in a heading.** "Achievability and the Best Known Interval" is now "Achievability and an Explicit Interval". Superposition/TDM schemes such as Ong–Kellett–Johnson (ISIT 2011) were not exhaustively compared at the symmetric point.

**Novelty search (Round 2).**
- The referee searched the web for: Gaussian TWRC outer bounds tighter than cut-set; "two-way relay" with cut-set "loose" or "not tight"; strict converse; dependence balance.
- Ashar–Prathyusha–Bhashyam–Thangaraj (arXiv:1208.2116v2, Allerton 2012) concerns the *half-duplex* TWRC with a direct link. Its bounds are derived from the half-duplex cut-set bound, so there is no overlap.
- Gohari–Kramer (arXiv:2009.14814v4) on dependence balance was grepped: no two-way relay channel.
- Yuan et al. 2019 covers the two-pair case only (already cited). The Wu–Özgür line and EGN cover the one-way relay channel only (already cited).
- No published bound below the cut-set bound was found for the single-pair full-duplex Gaussian TWRC. The novelty claim stands.

**Sources re-checked in this round.**
- GSV arXiv cs/0412108v1 (PDF text): Thm. 2, eq. (22); Cor. 2, eqs. (48)–(50).
- NCL arXiv:0902.2438 (PDF text):
  - Sec. II model: deterministic adaptive encoders f_i(W_i, Y_i^{t−1}), per-codeword power, joint error probability, convex closure.
  - Eqs. (1)–(3): cut-set. Thm. 1, eq. (4): the lattice rate `½log(P/(2P)+P)` = `½log(½+P)`.
  - Citations "[eqs. (3)–(4)]" and "[Thm. 1]" are correct.
- GTN Allerton 2008: the author-copy URL returned HTTP 403 in this round. The Round 1 reading is relied on (non-blocking; the DF value ¼log₂(1+2P) is standard).

**Formatting and leakage.**
- No repository leakage in `main.tex` or `references.bib`.
- 24 bib entries, all cited.
- The abstract is 242 words, with no equations, `\cite` or `\ref`.
- IEEEtran 12pt draftclsnofoot onecolumn, no amsthm, `\thispagestyle{plain}`, and the Alphabet disclaimer is verbatim.
- Builds: `check_papers.py --compile two-way-relay-strict-converse` gives 0 errors, 0 undefined, 0 overfull. `stamp_paper_dates.py --check` returns 0.
- Length is 17 pp: main text and appendix ≈ 14 pp, references ≈ 2 pp. The referee judged this acceptable for a Note. Further trimming would mean dropping Remark 2, which is a useful prior-art check, so it was not done.

**Remaining blockers.** Only the §1.6 Lean gate: Lemmas 1–7, Proposition 1 and Theorem 1 are proved in the text only.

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
