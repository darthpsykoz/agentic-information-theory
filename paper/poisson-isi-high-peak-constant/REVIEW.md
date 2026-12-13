---
paper: poisson-isi-high-peak-constant
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: channel-capacity
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Note candidate, held at major-update after drafting Pass 0/1. The paper determines the high-peak capacity of the two-tap discrete-time Poisson ISI channel to within o(1): (1/2)log A + log(max(p0,p1) rho) - (1/2)log(2 pi e), with rho the Perron root of (p0 y + p1 x)^(-1/2) on [0,1]. It also proves a strict shot-noise ISI penalty and certifies the constants by directed rounding. Every analytic step was re-derived while drafting. The converse was re-parametrized (eta = A^(-1/16), M_A = A^(1/5)) to give an explicit O(A^(-1/16)) rate. The Perron data now rest on Krein-Rutman rather than Jentzsch, operator claims are restricted to p0,p1 > 0, and binary-input and Gaussian-ISI statements were checked against sources. Self-scores C4/N4/S3/E4. Correctness cannot be 5/5 while Lemmas 1-6, Theorems 1-2, Propositions 1 and 3, and Corollary 1 have no Lean backing; only Proposition 2 is certified (NUMERIC)."
next_steps: "(1) Blocking: fresh-context adversarial referee pass on main.tex (Pass 2), with particular attention to the converse (Proposition 3: window, normalizer Lemma 6, Step 4 case analysis, new parameter choice) and Lemma 1 (Krein-Rutman scope, pointwise versions of the eigenfunctions). (2) Blocking per the Lean gate: Lean 4 formalization of Lemma 1, Lemmas 2-6, Theorems 1-2, Propositions 1 and 3, and Corollary 1 in a PaperProofs module, or an explicit editorial ruling for this analytic Note. The realistic first targets are Lemma 2(a) (Poisson entropy bound), Lemma 5 (time reversal) and the Collatz-Wielandt part of Lemma 1. (3) Optional: read the journal versions of Aminian et al. (TMBMC 2015) and Lapidoth-Shapiro-Venkatesan-Wang (T-IT 2011), and the primary Shamai-Ozarow-Wyner 1991 paper; the arXiv/conference/secondary versions were read. (4) Optional strengthening: effective converse constants, or a faster rate via a Bernstein tail for the accumulated shot noise. (5) Coordinator: stamp_paper_dates --check, check_papers --compile, register slug, rebuild site."
tags: [poisson-channel, intersymbol-interference, direct-detection, molecular-communication, high-snr-asymptotics, perron-frobenius, transfer-operator, duality-bound, certified-computation]
---

# Peer Review & Editorial Ledger: `poisson-isi-high-peak-constant`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after drafting Pass 0/1 only.
- **Preprint category:** `Note Preprint`. The contribution is one tight special-regime resolution: the exact second-order high-peak constant of the simplest Poisson channel with memory. It comes with a structural corollary (a strict shot-noise ISI penalty, largest for equal taps) and reusable proof devices (a transfer-operator constant, and a telescoping sequential duality law with block-resynchronized causal inversion). It is not a Full Paper: only two taps are treated, the result is asymptotic, the converse is non-effective, and the L-tap and average-power extensions are conjectural.
- **4-Axis Referee Scores (`1–5`), self-assessed by the drafting agent; the fresh referee must re-score:**
  - **Correctness & Rigor:** `4/5`. Every step was re-derived during drafting (below) and there is no known gap. It is not 5/5 because the Lean gate is unmet: the analytic results are unformalized.
  - **Originality & Technical Novelty:** `4/5`. This is the first high-peak constant for any Poisson ISI channel found in the literature searches (below). The telescoping Perron-weighted sequential output law is new in this context.
  - **Significance & Scope:** `3/5`. The model is canonical but narrow (two taps, asymptotic only). The qualitative penalty, the opposite of the Gaussian ISI behaviour, is of independent interest.
  - **Clarity, Conciseness & Exposition:** `4/5`. A roadmap ("Idea") precedes the converse, and the Perron, Poisson and certification mechanics are in appendices. The paper is 18 single-column pages at 12pt, somewhat long for a Note.
- **Standalone compliance:** Zero codebase/catalog leakage verified by `check_papers.py`'s pattern scan and a manual read.
- **Build check:** `python3 scripts/check_papers.py --compile poisson-isi-high-peak-constant` gives 0 errors, 0 undefined refs/citations, 0 overfull hboxes (see Round 1).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- *The theorem is purely asymptotic, and its converse is numerically vacuous.* The upper bound's error is O(A^(-1/16)) with unquantified constants. At A = 10^6 the normalizer alone still overshoots by a factor of about 3 (Remark 1). An AE could argue that the paper determines no capacity value at any physically relevant peak.
  - Response: the same is true of the memoryless benchmark, eq. (20) of Lapidoth–Moser, which is also an o(1) statement. The constant is the natural second-order object. The firm lower bound (Theorem 2) is effective, and Remark 3 shows it approaching the asymptote. The objection lowers Significance, not Correctness.
- *The tools are standard.* Variance stabilization, Gibbs/duality with a power-law output law (as in Lapidoth–Moser), Perron–Frobenius/Krein–Rutman, and the Aminian et al. genie bound are each known.
  - Response: the novelty is in combining them so that the memory is handled exactly. The Perron weight telescopes, and the (y+1)^(-1/2) window law makes the O(sqrt A) state-estimation error free at order O(1). We know of no prior Poisson-with-memory converse matching a lower bound at the constant level.
- *The constant is implicit,* a Perron root.
  - Response: it is certified to about 1e-4 relative accuracy, and Corollary 1(b) gives the closed-form bound D1 <= arsinh sqrt(r).
- *Narrowness.* Only L = 1 is settled, and the most interesting physical cases (long molecular tails, average-power constraints) are conjectural (Remarks 4–5).
  - Response: this is why the paper targets a Note.
- **Overall:** the objections are real but not fatal for a Note. They would be fatal for a Full Paper.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

No Lean module backs this manuscript yet. Per the coordinator's brief, no Lean was run in this pass.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Eq. (1) (memoryless high-peak constant) | Lapidoth–Moser 2009, eq. (20), journal version checked | `CITED` |
| Lemma 1 (Perron data; Krein–Rutman, bootstrap, Hölder-1/2, Collatz–Wielandt, symmetry/scaling) | none (Krein–Rutman cited) | `NONE` |
| Lemma 2 (Poisson entropy lower bound; beta <= 4, limsup beta <= 1) | none; floating-point sanity check in `code/referee_checks.py` (min slack 1.08e-5 on [2,1e5]) | `NONE` |
| Theorem 1 (high-peak capacity, O(A^(-1/16)) converse rate) | none | `NONE` |
| Theorem 2 (firm lower bound) | none | `NONE` |
| Proposition 1 (variational characterization) | none | `NONE` |
| Corollary 1 (strict penalty, arsinh bound, monotonicity) | none | `NONE` |
| Proposition 2 (certified constants table) | `code/certify_table.py` + `code/referee_rho_enclosure.py` (directed rounding, N = 8000, grade 3); cross-check `code/rho_cert.py` (mpmath iv, N = 800) | `NUMERIC` |
| Lemma 3 (Markov genie bound) | Aminian et al., Thm. 2 lower bound (arXiv:1410.3988v2 read); proof in text | `CITED` / `NONE` |
| Lemma 4 (variance stabilization) | none | `NONE` |
| Lemma 5 (time reversal) | none | `NONE` |
| Proposition 3 (upper bound, p0 >= p1) | none | `NONE` |
| Lemma 6 (normalizer) | none; floating-point check in `code/referee_checks.py` | `NONE` |
| Remarks 1, 3 (floating point) | `code/referee_checks.py`, `code/markov_lb.py`, `code/iid_constant.py` | labelled uncertified |
| Remarks 4, 5 (conjectures) | labelled "not formally verified in Lean 4" | n/a |

**Reproduction** (from `paper/poisson-isi-high-peak-constant/code/`, with numpy and mpmath; the repo venv works):

- `python3 -I certify_table.py 8000 3` takes about 30–70 s. It reproduces `certify_table_N8000_output.txt`, which equals the Proposition 2 table digit for digit.
- `python3 -I rho_cert.py 800` takes about 1–2 min. It reproduces `rho_cert_N800_output.txt`, whose enclosures contain the N = 8000 ones.
- `python3 -I referee_checks.py` (about 5 s), `python3 -I markov_lb.py` (about 10 s) and `python3 -I iid_constant.py` (about 5 s) are floating point only. Their outputs were re-run on 2026-12-13 and are identical to the archived files.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Checked |
|---|---|---|---|
| Lapidoth & Moser 2009 | Published journal layout (author copy) | `https://moser-isi.ethz.ch/docs/papers/alap-smos-2009-1.pdf` | Model (1)–(4); Thms. 3–4; eqs. (12)–(20); eq. (31) functional h(X) − (1/2)E log X; input density (46); Prop. 11; reference list (used for Shamai 1990, Wyner 1988, Kabanov, Davis, Shamai–Lapidoth 1993 metadata) |
| Lapidoth & Moser 2003 (duality) | Not re-read; cited only for the duality-bound technique, as LM 2009 eq. (9) restates it | — | Bibliographic data via Crossref |
| Aminian, Arjmandi, Gohari, Nasiri-Kenari, Mitra (TMBMC 2015) | arXiv:1410.3988v2 (16 Oct 2014; titled with Arjmandi first) | `https://arxiv.org/pdf/1410.3988v2` | Abstract; Thm. 1/Cor. 1 (finite-letter); Thm. 2 (genie lower bound max I(X_{k+1};Y_{k+1}|X_{1:k}) and memoryless upper bound). Journal metadata via Crossref (vol. 1, no. 2, pp. 188–201, 2015); journal text not read |
| Lapidoth, Shapiro, Venkatesan, Wang (T-IT 2011) | arXiv:0810.3564 (conference version) | `https://arxiv.org/pdf/0810.3564` | Abstract and introduction (low-power scaling); journal metadata via Crossref |
| Cao, Hranilovic, Chen (T-COM 2014, Part I) | Published layout (author copy) | `https://www.ece.mcmaster.ca/~junchen/TCOM_part1.pdf` | Abstract; introduction; conclusion statement that binary inputs are often optimal at low power; pp. 194–202 |
| Cheraghchi & Ribeiro | arXiv:1801.02745 | `https://arxiv.org/pdf/1801.02745` | Title and abstract (memoryless); journal metadata via Crossref (T-IT 65(7), 2019) |
| Fan, Zou, Gao, Chen, Wang | arXiv:2612.15358v1 (9 Dec 2026) | `https://arxiv.org/pdf/2612.15358v1` | Abstract and Theorem list: scalar memoryless channel only; quotes the LM leading term |
| Yuan & Peng | arXiv:2607.22234v2 (19 Nov 2026) | `https://arxiv.org/pdf/2607.22234v2` | Abstract (i.i.d.-input finite support for finite-memory Poisson channels; no high-peak asymptotics); related-work section and reference list |
| Ahmadypour & Gohari (T-IT 2021) | arXiv:2011.05931v2 | `https://arxiv.org/pdf/2011.05931` | Abstract (one-bit transmission over a Poisson channel with memory) |
| Shamai, Ozarow, Wyner (T-IT 1991) | Secondary: Carmon & Shamai, arXiv:1401.1480, eqs. (6)–(8), restating the SOW bound I_iid >= I_x(SNR_ZF-DFE) with SNR_ZF-DFE = SNR·exp((1/2pi)∫log|H|^2) | `https://arxiv.org/pdf/1401.1480` | Used only in Remark 2. Primary not read (non-blocking) |
| Chakraborty & Narayan (T-IT 2007) | Bibliographic record and conference abstract only | Crossref / ISC record | Cited only as continuous-time Poisson fading work |
| Dytso, Barletta, Shamai (T-IT 2021); Hranilovic & Kschischang (T-IT 2004); Shamai & Lapidoth (T-IT 1993); Wyner (T-IT 1988); Kabanov (1978); Davis (1980); Shamai (1990) | Bibliographic metadata via Crossref and LM 2009 / Yuan–Peng reference lists | — | Cited for context only; no theorem or equation numbers used |
| Krein & Rutman (1948); Schaefer (1974); Collatz (1942); Wielandt (1950) | Bibliographic records (mathnet.ru, library catalogs, EuDML) | — | Cited without theorem or section numbers. The Krein–Rutman version used (compact positive operator, closed generating cone, r(K) > 0 implies a positive eigenvector) is the standard statement |
| Robbins (1955); Anscombe (1948); Cover & Thomas (2006) | Crossref metadata; standard facts | — | Stirling lower bound; variance stabilization; Gaussian maximum entropy |

**Novelty searches (2026-12-13):**

- Extended web search: "discrete-time Poisson channel intersymbol interference capacity high peak power asymptotic 'log A' memory optical".
- Crossref queries for LTI-Poisson capacity and Poisson ISI identification.
- The searches of the two underlying attempts, as summarized in the drafting brief.
- Result: no prior high-peak constant, and no ISI-penalty statement, for any Poisson channel with memory. Recent memory-related works are deterministic identification over Poisson ISI (Zhao et al., GLOBECOM 2025), one-bit transmission (Ahmadypour–Gohari), and i.i.d.-input structure (Yuan–Peng). Recent memoryless work is Fan et al. 2026.

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

**Mathematical correctness.** Every step was re-derived while writing:

- **Lemma 1.**
  - Hilbert–Schmidt via the explicit integral.
  - r(K) >= (p0+p1)^(-1/2) via K1 >= c0·1.
  - Krein–Rutman, not Jentzsch: the kernel is singular at (0,0) (repair from the prior referee).
  - Pointwise versions of psi and phi. psi is redefined as rho^(-1) K psi~ after the x^(-1/2) -> x^(-1/4) -> bounded bootstrap; this repairs a subtle point, since K(0,.) is not in L^2. phi is defined only on (0,1].
  - New: psi is Hölder-1/2, via |psi'(x)| <= C x^(-1/2). This makes the normalizer's continuity term O(A^(-1/2)).
  - Collatz–Wielandt via Tonelli, with strictness from phi > 0.
- **Lemma 2.**
  - (a) Re-derived: Robbins; d'' = (t-1)^2/t; the third central moment of a Poisson is mu; log t >= (t-1) - 2(t-1)^2 on t >= 1/2; Chernoff e^(-mu/8).
  - (b) Was weakened to limsup beta <= 1, which is all that is used. The draft's earlier "beta -> 1" would have needed an extra argument for the liminf.
- **Lemma 3** (genie): conditional independence checked.
- **Lemma 4** (variance stabilization): change of variables, Jacobian p0/sqrt(mu), Gaussian max-entropy under the second moment, and the bookkeeping of E log mu_2 checked.
- **Theorem 2.**
  - The finiteness of E|log S| follows from pi(y) <= c y^(-1/2).
  - The correction terms use monotone convergence and reverse Fatou.
- **Proposition 1.** The Gibbs step is made rigorous with extended-valued expectations (E[(l - log q)^+] <= E[k/q] <= 1).
- **Lemma 5.** The index map j = n+2-t was checked. The geometric max-entropy bound uses mean <= lambda0 + pmax A.
- **Proposition 3.** Re-derived line by line:
  - Window exit requires |N_t| > p0 A delta when |e| <= delta and p1 <= p0.
  - The out-of-window term is bounded via Cauchy–Schwarz and the concavity of log^2 on [e, inf).
  - The in-window terms are nonnegative for large A, via the lower bound on inf Z.
  - The telescoping is exact.
  - The block overhead is O(A^(-1/4) log A).
  - **Change from the attempt:** eta = A^(-1/16) and M_A = A^(1/5), replacing 1/log A and log A. With the attempt's choices the error term was O(1/log A), from -log(1-eta) and theta(M_A); this was not the A^(-1/16) quoted informally. With the new choices the small-mu case still satisfies Phi_t <= kappa_A, because 1/16 + 2/5 < 1/2. Every term is then O(A^(-1/16)) or smaller, which yields the explicit-rate statement in Theorem 1.
- **Lemma 6.** The central part (with the Hölder modulus), the lower margin (2 sqrt m bound) and the upper margin were checked. The relative excess is O(sqrt(delta)) = O(A^(-1/16)).
- **Corollary 1.**
  - (a) follows from Collatz–Wielandt with f = 1, applied to both tap orders.
  - (b) is new: rho >= (K1)(1) = 2(sqrt(1+r) - sqrt r), so D1 <= arsinh sqrt r. Numerically consistent: 0.881 >= 0.5413 at r = 1, and 0.311 >= 0.1706 at r = 0.1.
  - (c) uses a mixed left/right eigenfunction pairing for 0 < b < b'. The increase on [p0, inf) follows from scaling and symmetry: p1 rho(p0,p1) = sqrt(p1) rho(1, p0/p1).
- **Proposition 2.** The directed-rounding code (`referee_rho_enclosure.py`) was re-audited:
  - nextafter widening after each IEEE op;
  - lower and upper enclosures of c = p1 x used in the right direction;
  - gamma_N summation bound with a 1.01 safety factor;
  - rho_hi from Kf(x_i)/f_i and rho_lo from Kf(x_{i+1})/f_i;
  - mpmath iv post-processing.

  D2 was added via interval arithmetic in `certify_table.py`. Re-run on 2026-12-13: identical to the prior referee's N = 8000 output, and nested in the N = 800 mpmath-iv enclosures.
- **Remark 5** (average power, conjectural): its consistency with LM eqs. (14), (17) and (20) at p1 = 0 was re-derived:
  - rho_nu = sqrt(pi/nu) erf sqrt nu;
  - E_nu U = 1/(2nu) - e^(-nu)/(sqrt(pi nu) erf sqrt nu), which is LM (14);
  - the minimum value is alpha mu + log rho_mu = -(1-alpha)mu - log(1/2 - alpha mu), which is LM (17);
  - for alpha >= 1/3 the minimum is at nu = 0, which is LM (20).

**Novelty and literature check:** see the log above.

**Standalone and formatting check:**

- No repository paths or internal jargon in `main.tex` or `references.bib`.
- The abstract has 242 words, a single paragraph, no citations or references, and Greek letters only in math mode.
- `IEEEkeywords` is present.
- The `\thanks`, `\hypersetup` and Acknowledgment blocks follow the exemplar. The Acknowledgment states honestly that the analytic results are not Lean-formalized.
- All BibTeX entries are cited.
- Shamai's name is encoded as "Shamai (Shitz), S." to fix the IEEEtran rendering.

**Issues identified and resolved in drafting:**

1. Jentzsch was replaced by Krein–Rutman, and operator claims were restricted to p0,p1 > 0.
2. The converse parameters were re-tuned to give an explicit O(A^(-1/16)) rate (see above).
3. Lemma 2(b) was weakened to what is used.
4. Positioning statements were corrected against the sources read:
   - "binary optimal at low peak" became "two-level inputs often optimal at low power", per Cao et al.;
   - the Gaussian-ISI contrast is now based on the SOW/ZF-DFE bound, which gives the comparison at every SNR, not only at high SNR.
5. The genie lower bound is credited to Aminian et al. (Thm. 2 of arXiv:1410.3988v2).
6. Overfull hboxes were fixed (the table was set in `\small`, and long displays were split).

## Known Limitations / Fatal Weaknesses (if any)

- The Lean gate is unmet for all analytic results. Only Proposition 2 is backed (NUMERIC).
- The converse is non-effective. The rate O(A^(-1/16)) has unquantified constants (psi_max/psi_min, c_psi), and the normalizer overshoot is about 3x at A = 10^6.
- Two taps only. The L-tap (Mahler measure plus pressure) and average-power formulas are conjectures; the latter is consistent with LM at p1 = 0.
- Floating-point illustrations (Remarks 1 and 3) are uncertified and labelled so.

## Concrete Next Steps

1. Run a fresh-context adversarial referee pass (Pass 2) on `main.tex`.
2. Formalize the analytic results in Lean 4 (or obtain an editorial ruling on the Lean gate for this Note).
3. Optional: read the journal versions noted above, and attempt an effective converse.
4. Coordinator: re-verify any backing Lean modules (`lake build`, kernel replay, `#print axioms`), run `stamp_paper_dates.py --check` and `check_papers.py --compile`, register the slug, and rebuild the site.
