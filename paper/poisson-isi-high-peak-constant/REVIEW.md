---
paper: poisson-isi-high-peak-constant
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Note candidate, held at major-update after a fresh-context adversarial referee pass (Round 2). The high-peak expansion C = (1/2)log A + log(max(p0,p1) rho) - (1/2)log(2 pi e) + o(1), with rho the Perron root of (p0 y + p1 x)^(-1/2) on [0,1], was re-derived line by line. No mathematical error was found: the converse with eta = A^(-1/16), M_A = A^(1/5) has every error term O(A^(-1/16)) or smaller; the Krein-Rutman scope, the pointwise eigenfunctions and the Hoelder-1/2 bound of Lemma 1 hold; Lemma 2(b) is sufficient as weakened; the Shamai-Ozarow-Wyner contrast is correct. The certified table was reproduced exactly. Referee scores C4/N4/S3/E4. Correctness cannot be 5/5 because only Proposition 2 is certified (NUMERIC) and all analytic results lack Lean backing, so the Lean gate blocks validation."
next_steps: "(1) Blocking, Lean gate: formalize Lemmas 1-6, Theorems 1-2, Propositions 1 and 3 and Corollary 1 in a PaperProofs module (first targets: Lemma 2(a), Lemma 5, Lemma 1(iii) and Corollary 1(b)), or obtain an explicit editorial ruling for this analytic Note; until then no numbered analytic result may stand. (2) Optional: read the primary Shamai-Ozarow-Wyner 1991 paper (only the Carmon-Shamai restatement was checked) and the journal versions of Aminian et al. 2015 and Lapidoth-Shapiro-Venkatesan-Wang 2011. (3) Optional strengthening for Significance: effective converse constants (bounds on psi_max/psi_min and c_psi) or a faster rate; a rigorous L-tap minimum-phase or average-power extension would move the paper toward Full-Paper scope. (4) Coordinator: re-run check_papers --compile and stamp_paper_dates --check, register slug, rebuild site."
tags: [poisson-channel, intersymbol-interference, direct-detection, molecular-communication, high-snr-asymptotics, perron-frobenius, transfer-operator, duality-bound, certified-computation]
---

# Peer Review & Editorial Ledger: `poisson-isi-high-peak-constant`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after drafting Pass 0/1 and a fresh-context adversarial referee pass (Round 2). Blocking item: the Lean gate.
- **Preprint category:** `Note Preprint`. The contribution is one tight special-regime resolution: the exact second-order high-peak constant of the simplest Poisson channel with memory. It comes with a structural corollary (a strict shot-noise ISI penalty, largest for equal taps) and reusable proof devices (a transfer-operator constant, and a telescoping sequential duality law with block-resynchronized causal inversion). It is not a Full Paper: only two taps are treated, the result is asymptotic, the converse is non-effective, and the L-tap and average-power extensions are conjectural.
- **4-Axis Referee Scores (`1–5`).** The values below are the drafting agent's self-assessment; the Round 2 fresh-context referee re-scored them independently as C4/N4/S3/E4 (see Round 2). The drafting agent's scores were:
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
| Lemma 6 (normalizer; proof in Appendix C since Round 2) | none; floating-point check in `code/referee_checks.py` | `NONE` |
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

### Round 2 (2026-12-13, independent fresh-context adversarial referee, Pass 2)

The referee did not draft the paper. Scope: every numbered result, line by line; the drafter's flagged items first; a re-run of the certified table; primary sources; standalone/format rules. No Lean was run (per brief).

**Scores (independent):** Correctness `4/5` · Novelty `4/5` · Significance `3/5` · Exposition `4/5`. **Disposition:** `major-update`, Note-track (contribution is one tight special-regime resolution, not a general theory). Would be a Note at validation once the Lean gate is cleared; not Full Paper (two taps only, asymptotic, non-effective converse).

**Strongest Case for Rejection.** The headline is an o(1) statement whose converse is numerically vacuous (normalizer still ~3x off at A = 10^6, unquantified constants psi_max/psi_min, c_psi), assembled from standard parts (variance stabilization, Gibbs with a power-law output law as in Lapidoth–Moser, Krein–Rutman, the Aminian et al. genie bound), for only the two-tap model. Against this: no prior high-peak constant exists for any Poisson channel with memory, the telescoping Perron-weighted sequential output law and the free O(sqrt A) state-estimation error are genuinely new devices, and the strict shot-noise ISI penalty (opposite to Gaussian ISI) is a clean qualitative finding. Not fatal for a Note; fatal for a Full Paper.

**Flagged items (drafter's list), verdicts:**

1. *Proposition 3 with eta = A^(-1/16), M_A = A^(1/5).* CONFIRMED. Term by term: block overhead (log(G+1)+L)/T = O(A^(-1/4) log A); -log(1-eta) <= 2 eta = O(A^(-1/16)); normalizer log(1+c_Z A^(-1/16)) = O(A^(-1/16)); out-of-window (log(1/eta)+L)P_out + 2 log(mu+3) sqrt(P_out) with P_out = mu/(p0 A delta)^2 = O(A^(-3/4)), giving O(A^(-3/8) log A) (the log^2 concavity is applied to Y+3 >= 3 > e, correct); theta(mu) + 1/(2mu) = O(A^(-1/5)) for mu > M_A (the e^(-mu/8) log mu term is super-polynomially small); bad-estimate case B_A Pr[|e|>delta] = O(A^(-1/8) log A) by Markov with E|e| = O(A^(-1/4)); small-mu case: (1/16 + 2/5) log A + O(1) <= kappa_A for A >= A0. All O(A^(-1/16)) or smaller, so Theorem 1's explicit rate holds, with non-explicit c, A0. The window-exit implication (|e_{t-1}| <= delta and Y_t outside W_s forces |N_t| > p0 A delta) uses p1/p0 <= 1 correctly; Step 3's recursion and the 1-Lipschitz clip are correct; the combination step needs kappa_A + cA^(-1/16) >= 0 and B_A >= 0 for large A, both true.
2. *Lemma 1.* CONFIRMED. Hilbert–Schmidt integral p1^(-1) log(1 + p1/(p0 y)) is integrable; r(K) >= c0 via K^m 1 >= c0^m 1; Krein–Rutman applies (compact, positive, closed total cone of L^2, r > 0); the kernel's corner singularity rightly rules out classical Jentzsch. Bootstrap x^(-1/2) -> x^(-1/4) (AM–GM kernel bound, y^(-3/4) integrable) -> bounded is correct, and the pointwise redefinition psi := rho^(-1) K psi~ gives K psi = rho psi everywhere (K psi = K psi~ since they agree a.e.). Lower bound psi >= rho^(-1) c0 ||psi~||_1 > 0. Hoelder-1/2: d/dx under the integral on [x/2,1], int_0^1 (p0 y + p1 x)^(-3/2) dy <= (2/p0)(p1 x)^(-1/2), giving |psi'| <= C x^(-1/2) and |psi(x)-psi(x')| <= 2C|sqrt x - sqrt x'| <= 2C|x-x'|^(1/2). phi defined on (0,1] with the stated bounds. Collatz–Wielandt via Tonelli and phi > 0 correct; the "inf f > 0" hypothesis could be weakened to f >= 0, f != 0 but is harmless.
3. *Lemma 2(b) weakening.* CONFIRMED sufficient: Theorem 2 needs only limsup beta <= 1 (reverse Fatou, beta <= 4). Proof checked (Chernoff lower tail with eps = mu^(-1/3)). Lemma 2(a) re-derived: Robbins, d'' = (t-1)^2/t, Poisson third central moment, log t >= (t-1) - 2(t-1)^2 on t >= 1/2, Chernoff e^(-mu/8); the constants assemble to theta exactly.
4. *Gaussian contrast (Remark 2).* CONFIRMED against the Carmon–Shamai restatement (arXiv:1401.1480, eqs. (6)–(8)): I_iid >= I_x(SNR_ZF-DFE), SNR_ZF-DFE = SNR exp((1/2pi) int log|H|^2); for two taps Jensen's formula gives geometric mean max(p0,p1). The previous sentence invoking degradedness was unnecessary (g = pmax exactly); replaced by the direct argument (see fixes).

**Other results, line by line:** Lemma 3 (genie; chain rule, Markov + channel conditional independence, matches Aminian et al. Thm. 2 lower bound with k = 1): CONFIRMED. Lemma 4 (change of variables, Jacobian p0/sqrt(mu_2), Gaussian max-entropy, E log mu_2 bookkeeping): CONFIRMED. Theorem 2 (integrability via pi <= c y^(-1/2); monotone convergence; reverse Fatou): CONFIRMED. Proposition 1 (extended-valued Gibbs; (log z)^+ <= z; equal marginals cancel the psi terms): CONFIRMED. Lemma 5 (index map j = n+2-t; geometric max-entropy bound (m+1)log(m+1) - m log m <= 1 + log(1+m)): CONFIRMED. Lemma 6 (Riemann-sum comparison incl. the extra unit interval, margin counts, 2 sqrt m bound, inf Z -> infinity): CONFIRMED. Theorem 1 assembly incl. the p1 > p0 transfer (extra O(log A / n)): CONFIRMED. Corollary 1: (a) strict CW with f = 1 for both tap orders; (b) (K1)(x) = 2(sqrt(1+rx) - sqrt(rx)) decreasing, so rho >= 2(sqrt(1+r) - sqrt r) and D1 <= log(sqrt r + sqrt(1+r)) = arsinh sqrt r (numerically 0.311/0.481/0.658/0.783/0.881 at r = 0.1/0.25/0.5/0.75/1, all above the certified D1); (c) mixed pairing <phi', K psi> gives strict decrease of rho(a, .); for p1 >= p0, p1 rho(p0,p1) = sqrt(p1) rho(1, p0/p1) with both factors increasing: CONFIRMED. Remark 5 consistency with LM (14), (17), (20) re-checked against the journal text.

**Numerics.** `python3 -I certify_table.py 8000 3` re-run (13 s): output identical, digit for digit, to `certify_table_N8000_output.txt` and to the Proposition 2 table. Rounding directions audited in `referee_rho_enclosure.py` (nextafter after each op; c enclosed in the correct direction for the decreasing cell integral; gamma_N with 1.01 safety and (1 ± 4u) factors; rho_hi from Kf(x_i)/f_i, rho_lo from Kf(x_{i+1})/f_i; fmt_dn = floor of lower endpoint, fmt_up = ceil of upper endpoint) and `certify_table.py` (D2 in mpmath iv with p1 from its decimal string): no error. Table 1 values checked in 30-digit arithmetic: (1/2)log 2 - (1/2)log(pi e/2) = -0.37921776..., printed upper bound -0.379217 is rounded up (correct); -(1/2)log(pi e/2) = -0.72579135... lies in [-0.725792, -0.725791].

**Primary sources (this round).** Lapidoth–Moser 2009, journal layout (author copy, moser-isi.ethz.ch/docs/papers/alap-smos-2009-1.pdf): Theorems 3–4, eqs. (14), (17), (19), (20), (31) read; eq. (20) holds for any dark current with alpha in [1/3,1] (peak-only is alpha = 1); the abstract confirms the upper bound uses duality plus escaping-to-infinity, matching the introduction's description. Aminian/Arjmandi et al., arXiv:1410.3988v2: Theorem 2 read verbatim (lower bound max I(X_{k+1};Y_{k+1}|X_{1:k}), upper bound max I(X_{1:k+1};Y_{k+1}) over stationary-consistent pmfs); journal metadata (TMBMC 1(2):188–201, 2015, author order Aminian, Arjmandi, Gohari, Nasiri-Kenari, Mitra) confirmed via Crossref; no high-SNR analysis there. Shamai–Ozarow–Wyner 1991 primary not accessible by legitimate routes (IEEE only; ISC abstract record read); Carmon–Shamai arXiv:1401.1480 eqs. (6)–(8) restatement read (non-blocking). Krein–Rutman / Schaefer: standard statement used, no theorem numbers cited (acceptable). Bibliography spot-checked via Crossref / arXiv API: Ahmadypour–Gohari T-IT 67(7):4710–4727 (2021); Fan–Zou–Gao–Chen–Wang arXiv:2612.15358v1 (9 Dec 2026); Yuan–Peng arXiv:2607.22234v2 (19 Nov 2026) — all match the .bib.

**Novelty searches (this round).** Web searches for Poisson ISI / photon-counting-with-memory high-SNR or large-peak capacity asymptotics, Markov inputs and transfer operators; found only deterministic identification over Poisson ISI (arXiv:2504.20550, arXiv:2211.11024), Aminian et al., memoryless high-photon-efficiency work (Wang–Wornell) and Poisson fading. No prior high-peak constant or ISI-penalty statement for any Poisson channel with memory. Novelty claim stands.

**Standalone / format.** No leakage terms in main.tex or references.bib; no amsthm or tableofcontents; abstract 242 words, one paragraph, no cites/refs/displays; IEEEkeywords present; all 26 bib entries cited, none missing; thanks/Acknowledgment/markboth/hypersetup compliant; the Acknowledgment states honestly that analytic results are not Lean-formalized.

**Fixes applied by the referee (main.tex):**
1. Proof of Lemma 6 (normalizer) moved to a new Appendix C, with a one-sentence roadmap in Section V (routine mechanics out of the main text, per §1.5).
2. Appendix D: the step function's last cell is now closed, so inf f > 0 as Lemma 1(iii) requires (previously f(1) = 0 with half-open cells — cosmetic, measure zero).
3. Remark 2: the degradedness sentence replaced by the direct argument (g = pmax via Jensen's formula; use the i.i.d. input optimal for the single-tap channel; per-symbol constraints).
4. Precise citations: Aminian et al. [Th. 2] for the memoryless-relaxation upper bound and for Lemma 3.
5. Remark 3 condensed (numbers given as gaps to the asymptote; values unchanged from `markov_lb_output.txt`); a duplicated rate sentence in Remark 1 merged into "Open problems"; an inessential float remark in Appendix D dropped. The Organization paragraph updated.
Result: `python3 scripts/check_papers.py --compile poisson-isi-high-peak-constant` gives 0 errors, 0 undefined references/citations, 0 overfull hboxes; 18 pages (body ends p. 14; Appendices A–D; references); `stamp_paper_dates.py --check` passes.

**Remaining issues.**
- *Blocking (Lean gate, §1.6):* all analytic numbered results (Lemmas 1–6, Theorems 1–2, Propositions 1, 3, Corollary 1) are `NONE` in the Lean map. Under §1.6 they cannot stand as numbered results in a validated preprint without Lean backing or an editorial ruling. Correctness therefore stays at 4/5.
- *Non-blocking:* SOW 1991 primary unread (secondary restatement only); journal versions of Aminian et al. and LSVW unread. Converse constants non-effective (an honest, disclosed limitation that lowers Significance, not Correctness).
- No mathematical errors found.

## Known Limitations / Fatal Weaknesses (if any)

- The Lean gate is unmet for all analytic results. Only Proposition 2 is backed (NUMERIC).
- The converse is non-effective. The rate O(A^(-1/16)) has unquantified constants (psi_max/psi_min, c_psi), and the normalizer overshoot is about 3x at A = 10^6.
- Two taps only. The L-tap (Mahler measure plus pressure) and average-power formulas are conjectures; the latter is consistent with LM at p1 = 0.
- Floating-point illustrations (Remarks 1 and 3) are uncertified and labelled so.

## Concrete Next Steps

1. Done in Round 2 (fresh-context referee): no mathematical errors; cosmetic fixes applied.
2. Formalize the analytic results in Lean 4 (or obtain an editorial ruling on the Lean gate for this Note).
3. Optional: read the journal versions noted above, and attempt an effective converse.
4. Coordinator: re-verify any backing Lean modules (`lake build`, kernel replay, `#print axioms`), run `stamp_paper_dates.py --check` and `check_papers.py --compile`, register the slug, and rebuild the site.
