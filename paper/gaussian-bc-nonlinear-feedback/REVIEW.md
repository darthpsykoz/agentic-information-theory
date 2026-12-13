---
paper: gaussian-bc-nonlinear-feedback
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: network-info-theory
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Drafting pass (Pass 0/1) only. The paper answers in the negative, for P <= 2.794e-3, the open question of Belhadj Amor-Steinberg-Wigger whether the control-theoretic linear-feedback schemes achieve the feedback sum capacity of the symmetric Gaussian BC. An explicit 81-letter nonlinear scheme has certified sum-rate slope >= 0.501299 nats/unit energy, against < 1/2 for every linear-feedback scheme, via a mismatched-decoding moment certificate evaluated exactly in rational arithmetic (two independent engines, bit-identical). Every proof step was re-derived and both engines re-run. Self-scores C4/N4/S3/E4 (Note track). Correctness cannot be 5/5 while Lemmas 1-4, Corollaries 1-2 and Theorems 1-2 have no Lean backing."
next_steps: "(1) Blocking Lean gate: formalize Lemma 2 (ln cosh polynomial bound), Lemma 3 (superletter mismatched-decoding achievability with the expected-power constraint), Lemma 4 (sign symmetry of the conditional energies), Lemma 1 (weighted barrier) and the glue to Theorems 1-2 in a PaperProofs module. Alternatively, obtain an explicit editorial ruling that a computer-assisted Note with Lean-backed benchmark and NUMERIC certificate may pass with the analytic lemmas proved in text. (2) Fresh-context adversarial referee pass (Pass 2) on main.tex: audit Lemma 3, the scheme intuition paragraph and the positioning claims. (3) Optional: check the published IEEE T-IT version of Belhadj Amor-Steinberg-Wigger 2015 for Cor. 2/3 and eq. (13) numbering; the arXiv v1 numbering is cited, as flagged in the bib note. Also obtain Ozarow-Leung 1984 and Bhaskaran 2008 to see whether their outer bounds narrow the slope window [0.501299, 1]. (4) Coordinator: stamp_paper_dates --check, check_papers --compile, register slug (done separately), rebuild site."
tags: [broadcast-channel, feedback, linear-feedback, sum-capacity, low-snr, capacity-per-unit-cost, mismatched-decoding, computer-assisted-proof, exact-arithmetic]
---

# Peer Review & Editorial Ledger: `gaussian-bc-nonlinear-feedback`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after the drafting pass (Pass 0/1) only.
- **Preprint category:** `Note Preprint`.
  - **For Note:** The contribution is one sharp, certified separation in a special regime, low SNR, together with a portable certification method. It answers a named open question in the negative, but only for $P\le2.794\times10^{-3}$. It does not determine the feedback sum capacity, its low-SNR slope, or the capacity region.
  - **Against Full Paper:** The size of the effect is tiny (0.26% in slope), and there is no structural understanding of optimal nonlinear schemes. Those two facts argue against Full Paper status. The referee of the underlying attempt suggested "short Full Paper or strong Note". The drafting agent chooses Note, because contribution depth, not length, governs the classification.
- **4-axis self-scores by the drafting agent (not a referee verdict):**
  - **Correctness & Rigor:** `4/5`.
    - Every analytic step was re-derived during drafting; see the log below. Both exact engines were re-run with bit-identical output.
    - It cannot be `5/5` under §1.6 while Lemmas 1–4, Corollaries 1–2 and Theorems 1–2 are `NONE`.
  - **Originality & Technical Novelty:** `4/5`.
    - This is the first scheme of any kind shown to beat the linear-feedback sum capacity, or the linear-feedback region, for private messages on the Gaussian BC with feedback (searches below).
    - The certificate is new in this context: a binary mismatched metric, the six-term $\ln\cosh$ polynomial bound, and exact Gaussian moments decided on exact rationals.
  - **Significance & Scope:** `3/5`.
    - It answers the open question of Belhadj Amor–Steinberg–Wigger negatively at low SNR. It also shows that the linear-feedback region, the best known inner bound, is not the capacity region.
    - Against this, the gain is 0.26% in slope (0.011 dB in $E_b/N_0$) and the regime is narrow.
  - **Clarity, Conciseness & Exposition:** `4/5`.
    - Section I has a roadmap (strongest prior result / barrier / new ingredient / sharpness) and Table I.
    - The proofs are short; certification mechanics are in Appendix A.
    - The PDF is 15 pages single-column.
- **Standalone compliance:** checked by grep.
  - `main.tex` and `references.bib` contain no repository paths, problem identifiers, agent or model names, or Lean declaration names.
  - Lean is mentioned only in the verification remark, the `\thanks` and the Acknowledgment.
  - The code is referred to as "the supplementary code".
- **Build check:** `python3 scripts/check_papers.py --compile gaussian-bc-nonlinear-feedback` gives 0 errors, 0 undefined references/citations and 0 overfull hboxes (final run recorded in Round 1).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **The effect is minute.** Slope $0.501299$ versus $0.5$ means 0.26% more sum rate per unit energy and 0.011 dB in minimum energy per bit. Engineering relevance is nil.
- **The regime is narrow.** Strict separation is shown only for $P\le2.794\times10^{-3}$ (symmetric) and $P\le4.97\times10^{-3}$ / $5.12\times10^{-3}$ (asymmetric). The question at moderate and high SNR, which is where the open question is usually posed, is untouched.
- **The method is "just" random coding plus numerics.**
  - Lemma 3 is a textbook GMI/threshold-decoding argument.
  - Lemma 2 is an elementary inequality.
  - The rest is a large exact computation. A referee could call it "a computer search that happened to cross 1/2".
- **Trust base.** The certificate trusts two Python programs (`fractions`/`int`). They agree bit for bit and are cross-checked by Monte Carlo, but they are not formally verified.
- **Why it is (probably) overcome for a Note.**
  - (a) The open question is explicit in the literature: BASW, Sec. I, quoted in the paper. A strict separation of any size settles its low-SNR case. It also overturns the natural conjecture that feedback does not help the BC to first order at low SNR.
  - (b) The separation is not a loophole. The scheme is causal, uses the same expected-power constraint as the linear-feedback benchmark, and the comparison is with the published linear-feedback capacity region.
  - (c) The certification method (mismatched binary metric + $\ln\cosh$ polynomial bound + exact Gaussian moments) is reusable for any polynomial feedback scheme, and it removes the uncontrolled Taylor remainder that blocks perturbative arguments.
- **If** a referee scores Novelty or Significance `<= 2`, the honest fallback is to keep the result in the attempt log and archive the manuscript.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Proposition 1 (closed form $\log_2t$ of the max sum rate over the region (4)–(5) with $h_1=h_2=h$; existence of the root $t>1$; strict bound $<h^2P/(2\ln2)$) | `InfoTheory.PaperProofs.GaussianBcFbLinearClosedForm.linearFbSumRate_symm_eq`, `.exists_cubic_root`, `.linearFbSumRate_symm_lt_slope` (also `.log2_root_lt`) | `MATCH` (see note 1) |
| Identification of the region (4)–(5) with the linear-feedback capacity region | Belhadj Amor–Steinberg–Wigger, arXiv:1404.2584v1, Cor. 2 with eqs. (26)–(28), (42)–(43) | `CITED` |
| Lemma 1 (weighted barrier, strict, all $\sigma_k^2$) | none. Lean has only the non-strict unweighted `linearFbSumRate_le_slope`. | `NONE` |
| Lemma 2 ($\ln\cosh y\le y^2/2-y^4/12+y^6/45$) | none (grid check in `code/mc_and_checks.py` (B) is a sanity check only) | `NONE` |
| Lemma 3 (superletter mismatched-decoding achievability) | none | `NONE` |
| Corollary 1 (moment bound) | none (one line from Lemma 2) | `NONE` |
| Lemma 4 (equal conditional energies) | none for the general statement. For the four certified parameter sets it is confirmed in exact arithmetic by `code/engine_b.py` via `code/compare_engines.py` ("e(u) equal for all four u: True"). | `NONE` (`NUMERIC` for the four rows) |
| Proposition 2 (exact certificates, Table II) | `code/compare_engines.py` (runs `code/engine_a.py` and `code/engine_b.py`), output `code/compare_engines_output.txt`; `code/run_certificates.py` → `code/run_certificates_output.txt` | `NUMERIC` |
| Theorem 1 (sum-rate separation, $P\le P_A$; slope bound for $P\le P_0$; numbers at $P_0$) | Glue of Props. 1–2, Lemmas 3–4, Cor. 1. The constants at $P_0$ are `NUMERIC` (`compare_engines.py`: rate thresholds, $P_0$ and certified sum rounded down; $C_{\rm LF}(P_0)$ rounded up). | `NONE` (constants `NUMERIC`) |
| Corollary 2 (slope and $E_b/N_0$) | glue; dB values are plain float evaluations of closed-form constants (−1.6030137 dB, −1.5917454 dB) | `NONE` |
| Theorem 2 (asymmetric rate pairs outside $\mathcal C_{\rm LF}$) | glue of Lemma 1, Lemma 3, Lemma 4, Cor. 1, Prop. 2 | `NONE` |

Note 1. The Lean object `linearFbSumRate h h P` is `sSup` of $R_1+R_2$ over `InLinearFbRegion h h P`. That region is exactly (4)–(5) with $h_1=h_2=h$; its sum-constraint coefficient is $2|h_1h_2|$, which equals $2h^2$ here. `linearFbSumRate_symm_eq` holds for any $t>1$ solving the cubic, which matches "for any such root". The uniqueness of the root (convexity) is stated in the proof only. The paper says "max", and attainment is proved in the Lean lower-bound lemma `log2_le_linearFbSumRate_symm`. Lean was **not** run in this pass (instruction); the module's `run_cmd` axiom guard is present in source. The coordinator must re-run `lake build` and `leanchecker`.

## Reproduction (exact commands and expected outputs)

Run from `paper/gaussian-bc-nonlinear-feedback/code/` (Python 3.14.3; NumPy 2.4.4 only for `mc_and_checks.py`).

| Command | Runtime | Expected output |
|---|---|---|
| `python3 compare_engines.py` | ~2.5 min | `compare_engines_output.txt` |
| `python3 run_certificates.py R20sym R40sym R20_s1_s4 R20_s4_s1` | ~80 s | `run_certificates_output.txt` (identical, up to timing lines, to the original certificate run) |
| `python3 mc_and_checks.py 20000000` | ~30 s | `mc_and_checks_output.txt` |

**`compare_engines.py`.** For every row it prints:

- `engines identical (E,B1,B2): (True, True, True)`;
- `e(u) equal for all four u: True`;
- `W - E/2 > 0 exactly: True`.

It also prints the following values.

| quantity | expected value |
|---|---|
| $W/E$ floors: A / B / C / D | 0.501022 / 0.501299 / 0.500636 / 0.500891 |
| $P_0$ floors: A / B / C / D | $2.794542\times10^{-3}$ / $1.574026\times10^{-3}$ / $4.973370\times10^{-3}$ / $5.118417\times10^{-3}$ |
| Row B, certified sum at $P_0$ | $\ge1.1383717\times10^{-3}$ |
| Row B, $C_{\rm LF}(P_0)$ | $\le1.1349730\times10^{-3}$ |
| Row B, ratio | $\ge1.0029945$ |
| Row B, thresholds | $R_1\ge5.66944841\times10^{-4}$, $R_2\ge5.71426871\times10^{-4}$ |
| Row B, exact checks | $B_1\ge0.031831$, $B_2\ge0.032082$, $E\le0.127497$: all True |
| Row A, ratio | $\ge1.0027457$ |
| Bits in the numerator of $W-E/2$: A / B / C / D | 17968 / 31427 / 17844 / 17229 |

**`mc_and_checks.py`.** Energy $z$-scores are $+0.92$ (row A) and $-1.18$ (row B). The polynomial-bound values from simulated moments are within $10^{-4}$ of the exact $B_k$. The minimum of the $\ln\cosh$ grid difference is $-1.0\times10^{-16}$ (rounding).

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Items checked |
|---|---|---|---|
| Belhadj Amor–Steinberg–Wigger, IEEE T-IT 61(11):5976–5998, 2015 | arXiv:1404.2584**v1** (only arXiv version), full text read via `pdftotext`. Journal version not accessed. Its metadata (vol./no./pages/DOI 10.1109/TIT.2015.2473838) was taken from OpenAlex. | https://arxiv.org/pdf/1404.2584v1 | Sec. I: the open-question quote; [3]–[5] = Elia, Wu–Vishwanath–Arapostathis, AMF; the linear schemes outperform the nonlinear [10]–[12] on the SISO Gaussian BC. Sec. III-A: model, unit noise, gains, expected block power (8). Eq. (13): linear-feedback definition. Sec. III-C. Eqs. (26)–(28): Ozarow MAC region under sum power. Cor. 2, eqs. (42)–(45). Cor. 3, eq. (46). Numbering in the paper is cited from v1 (bib note). |
| Gastpar–Lapidoth–Steinberg–Wigger, IEEE T-IT 60(1):54–71, 2014 | arXiv:1003.6082 v3 (abstract page; PDF grep for "linear") | https://arxiv.org/abs/1003.6082 | Abstract: vanishing gap to full cooperation at high SNR for most correlations. The paper does **not** state that its scheme is linear-feedback, so the manuscript does not claim it (BASW call the ISIT-2011 version linear). |
| Ardestanizadeh–Minero–Franceschetti, IEEE T-IT 58(8):5267–5278, 2012 | arXiv:1102.3214v1 abstract | https://arxiv.org/abs/1102.3214 | LQG code; sum rate $\frac12\log(1+P\phi)$; extends Elia. |
| Wu–Minero–Wigger, IEEE T-IT 60(8):4553–4566, 2014 | arXiv:1307.5549v1 abstract | https://arxiv.org/abs/1307.5549 | Common message only; LF with message point strictly suboptimal; capacity the same with or without feedback. |
| Truong–Yamamoto, IEICE Trans. Fundam. E100-A(5):1165–1178, 2017 | arXiv:1404.2520 abstract page (v7 metadata) | https://arxiv.org/abs/1404.2520 | Posterior matching achieves the LF sum capacity in the symmetric case (no claim of exceeding it). |
| Ozarow–Leung 1984; Ozarow 1984 (MAC); El Gamal 1978; Shannon 1956; Schalkwijk–Kailath 1966; Kramer 2002; Elia 2004; Wu–Vishwanath–Arapostathis 2005; Shayevitz–Wigger 2013; Venkataramanan–Pradhan 2013; Wu–Wigger 2016; Bhaskaran 2008; Verdú 1990, 2002; Polyanskiy–Poor–Verdú 2011; Ganti–Lapidoth–Telatar 2000; Isserlis 1918; El Gamal–Kim 2011 | Not read in this pass. Bibliographic metadata was verified via OpenAlex, except WVA 2005, Shannon 1956, Isserlis 1918 and El Gamal–Kim, which use standard metadata and BASW's reference list. | OpenAlex API | Cited only for standard, well-known statements, with no theorem or equation numbers. WVA's pages (926–935) are from BASW's reference list. **Action for referee:** spot-check OL84 (outer bound) and Bhaskaran 2008 for whether they give a low-SNR slope bound below 1; the paper currently says only that they "may narrow" the window. |

**Novelty searches (2026-12-13).**

- WebSearch (extended): "Gaussian broadcast channel feedback nonlinear scheme strictly outperforms linear-feedback capacity region private messages".
- The earlier searches recorded in the underlying attempt and its referee report: LF optimality, minimum energy per bit with feedback, and nonlinear vs. LQG.

No published result shows any scheme beating the linear-feedback sum capacity or region for private messages on the Gaussian BC with feedback. The closest results are:

- Wu–Minero–Wigger (common message only);
- Truong–Yamamoto (posterior matching attains, but does not exceed, $C_{\rm LF}$);
- learned feedback codes (arXiv:2512.00608, arXiv:2411.04083), which make finite-blocklength or noisy-feedback claims and no capacity claim (not cited).

**Credit.** The qualitative low-SNR separation was first argued non-constructively, by a fourth-order expansion with an uncontrolled remainder, in internal unrefereed work of this project. That work is not a citable source, so it is not cited; the manuscript describes the expansion only as a heuristic origin (Remark 2). The manuscript's certificate (moment lemma + exact engines) is the rigorous version.

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

**Mathematical correctness: re-derivations.**

- **Prop. 1.**
  - Root existence: $g(1)=-2a<0$ and $g(1+2a)=2a[(2+2a)^2-(1+2a)]>0$. Uniqueness: $g''=6t+2>0$.
  - Upper bound, case split: the identity $2ax-x^2=a^2(1-\rho^2)$ at $x=a(1+\rho)$ was checked. So was the **equality** $2ax_0-x_0^2=(t^2-1)^2/t=2a(t-1)$ from $g(t)=0$; the paper states "$\le$", which is valid.
  - Attainment: $\rho=(t^2-1)/a-1\in[0,1]$ from $a\le t^2-1\le2a$.
  - Strict slope: $g(s)=4(v-u)(1+v)+v^3$ was expanded by hand. The identity $tg(s)-sg(t)=(s-t)(st(s+t+1)+1)$ was checked by expansion.
- **Lemma 1.** $\ln(1+x)<x$ for $x>0$. $R_k>0\Rightarrow x_k>0$. Compactness via projection of a closed subset of a box; the box bound is the cut-set-type bound on each $R_k$ implied by (5).
- **Lemma 2.**
  - $\varphi'=\psi$ and $\psi'=\tanh^2y-y^2+\frac23y^4$ re-derived.
  - $\tanh y\ge y-y^3/3$ on $y\ge0$.
  - Case $y\le\sqrt3$: $\psi'\ge y^6/9$. Case $y>\sqrt3$: $y^2(1-\frac23y^2)<0$.
- **Lemma 3.**
  - Rate bookkeeping: $\lambda=nP/E$, $N=\lfloor\lambda\ell/n\rfloor\ge\lambda\ell/n-1$. The union-bound exponent is $\ell(R\ln2-\lambda\theta/n)+\theta\to-\infty$ iff $\theta>nR\ln2/\lambda$, which is compatible with $\theta<\mu$ iff $R<P\mu/(E\ln2)$.
  - $q_k$ is a pmf. $\E_{u'}2q(u'|y)=1$.
  - Wrong codewords are independent of receiver $k$'s outputs: those outputs depend only on the true codewords and the noise.
  - Integrability: $|uT-\ln\cosh T|\le2|T|$.
  - Power: every codebook meets (2) because $e(u)\equiv E$. This uses the referee repair (b) of the underlying attempt, and supersedes the attempt's $\max_ue(u)$ argument.
  - Pairs strictly below the thresholds are achievable. This is referee repair (a): the threshold pair itself is only in the closure, so the paper states strict inequalities throughout.
  - The proof avoids mutual information entirely. This is the referee's suggested "simpler route", which merges the attempt's Claims 1–2.
- **Lemma 4 (new in this draft; replaces the referee's one-line symmetry remark).**
  - Map $\alpha$ (negate $U_2,Z^{(0)},Z^{(2)}$): phase 0 is odd, phase 1 is invariant because $U_1U_2S_{10}$ is invariant, and $X_n$ is odd. All four products flip: $U_1S_{10}$ (via $S_{10}$), $U_2S_{21}$ (via $U_2$), $S_{10}S_{11}$, $S_{21}S_{20}$.
  - Map $\beta$ (negate $U_1,U_2,Z^{(0)},Z^{(1)}$): phase 0 is odd, $U_1U_2S_{10}$ is odd, so phase 1 is odd and $X_n$ is invariant.
  - $\alpha$ and $\beta$ generate a transitive action on $\{\pm1\}^2$.
  - Engine 2's exact per-$u$ energies agree, for all four rows.
- **Scheme transcription.** The text of Section IV was compared line by line with `engine_a.py::build` and `engine_b.py::run`: $k_0=a_2c_0^2$, $k_1=a_1c_1^2$, $m_1=a_1\rho_1c_1$, $m_2=a_2\rho_2c_0$, and the sums over strictly earlier letters within the phase. $F_k$ matches (8).
- **Theorem 1 / Cor. 2 / Theorem 2.**
  - Units: nats per $n$-letter block divided by $n\ln2$ gives bits per use.
  - The $E_b/N_0$ claim uses that the sum rate exactly $0.501299P_0/\ln2$ is achievable, because $W/E=0.5012999\ldots>0.501299$ strictly. $10\log_{10}(\ln2/(2\cdot0.501299))=-1.6030137$ dB $<-1.6030$ dB.
  - LF: $E_b/N_0>\ln2=-1.5917454$ dB.
- **Outward rounding.**
  - $W/E$ floors use exact `Fraction` comparison.
  - $P_0$ floors use exact comparison.
  - Rate thresholds and the certified sum are rounded down with a $10^{-40}$ margin on 60-digit `Decimal` logs.
  - $C_{\rm LF}(P_0)$ is bounded above by $\log_2$ of the upper end of an exact rational bisection bracket, rounded up.
  - Ratio: lower over upper.
  - Abstract "0.0027945": $P_A\ge0.002794542$. Abstract "0.001574": $P_0\ge0.001574026$.
- **Units / normalization.** Slope in nats per unit energy (noise variance 1). The asymmetric rows use the $\sigma_k^2$-weighted sum, consistent with Lemma 1.

**Issues found against the source attempt and handled.**

1. The attempt's operational lemma stated the threshold pair as achievable. Repaired: strict inequalities, closure.
2. Codebook power: an exact symmetry proof (Lemma 4) replaces the $\max_u e(u)^2$ argument.
3. $\kappa\le2/3$ (an unrefereed enhanced-receiver bound) is **dropped**. The paper states only the cut-set bound $\kappa\le1$ and says that BC-specific outer bounds may narrow it.
4. The attempt's Claim 6(ii) (the [GEM12] audit and the correlated-noise duality) is omitted: it is internal and not independently verified.
5. The attempt's Claim 8 (float optimizer margins up to $R=80$, "saturates near 0.5016") is omitted: it was not re-run, and the referee did not check it. The discussion says only that rows A to B increase.
6. The attempt's Claim 5 (numerical match of the fourth-order coefficient) is not used. The heuristic remark no longer claims a numerical match.
7. GLSW is not claimed to be a linear-feedback scheme; the T-IT text does not say so.
8. BASW numbering is from arXiv v1. This is flagged in the bib note.

**Standalone and formatting.**

- Abstract: 231 words, one paragraph, no math displays and no citations.
- IEEEkeywords present; `\thispagestyle{plain}` present; `\markboth` short title; `\hypersetup` complete.
- The `\thanks` and Acknowledgment follow the exemplar pattern, with the Alphabet disclaimer verbatim.
- All 24 bib entries are cited (verified by the checker).

**Build.**

- `python3 scripts/check_papers.py --compile gaussian-bc-nonlinear-feedback`: the final run is clean for this slug.
- `python3 scripts/stamp_paper_dates.py --check`: run (result recorded below).

## Known Limitations / Fatal Weaknesses (if any)

- No Lean backing for the analytic lemmas or the main theorems. This is the blocking item.
- The gain is tiny and the regime is narrow. The slope window $[0.501299,1]$ is wide.
- Only independent noises are treated.

## Concrete Next Steps

1. Lean: a PaperProofs module for Lemmas 1–4 and the glue to Theorems 1–2.
   - Lemma 2 and Lemma 1 are elementary.
   - Lemma 3 needs i.i.d. random codebooks, the WLLN and Markov's inequality over a continuous-output superletter. No densities or mutual information are needed.
   - The exact-moment computation itself may remain `NUMERIC`, or be replaced by a reflective Gaussian-moment evaluator for row A (18k-bit rationals).
2. A fresh-context adversarial referee pass (Pass 2). Focus on Lemma 3 (ensemble symmetry, the "for every $\ell$" requirement, decoder measurability), the scheme-intuition paragraph in Sec. IV-A, and the positioning claims in Sec. I (Table I, "to our knowledge").
3. Optional source checks:
   - the published BASW numbering;
   - OL84 and Bhaskaran 2008 outer bounds at low SNR;
   - Ganti–Lapidoth–Telatar for the exact GMI statement.
4. Coordinator: re-verify the Lean module `GaussianBcFbLinearClosedForm` (`lake build`, `leanchecker`, `#print axioms`), run `stamp_paper_dates.py --check`, run `check_papers.py --compile`, and rebuild the site.
