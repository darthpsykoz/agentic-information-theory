---
paper: wiener-phase-noise-sub-bit-gap
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Strong Full-Paper candidate establishing a certified <0.900-bit uniform constant gap (<=0.623764 nats, <=0.89991 bits) for the discrete-time Wiener phase-noise channel via Toric Bayes-Fisher / Riccati-De Bruijn lower bounds and score-projected duality, zero-gap high-SNR mixture duality, and O((ln m)/m) block-genie approximations; Pass-2 fresh-context adversarial audit resolved six outward-rounding defects, one calculus sign error, and four proof-rigor gaps, leaving the manuscript held at major-update strictly pending machine-checked Lean 4 formalization under Section 1.6."
next_steps: "(1) Formalize the analytic theorems (Lemmas 1-4, Propositions 1-2, Theorems 1-5, Corollary 1) in Lean 4 under lean/InfoTheory/PaperProofs/ with standard-axiom guards and leanchecker replay. (2) Independently audit Lean-to-paper theorem correspondence (Section 1.6). (3) Register the slug in build.py, stamp dates, and promote to t-it-ready (full-paper) once all gates pass."
tags: [wiener-phase-noise, channel-capacity, constant-gap, fisher-information, de-bruijn-identity, output-duality, i-mmse]
---

# Peer Review & Editorial Ledger: `wiener-phase-noise-sub-bit-gap`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, gated strictly on Lean 4 formalization per Section 1.6; fresh-context Pass-2 adversarial review completed)
- **Preprint category:** `Full-Paper Preprint` — justified by contribution depth (not page count): synthesizes three genuinely new analytical mechanisms (Toric Bayes–Fisher / Riccati–De Bruijn multi-letter heat flow on $\mathbb{T}^{n-1}$, two-derivative unwrapped score projection + Laplace endpoint principle + zero-gap two-component mixture duality, and parameter-uniform $O((\ln m)/m)$ block-genie replacement/joining) that improve the best published uniform constant gap ($6.65$/$7.36$ bits) by more than $7\times$ to strictly below $0.900$ bits.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `3/5` *(analytic proofs and 36-digit outward-rounded interval/rational certificates fully re-audited in Pass 2 with all nine mathematical/rounding defects fixed and zero known remaining gaps; held below `5/5` strictly until Lean 4 formalization under §1.6 is complete)*
  - **Originality & Technical Novelty:** `4/5` *(exact Bayes–Fisher update on $\mathbb{T}$ + isotropic torus heat flow + scalar Riccati fixed point; exact rational score projection + sharp $\mathrm{erfcx}$ + zero-gap mixture duality; parameter-uniform $O((\ln m)/m)$ Gaussian-replacement block approximation)*
  - **Significance & Scope:** `4/5` *(slashing the uniform constant gap on the classical discrete-time Wiener phase-noise channel from $6.65$/$7.36$ bits to $< 0.900$ bits, eliminating the low-drift lookback floor, and unifying finite-SNR and Lapidoth high-SNR regimes; capped at 4/5 because exact finite-SNR capacity and the oversampled continuous-time pre-log remain open)*
  - **Clarity, Conciseness & Exposition:** `4/5` *(clean IEEEtran layout, Table I quantitative prior-art positioning, high-level proof roadmaps, routine polynomial/interval and quadrature mechanics relegated to Appendices A–B, zero repository leakage)*
- **Standalone compliance:** Zero codebase/catalog leakage verified (`check_papers.py` clean).
- **Build check:** `tectonic -X compile main.tex` and `check_papers.py --compile` — verified in Round 2 (0 errors, 0 undefined refs/cites, 0 bookmark warnings, 0 overfull hboxes).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE Trans. Inf. Theory* Associate Editor could argue against publication on four grounds:
1. **No exact finite-SNR capacity or oversampled pre-log:** The manuscript still leaves open the exact finite-SNR capacity $C(P, t)$, the structure of capacity-achieving input processes with memory, and the major bandwidth-constrained oversampled pre-log question (Ghozlan–Kramer 2017; Barletta–Rini 2020).
2. **Computer-assisted finite certification for the sub-$0.900$-bit constant:** Although Theorem~\ref{thm:riccati}(a), Theorem~\ref{thm:mixture}, and Theorem~\ref{thm:block} are purely analytic, certifying the explicit uniform constant $< 0.900$ bits in Theorems~\ref{thm:converse} and~\ref{thm:gap} uses finite exact rational polynomial certificates and 36-digit outward-rounded interval arithmetic over $688$ $r$-nodes and $25$ $t$-subintervals. A skeptical referee may question whether a purely analytic sub-$1$-bit elementary gap exists.
3. **Standard high-level toolkit overlap:** The one-step genie (Durisi et al. 2013), output duality (Lapidoth–Moser 2003; Khanzadi et al. 2015), vector I-MMSE (Guo–Shamai–Verdú 2005), and i.i.d. Gaussian achievability are classical templates.
4. **Pending Lean 4 verification (§1.6):** Under this project's formal-verification gate, no manuscript can be promoted to `t-it-ready` while analytic theorems remain unformalized in Lean 4.

**Why Objections 1–3 are overcome (while Objection 4 holds the paper at `major-update`):** Improving the global uniform constant gap on a foundational channel-with-memory model by more than $7\times$ (from $6.65$/$7.36$ bits to $< 0.900$ bits) while simultaneously eliminating the low-drift lookback floor via a genuinely new circular Bayes–Fisher / Riccati–De Bruijn mechanism on $\mathbb{T}^{n-1}$, proving a self-contained non-asymptotic zero-gap mixture converse against Lapidoth's asymptote, and establishing parameter-uniform $O((\ln m)/m)$ effective computability easily clears the *IEEE T-IT* Full Paper bar on novelty and significance. Objection 4 is strictly binding under §1.6 and is the explicit reason `editorial_status` is held at `major-update`.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

All finite numerical certificates are independently verified by `attempts/wiener-phase-noise-capacity/code/verify_wiener_phase_audit.py` (stdlib only, 36-digit outward-rounded `Decimal` intervals + exact `Fraction` polynomial positivity, exit `0`). Lean 4 formalization of the analytic statements is pending.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma~\ref{lem:prelim} (Existence, symmetrization, one-step genie) | Pending Lean 4 formalization (one-step genie also in Durisi et al. 2013) | `NONE` |
| Lemma~\ref{lem:bayes-fisher} (Circular Bayes–Fisher, Stam, toric de Bruijn) | Pending Lean 4 formalization | `NONE` |
| Theorem~\ref{thm:riccati} (Toric Riccati–De Bruijn lower bounds) | Pending Lean 4 formalization (`verify_wiener_phase_audit.py` Part C checks $\Phi_{\mathrm{Ric}}$ asymptotics) | `NONE` |
| Corollary~\ref{cor:hi-snr} (High-SNR Gaussian rate gap) | Analytic part pending Lean 4; $\Psi(R) - \frac{1}{2}\ln R \le 0.096194$ certified in `verify_wiener_phase_audit.py` Part B5 | `NONE` |
| Proposition~\ref{prop:score} (Two-derivative score projection & circular comparison) | Pending Lean 4 formalization | `NONE` |
| Lemma~\ref{lem:laplace} (Laplace endpoint principle, $f(b)$ concavity, sharp $\mathrm{erfcx}$) | Pending Lean 4 formalization | `NONE` |
| Theorem~\ref{thm:converse} (Elementary three-branch converse $U_{\mathrm{sharp}}$) | Analytic part pending Lean 4; finite polynomial & tangent checks certified in `verify_wiener_phase_audit.py` Parts B1–B3 | `NONE` |
| Theorem~\ref{thm:mixture} (Asymptotically exact two-component mixture duality) | Pending Lean 4 formalization | `NONE` |
| Theorem~\ref{thm:gap} (Certified sub-$0.900$-bit uniform constant gap) | Analytic reductions pending Lean 4; finite enclosure ($\le 0.623764$ nats $= 0.89991$ bits) certified in `verify_wiener_phase_audit.py` Parts B1–B6 | `NUMERIC` *(analytic reductions pending Lean)* |
| Lemma~\ref{lem:phase-comp} (Phase-information comparison) | Pending Lean 4 formalization | `NONE` |
| Theorem~\ref{thm:block} (Parameter-uniform $O((\ln m)/m)$ block-genie approximation) | Pending Lean 4 formalization ($D_4/(4\ln 2)$ enclosed in `verify_wiener_phase_audit.py` Part A1) | `NONE` |
| Proposition~\ref{prop:computable} (Effective computability of $G_m(P, t)$) | Pending Lean 4 formalization | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Lapidoth (2002) | IEEE ITW 2002 metadata & high-SNR formula cross-checked via ETH/Chalmers indexes and Khanzadi et al. (2015) Eq. (76) | `https://arxiv.org/abs/1503.08644` | High-SNR expansion $\frac{1}{2}\ln(P/2) + \ln(2\pi) - h(W \bmod 2\pi) + o(1)$; ITW Oct. 2002, pp. 1–4 |
| Lapidoth & Moser (2003) | Published *IEEE Trans. Inf. Theory*, vol. 49, no. 10, pp. 2426–2467, Oct. 2003 | Verified via web bibliographic index | Output duality theorem; $\mathbb{E}[\ln|\mu + Z|^2] = \ln|\mu|^2 + E_1(|\mu|^2)$ |
| Guo, Shamai & Verdú (2005) | Published *IEEE Trans. Inf. Theory*, vol. 51, no. 4, pp. 1261–1282, Apr. 2005 (and arXiv:cs/0412108) | `https://arxiv.org/abs/cs/0412108` | Theorem 2, Eq. (22) (vector I-MMSE relation) |
| Stam (1959) | Published *Inf. Control*, vol. 2, no. 2, pp. 101–112, Jun. 1959 | Verified via Semantic Scholar / Scilit | Fisher information inequality for sums of independent random variables |
| Barbieri & Colavolpe (2011) | Published *IEEE Trans. Commun.*, vol. 59, no. 12, pp. 3223–3228, Dec. 2011 | Verified via Univ. Parma repository index | Auxiliary-channel discretized phase-noise rate bounds |
| Durisi et al. (2013) | Published *Proc. ITA*, Feb. 2013, pp. 1–7 (Chalmers institutional fulltext) | `https://publications.lib.chalmers.se/records/fulltext/172842/local_172842.pdf` | Proposition 1, Eq. (10) (symmetrization and one-step genie) |
| Barletta et al. (2014) | Published *IEEE Trans. Inf. Theory*, vol. 60, no. 7, pp. 3834–3844, Jul. 2014 | Verified via DBLP | Markov continuous-state phase-noise rate bounds |
| Khanzadi, Durisi & Eriksson (2015) | Published *IEEE Trans. Commun.*, vol. 63, no. 9, pp. 3218–3231, Sep. 2015 | Verified via Chalmers / Lund indexes | SIMO/MISO phase-noise capacity (distinguished from Khanzadi–Krishnan–Söder–Eriksson 2015) |
| Khanzadi, Krishnan, Söder & Eriksson (2015) | Published *IEEE Trans. Commun.*, vol. 63, no. 11, pp. 4174–4184, Nov. 2015 (and arXiv:1503.08644 v3) | `https://arxiv.org/abs/1503.08644` | Section IV Gamma-duality derivation (Eq. (39)), high-SNR Eq. (76); corrected prior page-range typo (4174–4184 vs. 4166–4177) |
| Ghozlan & Kramer (2017) | Published *IEEE Trans. Inf. Theory*, vol. 63, no. 4, pp. 2376–2393, Apr. 2017 (and arXiv:1503.03130) | `https://arxiv.org/abs/1503.03130` | Continuous-time / oversampled integrate-and-dump Wiener phase-noise models and pre-log |
| Barletta & Rini (2017) | Published *Proc. IEEE ISIT*, Aachen, Jun. 2017, pp. 411–415; full version arXiv:1701.04982 v1 | `https://arxiv.org/abs/1701.04982` | Abstract, Theorems IV.2 and V.1, Eqs. (39)–(42) (6.65-bit uniform constant gap) |
| Barletta & Rini (2020) | arXiv:2001.07485, Jan. 2020 | `https://arxiv.org/abs/2001.07485` | Theorems 4–5, Eqs. (21)–(23) (oversampled outer bounds; quotes 7.36-bit gap for symbol-spaced model) |
| Farsi et al. (2025) | Published *IEEE Trans. Inf. Theory*, vol. 71, no. 9, pp. 6912–6931, Sep. 2025 (and arXiv:2405.05709) | `https://arxiv.org/abs/2405.05709` | Corrected author list (Farsi, Joudeh, Liga, Alvarado, Karlsson, Agrell) and journal publication metadata |

## Round-by-Round Review Log

### Round 1 (2026-12-14, Pass-1 clean-context drafter)
- **Mathematical correctness:** Synthesized and independently checked every proof step from the four prior attempts:
  1. Re-verified the exact Schur-complement identity in Proposition~\ref{prop:score}(a), showing that $2 + 2s/F^2 + 1/(F(1+F)) = (2(1-z)^2 + z(1-z^2) - z^2/t)/(1-z)^2$ holds identically for all $t > 0$ and $s \ge 0$, immediately guaranteeing denominator positivity and $w_t(z) \le 1/2$ without separate case analysis.
  2. Strengthened Theorem~\ref{thm:mixture} with a completely self-contained 6-line non-asymptotic proof of $\frac{1}{2}\ell_0(s) - J(s) \le -\frac{1}{2}\ln(4\pi/e) + H_b(\frac{1}{2}\mathrm{erfc}(\sqrt{s})) + 1/s + \sqrt{\pi/2}\,e^{-s/4}$ via the exact identity $\frac{1}{2}\ell_0(s) - J(s) = 1 - \ln 2 - h(R_s)$ and conditioning on $(Z_I, \mathbf{1}_{Z_R > -\sqrt{s}})$.
  3. Re-ran `attempts/wiener-phase-noise-capacity/code/verify_wiener_phase_audit.py` (exit `0` in `17.12s`) and enforced strict outward rounding on every printed constant (e.g., $\le 0.60441$ bits for $c_0/\ln 2 = 0.6044005\dots$, $\le 0.24318$ bits for the certified $\Psi$ high-SNR gap $0.2431777\dots$, and $\le 0.89990$ bits for the global uniform gap).
  4. Verified Stage 1 of Appendix~\ref{app:block} cleanly gives $H_b(a) + a m \ln(1 + P/a)$ without extra entropy slack even when $\Pr(X^m = 0^m) > 0$.
- **Novelty & literature check:** Caught and corrected three citation errors from prior attempt notes (`arXiv:2405.05709` authors and 2025 IEEE T-IT publication; Khanzadi–Krishnan–Söder–Eriksson 2015 page range 4174–4184; Barbieri–Colavolpe Dec. 2011 IEEE TCOM vol. 59 no. 12 pp. 3223–3228). Verified 0 uncited BibTeX entries.
- **Standalone & formatting check:** Verified `IEEEtran` single-column 12pt with `newtxtext`, no `amsthm`, no `\tableofcontents`, single-paragraph abstract ($\approx 220$ words), clean `\markboth`, `\thispagestyle{plain}`, `\hypersetup`, verbatim Alphabet Inc. employer disclaimer in Acknowledgment, honest Lean-pending disclosure in `\thanks` and Remark~\ref{rem:verification}, and zero repository leakage.
- **Note on `category`:** Used `channel-capacity` (matching `CATEGORY_LABELS` in `build.py` and `problems/wiener-phase-noise-capacity.md`).

### Round 2 (2026-12-14, Fresh-Context Adversarial Referee)
- **Full line-by-line mathematical & numerical audit:** Independently audited every proof step, boundary case, calculus identity, outward-rounded decimal, and citation across Sections I–VI, Appendices A–B, `references.bib`, and `attempts/wiener-phase-noise-capacity/code/verify_wiener_phase_audit.py` (re-run exit `0` in `17.19s`, plus independent 12-digit outward-rounding and quadrature checks in Python).
- **Critical catches fixed directly in `main.tex`:**
  1. **Six outward-rounding violations (§1.5(1)):** Python's `{x:.6f}`/`{x:.5f}` console formatting in `verify_wiener_phase_audit.py` rounded to *nearest* rather than *ceiling*, causing six printed upper bounds in Round 1 to fall slightly below the certified 36-digit interval endpoints:
     - Global uniform gap `0.623763458473` nats (`0.899900448227` bits) corrected from `0.623763` / `0.89990` to **`0.623764` nats / `0.89991` bits** (still strictly `< 0.900` bits; `L_sharp := max(0, U_sharp - 0.6238)` remains strictly valid).
     - Subinterval B tail `0.615538320299` nats (`0.888034082172` bits) corrected to **`0.615539` nats / `0.88804` bits**.
     - Subinterval C gap `0.613746130890` nats corrected to **`0.613747` nats** (`0.88545` bits was already rounded up).
     - Part B4 bound `0.483410430119` corrected to **`0.483411`**.
     - Part B5 tail constant `0.096193014349` corrected to **`0.096194`** (Corollary~\ref{cor:hi-snr}'s `-0.16856` nats / `-0.24318` bits remain strictly valid).
     - Part B2 derivative bound `2.223299262612` corrected to **`2.223300`**.
  2. **Inaccurate numerical estimate for $c_\Psi$:** High-precision Gauss–Legendre quadrature ($n = 200$ with $s^4$ singularity resolution) showed $c_\Psi = \lim_{r \to \infty}(\Psi(r) - \frac{1}{2}\ln r) \approx 0.08759$ (not `~0.086`), giving a true $\Psi$ high-SNR gap of $\approx 0.231$ bits (not `~0.229` bits) and excess $\approx 0.043$ bits (not `"within 0.041 bits"`). Corrected Abstract (citing the certified `0.056` bits and numerical `~0.043` bits), Section I.B, and Corollary~\ref{cor:hi-snr}.
  3. **Missing symmetrization step in Lemma~\ref{lem:prelim}(c):** The identity $h(Y_k) - h(Y_k \mid X_k, \Theta_{k-1}) = I(X_k; Y_k \mid \Theta_{k-1})$ fails for non-circularly-symmetric inputs (e.g., deterministic $X_k = 1$). Fixed by invoking Lemma~\ref{lem:prelim}(b) at the start of the proof of~(c) so $h(Y_k) = h(Y_k \mid \Theta_{k-1})$.
  4. **Invalid finiteness argument for $c_\Psi$ in Corollary~\ref{cor:hi-snr}:** Replaced the broken justification `"is bounded below since \Psi(r) \ge 0"` with an explicit 2-line integrability bound $\mathbb{E}[c/(u(u+c))] \le (\ln(1+2u) + e^{-1})/u^2 \in L^1([1, \infty))$.
  5. **Calculus sign error in Appendix~\ref{app:block}:** In the Gaussian-smoothing entropy derivative (Stage 2), integration by parts on $+\int (1+\ln p_u)\nabla\cdot(p_u \mathbb{E}[A'-A \mid Y_u])$ yields $-\int \nabla\ln p_u \cdot \mathbb{E}[A'-A \mid Y_u]\,p_u = +2\,\mathbb{E}[\langle \mathbb{E}[Z^m \mid Y_u], \mathbb{E}[A'-A \mid Y_u]\rangle]$ (previously printed with reversed sign `-2`, verified on 1D Gaussian scaling).
  6. **Logical gap in Theorem~\ref{thm:mixture} high-SNR limit:** Replaced $e^{B - A} = O(P^{-1/4})$ (which lacked a lower bound on $A$) with monotonicity of $\ln(e^a + e^b)$ applied directly to the explicit upper bounds $\overline{A}(P, s_*)$ and $\overline{B}(P, s_*)$.
  7. **Additional rigor & notational cleanups:** Extended Lemma~\ref{lem:bayes-fisher}(b) with the $0^{-1} = \infty$ convention for $F(U_i) = 0$ (closing any pointwise zero-Fisher edge case in Theorem~\ref{thm:riccati}); fixed the phase-increment index clash ($W_k^{(t)} := W_{k+1}$ independent of $\Theta_1 = \Theta_0 + W_1$) and redundant $\mathbb{E}_{R^n}[h(\boldsymbol{\Delta}^{(t)} \mid R^n)]$ notation in Theorem~\ref{thm:riccati}; corrected Tonelli to Fubini (with explicit $L^1$ domination) in Lemma~\ref{lem:laplace}(a); added explicit $d$-monotonicity justification at $s = 1.5$ in Theorem~\ref{thm:converse}.
- **Verified without defect:** Exact Schur-complement identity and $K_t'(s) \ge z + z^2 w_t(z)$ in Proposition~\ref{prop:score}; Theorem~\ref{thm:mixture}'s new 6-line non-asymptotic proof of~\eqref{eq:J-nonasymp} (verified analytically and numerically at $s \in \{0.01, 0.5, 1, 2, 5, 10, 50\}$); Lemma~\ref{lem:laplace}(b)--(c); Möbius-perspective convexity, $T'(y)$ formula, and complete coverage of $(0, \infty)^2$ in Theorem~\ref{thm:gap} and Appendix~\ref{app:interval}; block-genie cancellation of $\mathbb{E}[J(T)]$ and $D_m$ in Theorem~\ref{thm:block}; 13/13 `.bib` entries cited and IEEE-abbreviated; zero repository leakage; abstract $\le 250$ words (single paragraph, no displayed math/`\ref`/`\cite`).
- **Disposition:** Keep `editorial_status: major-update` strictly pending machine-checked Lean 4 formalization under §1.6. Ready for `Full-Paper Preprint` promotion once Lean proofs pass kernel replay and correspondence audit.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking (§1.6):** Machine-checked Lean 4 proofs of the analytic results do not yet exist (`lean_status: pending`).
- **Non-blocking:** The direct PDF of Lapidoth (ITW 2002) was not fetched locally; its high-SNR expansion was cross-checked against Khanzadi et al. (2015) Eq. (76), Lapidoth–Moser (2003), and our own Theorem~\ref{thm:mixture} + Corollary~\ref{cor:hi-snr} proofs (which independently establish the exact constant $\frac{1}{2}\ln(P/2) + \ln(2\pi) - h(W_t \bmod 2\pi) + o(1)$ from both above and below).

## Concrete Next Steps

1. Formalize the core analytic lemmas and theorems (Lemmas~\ref{lem:prelim}–\ref{lem:phase-comp}, Propositions~\ref{prop:score}–\ref{prop:computable}, Theorems~\ref{thm:riccati}–\ref{thm:block}, Corollary~\ref{cor:hi-snr}) in Lean 4 under `lean/InfoTheory/PaperProofs/` with standard-axiom guards and `leanchecker` replay.
2. Independently verify Lean-to-paper correspondence for every numbered theorem, lemma, proposition, and corollary per §1.6.
3. Upon clearing all gates, run coordinator kernel checks, register `wiener-phase-noise-sub-bit-gap` in `build.py`, run `scripts/stamp_paper_dates.py --compile`, and promote to `t-it-ready` (`paper_type: full-paper`).
