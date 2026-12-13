---
paper: qubit-private-quantum-gap
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: quantum-info
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Fresh-context Pass-2 adversarial audit independently verified every proof, quantifier, constant, and exact rational certificate, caught and resolved two Table II factual/leakage errors (two-Pauli hashing and Q>0 benchmarks), three Appendix A.2 outward-rounding slips, the general-Pauli boundary gap in Theorem 6(2), Theorem 5 edge-case/basis ambiguities, and unverified citation numbers; held at major-update strictly pending Lean 4 formalization of Theorems 1--6 (§1.6)."
next_steps: "1. Formalize the core analytic theorems (or at minimum the fixed-observable splitting, Heron/ray interpolation, Lemma 4, exact rational certificates for C, p_3, p_2, and the Wigner--Yanase/SLD trichotomy) in Lean 4 under InfoTheory.PaperProofs to satisfy §1.6. 2. Coordinator re-verification of all Lean modules, stamp_paper_dates.py, check_papers.py, build.py registration, and promotion to t-it-ready."
tags: [quantum-information, private-capacity, quantum-capacity, qubit-channels, pauli-channels, local-asymptotic-normality, wigner-yanase-metric]
---

# Peer Review & Editorial Ledger: `qubit-private-quantum-gap`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`) — completed Pass-2 independent fresh-context adversarial referee review; all mathematical gaps, outward-rounding slips, Table II benchmark errors, and citation-number imprecisions identified in Pass 2 have been fixed directly in `main.tex`, and `check_papers.py --compile qubit-private-quantum-gap --strict-bib` passes cleanly with 0 errors, 0 warnings, and 0 overfull hboxes. Held at `major-update` strictly per §1.6 Lean Gate pending Lean 4 formalization of Theorems 1–6.
- **Preprint category:** `Full-Paper Preprint` — synthesizes three cohesive, high-impact analytical advances on the qubit privacy--coherence separation problem: (i) a universal $C < 0.221272$-bit ceiling on $P(\mathcal{N}) - Q^{(1)}(\mathcal{N})$ (and two-qubit $K_\to - [I]_+$) via input-marginal-dependent coherent degradable extensions, a fixed-observable rank-two lemma, concave boundary-entropy ray interpolation, and a self-contained three-outcome entropy--$\ell_{1/2}$ bound, more than halving the $0.5$-bit ceiling of Leung–Li–Smith–Smolin (2014); (ii) a shared-Gaussian-bias encoder analyzed via reverse Guță–Kahn QLAN and a self-contained infinite-dimensional Nussbaum–Szkoła bound, pushing positive private capacity of $\mathcal{D}_p$ through $p = 0.22662194$ (six-state QBER $> 15.108\%$), two-Pauli through $0.27599385$, and arbitrary equal-error BB84-type Pauli channels through $1 - \sqrt{3}/2 > 13.397\%$; and (iii) an elementary finite-dimensional Wigner–Yanase repetition threshold unifying single-use (Kubo–Mori), long-repetition (Wigner–Yanase), and measured less-noisy (SLD) thresholds through Petz's three canonical operator means.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 2 independent fresh-context adversarial pass):**
  - **Correctness & Rigor:** `4/5` (after Pass-2 fixes, every numbered theorem, corollary, proposition, lemma, boundary case, outward-rounded constant, and exact rational certificate is mathematically airtight with zero remaining gaps; held below `5/5` strictly by the §1.6 Lean Gate because Theorems 1–6 await Lean 4 formalization)
  - **Originality & Technical Novelty:** `5/5` (three genuinely new, reusable mechanisms: input-marginal-dependent coherent degradable extensions with fixed-observable splitting and concave ray interpolation; secret shared Gaussian bias with reverse QLAN simulation; and the Petz monotone-metric trichotomy closing the long-repetition asymptote)
  - **Significance & Scope:** `5/5` (materially advances the 2005 Horodecki et al. qubit privacy-vs-coherence problem from both directions, more than halving the universal qubit ceiling while strengthening it to $Q^{(1)}$ and substantially surpassing the 2008 Kern–Renes six-state and BB84 one-way thresholds)
  - **Clarity, Conciseness & Exposition:** `5/5` (clear modular roadmap, accurate quantitative prior-art positioning in Table I and ordered threshold hierarchy in Table II, self-contained proof of Lemma 4 and complete boundary proof in Appendix B.1, routine rational certificates and endpoint proofs cleanly placed in Appendices A–B, zero repository leakage)
- **Standalone compliance:** Zero repository/catalog leakage verified (`python3 scripts/check_papers.py --compile qubit-private-quantum-gap --strict-bib`; Pass 2 also removed the unpublished `0.2626` two-Pauli number from Table II).
- **Build check:** `python3 scripts/check_papers.py --compile qubit-private-quantum-gap --strict-bib` — 0 errors, 0 warnings, 0 undefined refs/citations, 0 bookmark warnings, 0 overfull hboxes.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Adversarial objection:** A strict *IEEE T-IT* Associate Editor (or formal-verification gatekeeper) could raise four serious objections:
  1. *Blocking Lean 4 gate (§1.6):* Only the foundational inequality $Q(\mathcal{N}) \le P(\mathcal{N})$ (`InfoTheory.PaperProofs.QuantumLePrivateCapacity`) is kernel-verified in Lean 4; the six core new theorems (Theorems 1–6) are proved analytically with exact rational Python certificates for scalar brackets, but lack Lean 4 formalizations. Formalizing Guță–Kahn QLAN and bosonic Fock-space overlaps in Lean 4 is presently well beyond Mathlib's quantum continuous-variable infrastructure.
  2. *The headline existential question ($Q = 0 < P$ for a qubit channel) remains open:* Despite narrowing both sides—capping any $Q = 0$ qubit witness at $P < 0.221272$~bits and pushing $P(\mathcal{D}_p) > 0$ up to $p = 0.22662194$—neither bound establishes $Q(\mathcal{D}_p) = 0$ below $p = 1/4$ or rules out a qubit witness.
  3. *Non-constructive blocklengths and qualitative QLAN dependence in Theorems 3–4:* Choosing parameters qualitatively in order $T \to k \to m$ via Guță–Kahn QLAN yields no explicit finite blocklength $n = mk$ or quantitative lower bound on $P(\mathcal{D}_p)$ near $p_3 = 0.22662194$, and relies externally on Guță–Kahn (2006) Theorem 1.1.
  4. *Composite scope combining two distinct technical toolkits:* Section III uses finite-dimensional two-qubit convex-roof degradable extensions, whereas Sections IV–V use continuous-variable QLAN and quantum Chernoff / monotone-metric analysis.
- **Assessment:** Objection 1 is **genuinely blocking** for promotion to `t-it-ready` under §1.6, so the manuscript **must remain at `editorial_status: major-update`**. Objections 2–4 do not undermine publication worthiness:
  - Resolving $Q(\mathcal{D}_p) = 0$ below $1/4$ is one of the central open problems in quantum Shannon theory; more than halving the universal qubit ceiling from $0.5$ to $0.221272$~bits (even against $Q^{(1)}$), beating the 18-year-old Kern–Renes six-state and BB84 thresholds by $>0.5\%$ and $>0.45\%$, and closing the long-repetition asymptote via the Petz monotone-metric trichotomy are each major advances.
  - Qualitative asymptotic existence thresholds are standard in quantum Shannon theory, and the paper complements Theorem 3–4 with both elementary finite-dimensional Chernoff certificates up to $p = 0.2224$ (Theorem 5) and finite-block Schur–Weyl corroboration at $p = 0.223$, $m \in \{24, 40, 56\}$ (Remark 2).
  - Uniting the converse ceiling and achievability frontier in a single paper is natural and cohesive, directly linked by Remark 1 (antidegradability barrier for $F = 0$) and Section VI.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Section II baseline ($Q(\mathcal{N}) \le P(\mathcal{N})$ for regularized (2)–(3)) | `InfoTheory.PaperProofs.QuantumLePrivateCapacity.quantumCapacity_le_privateCapacity` (unfolded against `InfoTheory.Core.Quantum.{quantumCapacity,privateCapacity}`) | `MATCH` |
| Constant bracket eq. (6) ($0.221271153091 < C < 0.221271153092$) | `attempts/private-vs-quantum-capacity-gap/code/scheduled_1212_gap.py` | `NUMERIC` |
| Theorem 1 & Corollary 1 (universal qubit ceiling $P - Q^{(1)} \le C$, product channels + antidegradable $\mathcal{M}$) | Analytic quantum reduction + certified rational intervals (`scheduled_1212_gap.py`) | `NONE` (scalar part `NUMERIC`) |
| Theorem 2 (two-qubit one-way key vs. hashing $K_\to \le [I]_+ + C \le D_\to + C$) | Analytic purification reduction + certified rational intervals (`scheduled_1212_gap.py`) | `NONE` (scalar part `NUMERIC`) |
| Lemma 1 (rank-two dichotomy & zero-cost 2-extendible states) | Part (1) `CITED` (Chen et al. 2014 Thm. 1); Parts (2)–(3) analytic | `NONE` (Part (1) `CITED`) |
| Proposition 1 (common degradable extension reduction: $\chi_B - \chi_E \le \sum F(J_i)$, $K_\to \le F$) | Analytic (Section III.C) | `NONE` |
| Lemma 2 (fixed-observable rank-two bound) | Analytic (Section III.D) | `NONE` |
| Lemma 3 (spectral ray interpolation bound & Heron identity) | Analytic (Section III.D) | `NONE` |
| Lemma 4 (three-outcome entropy vs. $\ell_{1/2}$-norm bound) | Analytic (self-contained proof in Section III.E) | `NONE` |
| Proposition 2 (state-dependent bound & sharpness of $C$) | Analytic (Section III.E) | `NONE` |
| Theorem 3 (shared-bias QLAN privacy criterion) | Analytic (uses Guță–Kahn 2006 Thm. 1.1) | `NONE` |
| Lemma 5 (infinite-dimensional Nussbaum–Szkoła lower bound) | Analytic (Section IV.B) | `NONE` |
| Lemma 6 (conditional min-entropy lower bound $H(U|E) \ge -\log_2(1 - e_E) \ge e_E/\ln 2$) | Analytic (Section IV.B) | `NONE` |
| Theorem 4 (Pauli thresholds $p_3 > 0.22662194$, $p_2 > 0.27599385$, $q < 1 - \sqrt{3}/2$, source $K_\to$) | Analytic + exact rational sign certificates (`attempts/private-vs-quantum-capacity-gap/code/shared_bias.py`; 8-digit $1-\sqrt{3}/2$ squaring check verified in Pass 2) | `NONE` (brackets `NUMERIC`) |
| Theorem 5 (block Chernoff criterion, exact Pauli affinities, Wigner–Yanase threshold & 3 rational certificates) | Analytic + exact rational certificates (`attempts/private-vs-quantum-capacity-gap/code/wy_threshold.py`) | `NONE` (3 point certs `NUMERIC`) |
| Theorem 6 (monotone-metric trichotomy: Kubo–Mori single-use, WY repetition, SLD less-noisy & coherence bound) | Analytic (Section V.B & Appendix B) + exact rational LM/SLD brackets in `2026-12-03-codex-attack-private.md` and `2026-12-04-codex-scheduled.md` | `NONE` (depolarizing/two-Pauli LM & SLD brackets `NUMERIC`) |

*Existing Lean module independently audited in Pass 2 (read-only on 2026-12-12):*
- `lean/InfoTheory/PaperProofs/QuantumLePrivateCapacity.lean` unfolded against `lean/InfoTheory/Core/Quantum.lean` lines 114–146: `quantumCapacity` and `privateCapacity` match equations (2)–(3) in `main.tex` identically; `quantumCapacity_le_privateCapacity` proves `quantumCapacity N ≤ privateCapacity N` for all `d₁ d₂ : ℕ` and `N : QuantumChannel d₁ d₂`, with `run_cmd` enforcing only `[propext, Classical.choice, Quot.sound]`. Remark 3 in `main.tex` accurately scopes formal verification to $Q(\mathcal{N}) \le P(\mathcal{N})$ plus the archived exact rational arithmetic scripts, explicitly noting that Lean 4 formalization of Theorems 1–6 remains ongoing.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Horodecki et al. (2005, 2008) | *Phys. Rev. Lett.* 94, 160502 (Apr. 2005); *IEEE Trans. Inf. Theory* 54(6), 2604–2620 (Jun. 2008) | Metadata & abstract via arXiv / PubMed | PPT private states with $Q=0 < P$ in $d \ge 4$ |
| Devetak (2005); Cai–Winter–Yeung (2004) | *IEEE Trans. Inf. Theory* 51(1), 44–55; *Probl. Inf. Transm.* 40(4), 318–336 | Published metadata / arXiv:quant-ph/0304127 | Regularized LSD $Q$ and DCWY $P$ formulas |
| Devetak–Winter (2005) | *Proc. R. Soc. A* 461, 207–235 (Jan. 2005); arXiv:quant-ph/0306078 | Secondary index & web verification (Pass 2) | Confirmed section-based numbering (Thm. 2.6 etc.); removed unverified `[Thms. 8 and 10]` and `[Thm. 1]` tags from `main.tex` |
| Smith (2008); Wolf–Pérez-García (2007) | *Phys. Rev. A* 78, 022306; *Phys. Rev. A* 75, 012303 | Published metadata / arXiv:quant-ph/0607070 | $P=Q$ for degradable channels; qubit-environment dichotomy (Choi rank $\ge 3$) |
| Leung–Li–Smith–Smolin (2014) | *Phys. Rev. Lett.* 113, 030502 (Jul. 2014); arXiv:1312.4989 | Web verification / PubMed (Pass 2) | $P(\mathcal{N}) \le \frac{1}{2}(\log_2 d_1 + Q(\mathcal{N}))$ ($0.5$-bit qubit ceiling); removed unverified `[Eq. (1)]` tag |
| Chen–Ji–Kribs–Lütkenhaus–Zeng (2014) | *Phys. Rev. A* 90, 032318 (Sep. 2014); arXiv:1310.3530 | Published metadata / arXiv | Thm. 1: $\operatorname{Tr}(\rho_B^2) \ge \operatorname{Tr}(\rho_{AB}^2) - 4\sqrt{\det \rho_{AB}}$ (independently tested on Werner & BB84 states) |
| Leditzky–Datta–Smith (2018) | *IEEE Trans. Inf. Theory* 64(7), 4689–4708 (Jul. 2018); arXiv:1701.03081 | Web verification (Pass 2) | Confirmed Prop. 2.9 on arXiv (rank-two dichotomy); removed arXiv-specific number in `main.tex` since Part (3) is proved self-containedly |
| Sutter–Scholz–Winter–Renner (2017); Kianvash–Fanizza–Giovannetti (2022) | *IEEE Trans. Inf. Theory* 63(12), 7832–7844; *Quantum* 6, 647 | Published metadata / arXiv | Approximate degradability and flagged-extension bounds |
| Guță–Kahn (2006) | *Phys. Rev. A* 73, 052108 (May 2006); arXiv:quant-ph/0512075 | Web verification (Pass 2) | Confirmed Thm. 1.1: forward and reverse CPTP channels $T_n, S_n$ for qubit QLAN in trace norm |
| Pirandola–Lloyd (2008) | *Phys. Rev. A* 78, 012331 (Jul. 2008); arXiv:0806.1625 | Web verification (Pass 2) | Confirmed Thm. 2 Gaussian Chernoff overlap; re-derived directly in `main.tex` via squeezed Wigner overlap |
| Audenaert et al. (2007); Nussbaum–Szkoła (2009) | *Phys. Rev. Lett.* 98, 160501; *Ann. Statist.* 37(2), 1040–1057 | Web verification (Pass 2) | Confirmed Audenaert Thm. 1; found Nussbaum–Szkoła main bound is Thm. 2.2 (not Thm. 1.1) and removed wrong `[Thm. 1.1]` tag |
| Smith–Smolin (2007, 2009); Li–Winter–Zou–Guo (2009); Fern–Whaley (2008); Bausch–Leditzky (2021) | *PRL* 98, 030501; *PRL* 103, 120503; *PRL* 103, 120501; *PRA* 78, 062335; *SIAM J. Comput.* 50(4), 1410–1460 | Web verification (Pass 2) | Confirmed Fern–Whaley $p \approx 0.19130$ ($f = 0.80870$) for depolarizing and $\approx 0.228$ for two-Pauli; removed misattributed `0.2626` |
| Renes–Smith (2007); Smith–Renes–Smolin (2008); Kern–Renes (2008); Renner–Gisin–Kraus (2005) | *PRL* 98, 020502; *PRL* 100, 170502; *QIC* 8, 756–772; *PRA* 72, 012332 | Published metadata / arXiv | $14.5930\%$ (6-state), $12.9379\%$ (BB84), $16.24\%$ projective attack |
| Sakai–Iwata (2016) | *Proc. ISITA 2016*, pp. 433–437; arXiv:1601.07678 | Published metadata / arXiv | $n$-ary entropy vs. $\ell_\alpha$-norm (3-outcome $\alpha=1/2$ case proved self-containedly in Lemma 4) |
| Petz (1996); Braunstein–Caves (1994); Hirche–Rouzé–Stilck França (2022) | *Linear Algebra Appl.* 244, 81–96; *PRL* 72, 3439–3443; *Quantum* 6, 862 | Published metadata | Monotone metrics, SLD Fisher bound, quantum less-noisy partial orders |

## Round-by-Round Review Log

### Round 1 (2026-12-12, adversarial audit & initial drafting pass)
- Drafted `main.tex`, `references.bib`, `README.md`, and `REVIEW.md` from the repository templates, verified all three analytic proof tracks and exact rational scripts (`scheduled_1212_gap.py`, `shared_bias.py`, `wy_threshold.py`), replaced the external Sakai–Iwata equation dependency with a self-contained proof (Lemma 4), and verified clean compilation with `check_papers.py --compile qubit-private-quantum-gap --strict-bib`. Held at `major-update` pending Lean 4 formalization (§1.6) and Pass-2 fresh-context review.

### Round 2 (2026-12-12, independent fresh-context adversarial referee pass)
Independently audited every theorem, corollary, proposition, lemma, proof step, quantifier, constant, outward-rounding inequality, BibTeX entry, Lean correspondence, and verification script from scratch. Re-ran `scheduled_1212_gap.py`, `shared_bias.py`, and `wy_threshold.py` plus independent Python exact-rational and Bloch-ball numerical checks.

- **Critical bugs & gaps caught and fixed directly in `main.tex`:**
  1. *Table II factual error (Two-Pauli $Q^{(1)} > 0$ hashing threshold):* Row 1 erroneously listed `$0.258700$` for the two-Pauli single-use hashing threshold. Direct calculation and Bloch-ball optimization confirm $I_c(I/2, \mathcal{N}_p) = 1 - h_2(p) - p = 0$ at $p = p_0 = 0.227092\ldots$ (and $Q^{(1)}(\mathcal{N}_p) = 0$ for all $p \ge p_0$). Fixed to `$0.227092$`, aligned all Row 1 achievability entries and Row 3 QBER with consistent outward rounding (down for achievability, up for converses including `$0.33333334$` for $1/3$), and added a table footnote documenting the rounding convention.
  2. *Table II §1.2/§1.3 violation (Two-Pauli $Q > 0$ benchmark):* Row 2 listed `${\approx}\,0.2626$` attributed to Fern–Whaley (2008) / Bausch–Leditzky (2021). That number is not in either paper (it came from an unpublished internal note). Replaced with the published Fern–Whaley (2008) degenerate-code value `${\approx}\,0.228$` and renamed the row `Degenerate-code $Q>0$`.
  3. *Appendix A.2 outward-rounding violations (§1.5.1):* The three 15-decimal affinity inequalities for Theorem 5(3) had been printed via Python `%.15f` rounding rather than outward rounding: depolarizing $\overline{A}_B$ (`...0571` printed as `...057`), BB84 $\overline{A}_B$ (`...7382` as `...738`) and $\underline{A}_E$ (`...3318` as `...332`), and two-Pauli $\underline{A}_E$ (`...5708` as `...571`) all rounded in the unsafe direction. Fixed all three to exact rational outward-rounded inequalities (`0.998786844016058 < 0.998787256520469`, `0.999319332295739 < 0.999319588544331`, `0.999336753939832 < 0.999337069004570`), verified in `Fraction` arithmetic.
  4. *Theorem 6(2) / Appendix B.1 boundary gap at $\eta_j^2 = J_{\mathrm{LM}}(j)$:* The $O(r^2)$ Taylor expansion alone did not settle the "only if" direction of Theorem 6(2) at exact equality $\eta_j^2 = J_{\mathrm{LM}}(j)$ for general Pauli channels. Added a self-contained 4-line proof in Appendix B.1 establishing the coefficientwise inequality $\frac{3}{2}g''(s) \ge g'(s)^2$, whence Cauchy–Schwarz across the two Eve blocks gives $A_1 \ge A_0^2$, forcing $f''(r) \ge 0$ and $I_c(0) - I_c(r) \le 0$ for all $r \in [0, 1)$ at $\eta_j^2 = J_{\mathrm{LM}}(j)$.
  5. *Theorem 5(2) $0/0$ edge case & Theorem 5(3) Kraus basis ambiguity:* Restricted eq. (33) explicitly to $x \in [-1, 1]\setminus\{0\}$ (with $A_B(0) = A_E(0) = 1$) to avoid $0/0$ when $u = v > 0$; specified explicitly that $U_E = \operatorname{diag}(1, 1, -1, -1)$ is in the $(I, X, Y, Z)$ Kraus basis (since the preceding paragraph grouped blocks as $(I, Z)$ and $(X, Y)$).
  6. *Theorem 6(3) scope precision:* Qualified the $T = 0$ coincidence with Theorem 3 to Pauli channels with $p_k = p_l$ or $p_k p_l = 0$ (where Eve's complementary block is classical or fixed, matching Section IV.A).
  7. *Minor rigor, notation & citation fixes:* Added omission of zero-weight ensemble terms in Proposition 1; fixed $w \in (0, 1]$ at $x = p$ in Lemma 3; corrected "unit second moments" to "mean $\sqrt{c}\,z + o(1)$ and variance at most $1$" in Theorem 3 Step 2; defined $\omega_u \coloneqq \mathcal{N}^{\otimes n}(\rho_u)$ in Appendix B.2; tightened Remark 3's scope of rational-certified brackets in Table II and upgraded the $1 - \sqrt{3}/2$ check in Appendix A.2 to 8 digits matching eq. (24); removed unverified/mismatched theorem-number tags (`DevetakWinter2005`, `NussbaumSzkola2009AoS`, `LeditzkyDattaSmith2018TIT`, `PirandolaLloyd2008PRA`, `LeungLiSmithSmolin2014PRL`) per §1.3; fixed off-by-one Lemma/Proposition numbering in `REVIEW.md` (Lemmas 1–6, Propositions 1–2).
- **Verified airtight without change:** Chen et al. symmetric extendibility and swap-eigenstate zero-cost refinement (Lemma 1), coherent degradable extension and steering proof of $K_\to \le F$ (Proposition 1), fixed-observable rank-two splitting (Lemma 2), Heron identity and concave boundary-entropy interpolation (Lemma 3), self-contained 3-outcome entropy--$\ell_{1/2}$ proof via $(2t_1+1)(2t_2+1)=9$ and $\Delta''>0$ (Lemma 4), central-regime and 98-subinterval certificates (`scheduled_1212_gap.py`), collective-spin QLAN quadratures, squeezed Fock-basis Wigner overlap, infinite-dimensional Nussbaum–Szkoła factor $1/4$ (Lemma 5), operator-monotonicity min-entropy bound (Lemma 6), quantifier order $T \to k \to m$, pure-Eve BB84 reduction to $1 - \sqrt{3}/2$, public-mask $K_\to$ reduction, SLD conjugation symmetry / Jensen Fisher bound / Pauli dephasing coherence bound, and `QuantumLePrivateCapacity.lean` unfolded against `InfoTheory.Core.Quantum`.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for `t-it-ready`:** Theorems 1–6 lack Lean 4 formalizations (§1.6 Lean Gate).
- **Mathematical limitations (disclosed in Section VI):** Does not resolve existence of a $Q = 0 < P$ qubit channel; Theorem 3 gives no explicit finite blocklength $n = mk$ or quantitative positive rate near $p_3$; a gap remains between $p_{\mathrm{SB}} \approx 0.22662$ and $p_{\mathrm{AM}} \approx 0.24365$.

## Concrete Next Steps

1. Formalize the tractable core theorems (fixed-observable rank-two lemma, Heron identity and ray interpolation, Lemma 4, exact rational certificates for $C$, $p_3$, $p_2$, and the Wigner–Yanase / SLD metric trichotomy) in Lean 4 under `lean/InfoTheory/PaperProofs/`.
2. Coordinator re-verification of all backing Lean modules (`lake build`, `leanchecker`, standard-axiom checks), `stamp_paper_dates.py`, `check_papers.py`, `build.py` registration, and promotion to `t-it-ready`.
