---
paper: zero-undetected-error-theta-converse
title: "A Single-Letter Semidefinite Strong Converse and Exact Graph-Noise Capacities for Zero-Undetected-Error Coding"
editorial_status: major-update
target_venue: "Full-Paper Preprint"
category: zero-error
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Pass-2 fresh-context adversarial review complete (remains major-update solely per §1.6 Lean Gate while Theorems 1--5, Proposition 1, Theorem 7, and Appendix A await Lean 4 kernel verification): all mathematical, numerical, primary-source, and formatting issues caught in Pass 2 have been resolved (replacing an unproved cyclic-typewriter bound with a self-contained rank proof, correcting Table I's C(W_{1/200}(H)) entry, tightening the Sion minimax/DPI proof of U(W) <= R_AK-GiF, fixing the epsilon in {0,1} boundary of Theorem 5, trimming the abstract to <= 250 words), and Theorem 6 has been independently verified 1-to-1 against kernel-checked InfoTheory.PaperProofs.PentagonFourierRigidity."
next_steps: "Close the NONE and WEAKER rows in the verification map, align the manuscript verification remark, and run independent coordinator verification before promotion."
tags: [zero-undetected-error, lovasz-theta, semidefinite-programming, strong-converse, hoffman-bound, fourier-rigidity, cayley-graphs, haemers-bound]
human_contributors: []
---

# Peer Review & Editorial Ledger: `zero-undetected-error-theta-converse`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — Pass-2 independent fresh-context adversarial review completed with all mathematical, numerical, bibliographic, and typesetting issues resolved; held at `major-update` strictly per §1.6 Lean Gate because Theorem 6 is kernel-verified in Lean 4 via `InfoTheory.PaperProofs.PentagonFourierRigidity`, whereas Theorems 1–5, Proposition 1, Theorem 7, and Appendix A await Lean 4 formalization)
- **Preprint category:** `Full-Paper Preprint` — delivers a unified converse-and-achievability theory for zero-undetected-error capacity: the polynomial-size SDP strong converse $\Theta^\circ(W)$ with complete structural theory (Theorems 1–3), matching Forney achievability yielding exact capacities on equitable and Hoffman-tight graph-noise channels with $C_0 = 0 < C_{0u} < C$ (Theorem 4), the noisy pentagon linear-decay window (Theorem 5), Fourier rigidity of maximum independent sets in $C_5^{\boxtimes n}$ with fixed-blocklength slope-$1$ barrier, endpoint output uniformity, and exact pairing classification of slope-$1$ maximum codes (Theorem 6 and Proposition 1), and quantitative separations, two-way incomparability with Haemers rank bounds, and exact capacity of $W_{\mathrm{six}}$ (Theorem 7).
- **4-Axis *IEEE T-IT* Referee Scores (Round 2 Independent Fresh-Context Adversarial Review):**
  - **Mathematical Correctness & Rigor:** `4/5` (mathematically airtight on paper after Pass-2 fixes, with Theorem 6 kernel-verified 1-to-1 in Lean 4 and all printed constants verified to 60 digits with outward rounding; capped below `5/5` strictly until Theorems 1–5, Proposition 1, Theorem 7, and Appendix A pass Lean 4 kernel verification per §1.6)
  - **Originality & Technical Novelty:** `5/5` (deleting intra-row edges in $G^\circ(W)$ to unlock a simultaneous Bessel strong converse and exact tensorization without flags; matching one-letter Forney achievability on equitable/Hoffman-tight independent sets; Fourier rigidity of $C_5^{\boxtimes n}$ with the entropy chain-rule pairing classification of slope-$1$ codes)
  - **Significance & Scope:** `5/5` (uniformly dominates the AK--GiF and output-set refinement converses; resolves exact capacities across infinite cyclic-support families with $C_0 = 0 < C_{0u} < C$; pins the noisy pentagon small-noise scaling and explains both endpoints of its linear-decay window)
  - **Clarity, Conciseness & Exposition:** `4.5/5` (clean roadmap, self-contained Appendix A antiblocker proof and Theorem 4(c) spectral equitability proof, concise standalone IEEEtran presentation, zero repository leakage, 243-word abstract, 0 overfull hboxes)
- **Standalone compliance:** Zero codebase/catalog leakage verified (`main.tex`, `references.bib`, `README.md`); verbatim Alphabet Inc. personal-capacity disclaimer in `\section*{Acknowledgment}`; required `\thanks`, `\hypersetup`, `\markboth`, and `% PAPER-DATE` present.
- **Build check:** `python3 scripts/check_papers.py --compile zero-undetected-error-theta-converse --strict-bib` — `0 errors, 0 warnings, 0 undefined refs/citations, 0 overfull hboxes` for `zero-undetected-error-theta-converse`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A demanding *IEEE T-IT* Associate Editor could raise four substantive objections:
1. **Permanent tensorization ceiling:** Because $\Theta^\circ(W)$ tensorizes exactly ($\frac{1}{n}\Theta^\circ(W^{\otimes n}) = \Theta^\circ(W)$), it cannot resolve the general algorithmic computability of $C_{0u}(W)$ and leaves permanent strict gaps on directed cyclic typewriters $T_\varepsilon$ (where $\Theta^\circ(T_\varepsilon) = C(T_\varepsilon) > \log_2(q-1)$ for small $\varepsilon$) and on channels built from graphs with $\Theta(G) < \vartheta(G)$ such as the noisy Schl\"afli complement $W_{1/200}(H)$ (by $> 0.30$ bits).
2. **Noise-regime limitation on Hoffman-tight graphs:** Exact capacity $C_{0u}(W_\epsilon(G)) = \log_2 \alpha(G) - \epsilon \log_2(-\tau)$ is established on $0 < \epsilon \le 1 - \alpha(G)/N$, leaving the high-noise interval $(1 - \alpha(G)/N, 1)$—where $\Theta^\circ$ collapses to $C(W_\epsilon(G))$—unresolved.
3. **Unclosed pentagon slope gap and uniform-input restriction:** On $W_{\epsilon,5}$, the exact first-order slope remains confined to $[\log_2\varphi, 1]$ rather than pinned to a single value, and the fixed-blocklength slope-$1$ barrier of Theorem 6(c) applies to uniform-on-support Forney coding (not general non-uniform input distributions or explicit quantitative $\epsilon_n$ thresholds).
4. **Incomplete formal verification (§1.6 gate):** Only Theorem 6 is currently kernel-verified in Lean 4; the core SDP strong converse, duality, exact Hoffman-tight capacities, pairing classification, and separation theorems remain unformalized in Lean 4.

**Referee assessment of this objection:** Objections (1)–(3) are genuine open limitations that the manuscript states candidly and turns into sharp structural theorems (two-way incomparability with Haemers rank bounds, explicit open problems in Section VII, and a pairing classification explaining why fixed-blocklength uniform Forney codes stall at slope~$1$). Even in classical zero-error theory, Lov\'asz's $\vartheta(G)$ tensorizes exactly and is loose on the Schl\"afli complement yet remains the foundational computable SDP converse. Here $\Theta^\circ(W)$ strictly dominates existing single-letter mismatch/refinement converses, yields exact closed-form capacities on infinite cyclic-support families with $C_0 = 0 < C_{0u} < C$, and is paired with a deep Fourier rigidity theory for $C_5^{\boxtimes n}$. On mathematical merit alone, the manuscript comfortably clears the Full-Paper bar (`Novelty 5/5`, `Significance 5/5`, `Exposition 4.5/5`); **Objection (4) alone is blocking for promotion to `t-it-ready` per §1.6**.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

The declarations listed below use the namespace `InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse` unless another module is named. The package build, kernel replay and standard-axiom guard passed on 2026-12-13. The pass below records coverage; the editorial verdict and Pass-2 record are historical.

*(Independently audited in Pass 2 by unfolding `InfoTheory.Core.ZeroError` (`strongPower`, `cycleGraph`, `IsIndepSet`) and inspecting every definition, quantifier, domain, and `run_cmd` axiom guard in `lean/InfoTheory/PaperProofs/PentagonFourierRigidity.lean`.)*

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1(a) (Bessel inequality and exponential strong converse) | `finiteBlock_bessel`, `witnessCost_nonneg`, `tiltedSuccess_le_one`, `success_below_threshold`, `thetaCirc_strongConverse`, `zeroUndetectedErrorCapacity_le_thetaCirc`. The two finite sums for uniform messages are stored before division by the positive message count. | `MATCH` |
| Theorem 1(b) (Primal–dual identity and prior elimination) | `thetaCirc_variational`, `thetaCirc_eq_thetaCircDual`, `thetaCircDual_attained`. The prior formulation omits pairs with zero prior or transition and maximizes over weights positive on the active rows, as zero weight there gives minus infinity. | `MATCH` |
| Theorem 1(c) (Uniform algorithmic computability) | `rational_thetaMatrix_dense` proves the rational positive-definite witness density used by the enumeration argument. | `NONE` (no certified algorithm and termination proof) |
| Theorem 2(a) (Exact tensorization) | `thetaCirc_product`, `thetaCirc_power` | `MATCH` |
| Theorem 2(b) (Support-coupling monotonicity) | `thetaCirc_mono_coupling` | `MATCH` |
| Theorem 2(c) (Dominance over refinement and mismatch converses) | `thetaCirc_le_U`, `U_le_capacity` | `WEAKER` (the chain through the AK–GiF quantity remains open in Lean) |
| Theorem 2(d) (Noise-free limit without a regularity assumption) | `canonicalGraphNoiseTheta_tendsto_right` | `MATCH` |
| Theorem 3(a) (Two-branch regular-graph bound and strict decrease) | `zeroUndetectedErrorCapacity_le_thetaCirc`, `graphNoise_thetaCirc_le_linear`, `graphNoise_thetaCirc_le_uniform`, `graphNoise_thetaCirc_lt_log_theta` | `WEAKER` (strict decrease uses the explicit hypothesis `N / (d + 1) < lovaszTheta G`. Tangency and the graph-class implications remain pending.) |
| Theorem 3(b) (Exactness for girth-at-least-five Cayley graphs and the explicit odd-cycle specialization) | `cayleyGraphNoise_thetaCirc`, `oddCycleGraphNoise_thetaCirc` | `MATCH` |
| Theorem 4(a) (One-letter Forney evaluation and equitability criterion) | `graphNoise_forneyOneLetter` proves the exact evaluation, Jensen inequality, and equality criterion. The comparison with operational capacity uses `ForneyOneLetterLowerBound`. | `MATCH` (conditional on CITED Bunte–Lapidoth–Samorodnitsky 2014, eq. (8)) |
| Theorem 4(b), exact capacity and theta value for equitable sets | `graphNoise_equitableCapacity` proves the stated equality on the full low-noise interval, with the independent-set cardinality equal to theta. | `MATCH` (conditional on CITED Bunte–Lapidoth–Samorodnitsky 2014, eq. (8)) |
| Theorem 4(b), ordinary-capacity and zero-error separation; Theorem 4(c), Hoffman tightness and families | The regular-graph converse supplies the upper bound used in 4(b). | `NONE` (strict separation, spectral equality, and the four family verifications remain pending) |
| Theorem 5 (Noisy pentagon linear-decay window and numerical interval) | `pentagonShannon_forney`, `pentagonForney_capacity_lower`, `pentagonCapacity_window`, `pentagonCapacity_slope_bounds`, and `pentagonCapacity_bracket`. The slope bounds hold for the normalized drop throughout the window and bound its one-sided limiting rates. The strict decimal endpoints imply the width bound. | `MATCH` (conditional on CITED Bunte–Lapidoth–Samorodnitsky 2014, eq. (10)) |
| Theorem 6(a) (Fourier & rigidity characterizations of max independent sets in $C_5^{\boxtimes n}$, even $n$, $N_A(y) \ge 2$ off $A$) | `InfoTheory.PaperProofs.PentagonFourierRigidity`: `isMaxIndep_iff_fourier`, `isMaxIndep_iff_identity`, `rigidity_identity`, `even_of_isMaxIndep`, `two_le_NA` (unfolded `G n = strongPower (cycleGraph 5) n`, `μ = Real.goldenRatio⁻¹`, `fhat_eq_exp`, standard-axiom guard verified) | `MATCH` |
| Theorem 6(b) (Forney ceiling & weighted Lov\'asz closure at $\epsilon = 0$) | `InfoTheory.PaperProofs.PentagonFourierRigidity`: `forney_le_of_isMaxIndep`, `forney_zero_le`, `sumInv_le`, `forney_zero_lt` (note: Lean proves `forney_zero_lt` for all `A.Nonempty ∨ 0 < n`, strictly subsuming the stated `n ≥ 1`, nonempty `A` clause) | `MATCH` |
| Theorem 6(c) (Fixed-blocklength slope-$1$ barrier $\frac{1}{n}F_n(A,\epsilon) \le \frac{1}{2}\log_2 5 - \epsilon + \frac{n-1}{2}\epsilon^2$) | `InfoTheory.PaperProofs.PentagonFourierRigidity`: `slope_barrier` (`∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ A, ...`, matching existence of $\epsilon_n > 0$) | `MATCH` |
| Theorem 6(d) (Output uniformity & posterior $\varphi^{-d(a,y)}$ at $\epsilon^* = 1 - 1/\sqrt{5}$) | `InfoTheory.PaperProofs.PentagonFourierRigidity`: `output_uniform_εstar`, `posterior_εstar` | `MATCH` |
| Proposition 1 (Pairing classification of slope-one maximum independent sets) | Pending Lean formalization | `NONE` (derivative, local pairing and globalization remain pending) |
| Theorem 7(a) (Exact refinement of noisy odd cycles and separation) | `cycleGraphNoise_U`, `cycleGraphNoise_U_high`, `oddCycleGraphNoise_thetaCirc_lt_U_full`, `noisyPentagon_refinement_and_fractional`, `noisyPentagon_thetaCirc_lt`, `zeroUndetectedErrorCapacity_le_thetaCirc`, `pentagonCapacity_bracket` | `MATCH` (the strict operational pentagon lower endpoint uses CITED Bunte–Lapidoth–Samorodnitsky 2014, eq. (10), by Theorem 5) |
| Theorem 7(b) (Two-way incomparability with Haemers rank bounds) | `scalarRank_codeSize_le`, `zeroUndetectedErrorCapacity_le_log_scalarRank`, `cyclicTypewriter_thetaCirc`, `cyclicTypewriter_scalarRank_converse`, `cyclicTypewriter_scalarRank_lt_theta`, `cyclicTypewriter_three_scalarRank_lt_theta`, `thetaCirc_power`, `noisySchlafli_zeroError_codeSize`, `noisySchlafli_theta_ge`, `noisySchlafli_scalarRank_gap` | `MATCH` |
| Theorem 7(c) (Exact six-input capacity and refinement) | `sixInput_zeroUndetectedErrorCapacity`, `sixInput_thetaCirc`, `sixInput_U`, `sixInputZ_capacity` | `MATCH` (exact expression) |
| Theorem 7(d) (Flag-relaxation strict containment) | `counterSupport_strict` | `MATCH` |
| Appendix A (Theta-body antiblocker equality) | `thetaBody_antiblocker` | `MATCH` |

The continuation checked the entry and all three amended support modules under the shared lock. The exact operational Forney inequalities enter as named propositions for uniform distributions on nonempty finite supports. Equation (8) is the one-letter bound and (10) is the bound for a positive blocklength with division by that blocklength. The author PDF arXiv:1309.4930v2 was read for both equations and Theorem III.1. The published bibliographic record is IEEE TIT 60(7), 3825–3833, DOI 10.1109/TIT.2014.2322624. [Author full text](https://arxiv.org/pdf/1309.4930) · [Published record](https://doi.org/10.1109/TIT.2014.2322624)

The separations in Theorem 7(a)–(b) were checked in the entry module and the five changed support modules under the shared lock. On odd cycles, a cross-entropy comparison proves that refinements cannot improve on the ordinary capacity at noise at least one half. The pentagon's fractional Haemers value is proved in Lean over every field. The Schläfli ordinary zero-error assertion is encoded operationally by the exact maximum code size of one at every blocklength. The scalar rank converse covers every strictly positive decoding probability and the capacity statement follows through the frozen maximal-erasure definition.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Forney (1968) | Published *IEEE T-IT* IT-14(2):206–220 | Verified primary metadata | Erasures-only zero-undetected-error model & random-coding bound |
| Pinsker & Sheverdyaev (1970) | Published *Probl. Inf. Transm.* 6(1):13–17 | Verified primary metadata | Acyclic support capacity $C_{0u} = C$ (Z-channel) |
| Lov\'asz (1979) & Haemers (1979) | Published *IEEE T-IT* IT-25(1):1–7 & IT-25(2):231–232 | Open-access index verification (Pass 2) + primary metadata | Verified Thm. 9 ($\vartheta(G) \le \frac{-n\lambda_n}{\lambda_1-\lambda_n}$ for regular graphs), Thm. 13 ($\vartheta(KG(n,k)) = \binom{n-1}{k-1}$), $\vartheta(C_q)$, Schl\"afli complement rank bound |
| Gr\"otschel, Lov\'asz & Schrijver (1988) | Published monograph, Springer, Ch. 9 (§9.3) | Verified primary metadata; self-contained SDP proof in Appendix A | Theta body $\mathrm{TH}(G)$ & antiblocker duality |
| Sion (1958) | Published *Pacific J. Math.* 8(1):171–176 | Verified Cor. 3.3 | Minimax theorem |
| Ahlswede, Cai & Zhang (1996) | Published *IEEE T-IT* 42(1):55–62 | Verified primary metadata | Low-noise erasures-only conjecture & $C_{0u} < C$ |
| Alon, Dinur, Friedgut & Sudakov (2004) | Published *Geom. Funct. Anal.* 14(5):913–940 | Verified primary metadata | Fourier characterization of maximum independent sets in weak/tensor graph powers |
| Bunte, Lapidoth & Samorodnitsky (2013, 2014) | Published *ISIT 2013* pp. 91–95; *IEEE T-IT* 60(7):3825–3833 (arXiv:1309.4930) | Open-access arXiv/ETH/HUJI metadata & restatement check (Pass 2) | Verified Sperner capacity limit, cyclic-triangle bound $\log_2 2$, Forney bound eq. (10), multi-letter Forney formula Thm. III.1 (caught and corrected misattributed $(1-\varepsilon)\log_2(q-1)$ in Pass 2) |
| Godsil & Meagher (2015) | Published monograph, Cambridge Univ. Press, §2.4 | Open-access index verification (Pass 2); self-contained proof in Theorem 4(c) | Hoffman ratio bound & equality case (equitable partition with $\lambda = -\tau$) |
| Bukh & Cox (2019) | Published *IEEE T-IT* 65(6):3340–3348 | Verified primary metadata | Fractional Haemers bound $\mathcal{H}_f(C_q) = q/2$ |
| Asadi Kangarshahi & Guill\'en i F\`abregas (2021) | Published *IEEE T-IT* 67(4):2013–2033 (arXiv:2004.01785) | Open-access arXiv:2004.01785 check (Pass 2) | Verified Thm. 1 minimax structure $\overline{R}_q(W) = \max_{P_X}\min_{P_{\hat Y\mid X,Y}\in\mathcal{M}_{\max}} I(P_X, P_{\hat Y\mid X})$ and tightened proof of $U(W) \le \overline{R}_{\mathrm{AK\text{-}GiF}}(W)$ in Section III |

## Round-by-Round Review Log

### Round 1 (2026-12-07, Adversarial Audit + Pre-Drafting)
- **Mathematical & numerical audit:** Re-executed `check_theta_circ_converse.py` (exit 0) and independently re-verified every numerical claim to 60 digits; audited every proof step line by line.
- **Substantive gap closed & refinements incorporated in pre-draft:**
  1. Closed the proof gap for $U(W_{\epsilon,q})$ on $\epsilon \in (1/2, 1-\vartheta(C_q)/q)$ via the exact 5-line dihedral-symmetry derivation showing $U(W_{\epsilon,q}) = C(W_{\epsilon,q})$ on $[1/2, 1)$, proving strict separation $\Theta^\circ(W_{\epsilon,q}) < U(W_{\epsilon,q})$ on the entire interval $(0, 1-\vartheta(C_q)/q)$.
  2. Added the self-contained 5-line SDP proof of $\mathrm{TH}(\overline{G})^* = \mathrm{TH}(G)$ in Appendix A and the 2-line orthogonal-padding argument for hereditary closure in Section II.
  3. Tightened Theorem 1(a)–(c), Theorem 2(b)/(d), Theorem 3(a), and Theorem 7(b)/(d) (formerly Theorem 4).

### Major Revision (2026-12-12, Integration of Dec 8–12 Breakthroughs)
- **New theorems & structural additions integrated:**
  1. Added **Theorem 4** and **Table II** (Section IV): matching one-letter Forney achievability on equitable maximum independent sets of $d$-regular graphs with $\alpha(G) = \vartheta(G)$, giving exact capacities $C_{0u}(W_\epsilon(G)) = \Theta^\circ(W_\epsilon(G)) = \log_2 \alpha(G) - \epsilon \log_2 \lambda$ for $0 < \epsilon \le 1 - \alpha(G)/N$, together with a self-contained 5-line spectral proof of the Hoffman-tight corollary ($\lambda = -\tau$) resolving Petersen ($2-\epsilon$), Kneser $KG(n,k)$, rook's $K_m \square K_m$ ($m \ge 2$), and Schl\"afli ($\log_2 3 - \epsilon$).
  2. Added **Section V** with **Theorem 5** (noisy pentagon linear-decay window), **Theorem 6** (aligned 1-to-1 with kernel-verified `InfoTheory.PaperProofs.PentagonFourierRigidity`), **Remark 1**, and **Proposition 1** (pairing classification of slope-$1$ maximum independent sets in $C_5^{\boxtimes n}$).
  3. Updated Section VII (Discussion) and `references.bib`.

### Round 2 (2026-12-12, Independent Fresh-Context Adversarial Review)
- **Scope of audit:** Independent line-by-line proof audit of Theorems 1–7, Proposition 1, Remark 1, Section VII, Tables I–II, and Appendix A; unfolded `InfoTheory.Core.ZeroError` and `InfoTheory.PaperProofs.PentagonFourierRigidity` to verify exact 1-to-1 correspondence and `run_cmd` axiom guards for Theorem 6; independently recomputed every printed numerical bound to 60 digits; verified primary-source statements (Lov\'asz 1979 Thms. 9 & 13, Godsil–Meagher 2015 §2.4, Bunte–Lapidoth–Samorodnitsky 2013/2014, Asadi Kangarshahi–Guill\'en i F\`abregas 2021 Thm. 1) and checked standalone compliance (§1.1–§1.6).
- **Substantive errors, gaps, and formatting issues caught and fixed in Pass 2:**
  1. **Theorem 7(b) cyclic typewriter bound (major mathematical/citation fix):** Replaced the unproved/misattributed bound $(1-\varepsilon)\log_2(q-1)$ on $T_\varepsilon$ with the self-contained Haemers rank bound $C_{0u}(T_\varepsilon) \le \log_2(q-1)$ proved directly from $\operatorname{rank}_{\mathbb{R}}(I - P) = q - 1$ (matching the noise-free Sperner limit of Bunte–Lapidoth–Samorodnitsky 2013/2014), strictly beating $\Theta^\circ(T_\varepsilon) = \log_2 q - h_2(\varepsilon)$ whenever $h_2(\varepsilon) < \log_2\frac{q}{q-1}$ (e.g., all $0 < \varepsilon \le 1/10$ for $q = 3$).
  2. **Table I numerical error (major numerical fix):** Corrected $C(W_{1/200}(H))$ from the inaccurate `4.7000` (and $U \le 4.7000$) to the outward-rounded exact value `< 4.6929` (60-digit exact value $4.692863169355\dots$); standardized outward-rounding inequalities `< 2.2312` and `> 1.3119` on $W_{1/100,5}$.
  3. **Section III dominance $U(W) \le \overline{R}_{\mathrm{AK\text{-}GiF}}(W)$ (rigor gap closed):** Replaced the informal "capacity upper-bounds $U(W)$" argument with the exact Sion minimax swap $U(W) = \max_{P_X}\min_K I(P_X, V_K)$, support-restricted grouping $A(\hat y) \subseteq \operatorname{supp}(P_X)$, and data processing inequality $I(P_X, V_K) \le I(P_X, P_{\hat Y\mid X})$.
  4. **Theorem 5 boundary case $\epsilon \in \{0, 1\}$ (precision fix):** Restricted the exact compatibility equivalence $y - a \in \{-1,0,1\}^2$ to $\epsilon \in (0, 1)$ and explicitly justified $\epsilon \in \{0, 1\}$ where compatibility is a strict subset so $N_{S_2}(y)$ only decreases.
  5. **Abstract length (§1.1 fix):** Trimmed the abstract from 252 words to 243 words ($\le 250$-word ceiling) while retaining all main results.
  6. **Table II caption, Theorem 7(a) singleton wording, `README.md`, and Acknowledgment polish:** Clarified in Table II caption that strict separation $C_0 = 0 < C_{0u} < C$ holds on the open interval $(0, \epsilon_0)$; tightened the singleton-mass parenthetical in Theorem 7(a) to "any positive mass"; fixed `Schl\"afli` $\to$ `Schläfli` in `README.md`; aligned `\section*{Acknowledgment}` with §1.4 disclosure wording; eliminated a 3.57pt overfull hbox in Theorem 5's proof.
- **Verification of remaining proofs:** Line-by-line verification confirmed zero remaining gaps in Theorem 1 (Bessel inequality, Hoeffding constant $2B^2$, Sion minimax + antiblocker duality, rational Slater point $N_0$), Theorem 2 (tensorization, support-coupling monotonicity, noise-free limit), Theorem 3 (primal $d$-regular bound, Brooks's theorem, Cayley girth-$\ge 5$ dual), Theorem 4 (one-letter Forney Jensen equality, Hoffman spectral proof, all four Table II families including $k=1, n=2k, m=2$ edge cases), Proposition 1 (syndrome-uniqueness, $\mathbb{Z}_5$ affine line iteration, perfect matching, entropy chain-rule globalization), Theorem 7(a)/(c)/(d) ($U(W_{\epsilon,q})$, $W_{\mathrm{six}}$ exact Z-channel refinement, $S_{\mathrm{counter}}$ induced $C_5$ and $135$ choice functions), Section VII superadditivity check, and Appendix A (exact SDP dual and congruence cancellation).

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for promotion (§1.6 Lean Gate):** While Theorem 6 is formally verified in Lean 4 (`InfoTheory.PaperProofs.PentagonFourierRigidity`), Lean 4 formalization of Theorems 1–5, Proposition 1, Theorem 7, and Appendix A is still pending. Per §1.6, the manuscript remains `editorial_status: major-update` until all numbered results pass Lean 4 kernel replay (`lake build` + `leanchecker` + standard-axiom guard).

## Concrete Next Steps

1. Complete and kernel-replay Lean 4 formalizations for Theorems 1–5, Proposition 1, Theorem 7, and Appendix A (`lake build` + `leanchecker` + standard-axiom guard).
2. Align every numbered result in `main.tex` 1-to-1 with Lean declarations and update the Paper-to-Lean Verification Map above.
3. Run coordinator verification (`scripts/stamp_paper_dates.py --compile`, `scripts/check_papers.py --compile zero-undetected-error-theta-converse --strict-bib`, `build.py`) for promotion to `t-it-ready` (`paper_type: full-paper`).
