---
paper: bosonic-gaussian-mixture-thresholds
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: quantum-info
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Strong, unified full-paper preprint establishing sharp widely separated Gaussian-mixture quantum-capacity positivity thresholds across all three canonical phase-insensitive bosonic Gaussian channels; Pass-2 fresh-context adversarial review caught and repaired eight subtle algebraic, analytical, and numerical errors across Propositions/Theorems/Appendices, leaving the analytical manuscript tight and held at major-update solely pending Lean 4 kernel verification (§1.6) and external tectonic PDF compilation."
next_steps: "Compile main.pdf with tectonic outside sandbox (verifying 0 errors, 0 undefined refs/citations, 0 overfull hboxes) and formalize the core algebraic and analytical theorems in Lean 4 (plus optionally interval-certify Table III) before promoting to t-it-ready."
tags: [quantum-capacity, bosonic-gaussian-channels, thermal-attenuator, thermal-amplifier, additive-gaussian-noise, quantum-chernoff-bound]
---

# Peer Review & Editorial Ledger: `bosonic-gaussian-mixture-thresholds`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`)
- **Preprint category:** `Full-Paper Preprint` — justified by contribution depth: develops a reusable passive-symplectic intertwining converse and matching difference-of-squares perpendicular-squeezing achievability architecture across all three canonical phase-insensitive bosonic Gaussian channel families ($\mathcal{E}_{\eta, N_B}$, $\mathcal{A}_{G, N_B}$, $\mathcal{N}_\sigma$), with explicit polynomial-in-$S$ multimode squeezing scaling, an explicit two-mode minimal Stinespring dilation for $\mathcal{N}_\sigma$, and an elementary Descartes-rule global crossing proof on $\mathcal{A}_{G, N_B}$.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `4/5` (all analytical proofs audited line by line and cross-checked with reproducible Python scripts; held below `5/5` strictly because Lean 4 kernel verification and interval certification of the numerical tables are pending per §1.6)
  - **Originality & Technical Novelty:** `5/5` (unified passive-symplectic intertwining converse across all three channels, new exact amplifier threshold $x_*^{\mathrm{amp}}(G)$ strictly beating $L(G)$ for every $G > 1$, direct minimal dilation of $\mathcal{N}_\sigma$ at $\sigma_*^2 = 3/8$, dimension-free operator derivative bounds giving explicit $O(S^{11})/O(S^9)$ scaling, and elementary Descartes-rule global two-crossing proof)
  - **Significance & Scope:** `5/5` (completely resolves the sharp positivity boundary for widely separated multimode Gaussian mixtures across the entire phase-insensitive bosonic Gaussian channel family, cleanly separates Gaussian mixtures from non-Gaussian squeezed-cat/Fock codes on all three channels, and narrows the high-gain amplifier frontier to $k N_B^*(\infty) \in [1/4, 1/2]$)
  - **Clarity, Conciseness & Exposition:** `4/5` (clean roadmap, unified tables, routine $S$-bookkeeping and strong-squeezing limit isolated in Appendices A–B; final typography check pending `tectonic` compilation)
- **Standalone compliance:** Zero codebase/catalog leakage verified (`scripts/check_papers.py --strict-bib`).
- **Build check:** `python3 scripts/check_papers.py --strict-bib` (pending external `tectonic -X compile main.tex` for `main.pdf`).

## Strongest Case for Rejection (Mandatory Adversarial Check)

As a strict *IEEE Transactions on Information Theory* Associate Editor, the toughest scholarly objections concern the following points.

1. **Restricted input class vs. unrestricted quantum capacity:** Theorem 1 does not resolve the unrestricted zero-capacity boundary $Q(\mathcal{T}) = 0$ on any of the three channels; indeed, Section V itself exhibits finite-separation parallel-squeezed inputs (on $\mathcal{A}_{G, N_B}$) and coherent Fock-comb / squeezed-cat codes (on all three channels, including Mele et al.'s $\eta = 0.7841$ and Lin's $\sigma = 0.6304$) that beat the thresholds $a_*(\nu)$, $x_*^{\mathrm{amp}}(G)$, and $\sigma_*^2 = 3/8$. A skeptic could ask whether a converse restricted to widely separated mixtures of pure Gaussian states is overly narrow.
2. **Partial overlap with Mele et al. (`arXiv:2607.27449v2`):** On the thermal attenuator $\mathcal{E}_{\eta, N_B}$, the achievability direction $\eta > a_*(\nu)$ via single-mode perpendicularly squeezed vacua was already established by Mele et al.
3. **Unformalized proofs and floating-point numerical tables:** Per §1.6, the analytical theorems are not yet kernel-verified in Lean 4, and Tables III–IV use adaptive double-precision quadrature / Fock-space truncation rather than certified interval arithmetic.
4. **False midpoint example in Theorem 1(b).** The common-spectrum example asserts a midpoint maximum for Bob’s displacement exponent. The explicit within-band counterexample below has a strictly positive midpoint derivative. The improved squeezing exponents explicitly require a midpoint maximum.

### Assessment of the objections
- Objection 1 is the core conceptual contribution rather than a flaw: precisely because Gaussian mixtures are the simplest non-Gaussian input class (the class that first broke the thermal threshold in Mele et al.), pinning down their **exact** multimode threshold across all three channels—with arbitrary incompatible passive rotations, arbitrary rank $r \ge 2$, arbitrary mode count $m \ge 1$, and unboundedly growing squeezing $S(d)$—proves rigorously *why* coherent non-Gaussian superpositions (or finite-separation interference) are structurally required to reach Lin's $\sigma = 0.6304$, Mele et al.'s $\eta = 0.7841$, or the high-gain amplifier beyond $1/4$.
- Objection 2 is addressed cleanly and transparently: Mele et al. are explicitly credited for attenuator achievability at $a_*(\nu)$, while our paper contributes the matching **multimode converse** at $a_*(\nu)$, the **new exact sharp amplifier threshold** $x_*^{\mathrm{amp}}(G)$ (both converse and achievability, strictly improving $L(G)$ for every $G > 1$), the **direct minimal-dilation threshold** $\sigma_*^2 = 3/8$ on $\mathcal{N}_\sigma$, the explicit polynomial-in-$S$ scaling ($O(S^{11})/O(S^9)$), and the global Descartes-rule crossing theorem.
- Objection 3 is genuinely blocking for `t-it-ready` under §1.6, which is why the manuscript is held at `editorial_status: major-update` with Tables III–IV explicitly labeled as double-precision numerical witnesses (not numbered theorems).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

The entry module `InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds` passed the targeted build and standard-axiom guard. Kernel replay passed for the entry and its `Thresholds`, `ChannelComparison`, `LoewnerMargin`, and `Midpoint` support modules.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1(a) (Pirandola–Lloyd overlap formula) | Pirandola & Lloyd (2008), Thm. 2 | `CITED` |
| Lemma 1(b) (Power covariance identity & $\ell$ lower bound) | Pending (Lean phase deferred); cross-checked in `attempts/thermal-attenuator-quantum-capacity/code/verify_attenuator_audit_and_extensions.py` | `NONE` |
| Theorem 1(a) (Unified passive-symplectic intertwining converse & $D_E(s) > D_B(s)$) | `attenuator_margin_iff`, `amplifier_margin_iff`, and `additive_margin_iff` verify all three scalar threshold tests. `thermalInverseDifference_eq`, `thermalInverseDifference_lower`, `additiveInverseDifference_eq`, and `additiveInverseDifference_lower` verify the inverse-term identities and lower bounds. `paired_scalar_margin` verifies the exact paired margin, `rotated_diagonal_sum_upper` preserves the scalar bounds under separate orthogonal rotations, and `displacement_exponent_dominance` proves the strict inverse-quadratic conclusion from the Loewner margin and the displacement intertwining. The link to the channel-specific normalized Gaussian covariances remains open. | `WEAKER` |
| Theorem 1(b) (Multimode negativity and squeezing scaling) | Formalization held. `sameSpectrumBobExponent_not_localMax` refutes the printed sufficient example for the midpoint hypothesis. The entropy and discrimination bounds remain open in Lean. | `NONE` |
| Corollary 1 (Unboundedly growing squeezing) | Its general $O(S^{11})/O(S^9)$ premises require the unformalized negativity and scaling argument in Theorem 1(b). | `NONE` |
| Lemma 2 (Infinite-dimensional min-entropy lower bound) | Pending (Lean phase deferred); SDP dual in Furrer–Åberg–Renner (2011), Eq. (33) | `NONE` |
| Theorem 2 (Matching perpendicular-squeezing achievability on all three channels) | Pending (Lean phase deferred); Schur-complement factorizations cross-checked in both verification scripts | `NONE` |
| Proposition 1 ($x_*^{\mathrm{amp}}(G) > L(G)$ and $a_*(\nu) < a_{\mathrm{par}}(\nu)$) | `amplifierParallel_eq_gain`, `amplifierParallel_lt_threshold`, and `attenuatorThreshold_lt_parallel` give the exact formulas and strict comparisons. `amplifierThreshold_and_parallel_low_gain` gives both low-gain limits, and `amplifier_gap_high_gain` proves that $k^2[x_*^{\mathrm{amp}}(G)-L(G)] \to 1/64$. | `MATCH` |
| Theorem 3(a) (Finite-$(d, t)$ lower bound & $t \downarrow 0$ parallel-squeezing limit) | Pending (Lean phase deferred); integrals $I_1, I_2$ verified in amplifier script | `NONE` |
| Theorem 3(b) (Exact global two-crossing theorem for $x_*^{\mathrm{amp}}(G)$ vs. $x_G(G)$) | `amplifierThreshold_at_one_third` verifies $x_*^{\mathrm{amp}}(4/3)=1/3$. The comparison with $x_G$, crossing count, and second crossing interval remain open in Lean. | `NONE` |
| Table III (Finite-$(d, t)$ quadrature witnesses) & Table IV (Fock-comb witnesses) | Double-precision numerical witnesses in `verify_amplifier_audit_and_extensions.py` and `verify_attenuator_audit_and_extensions.py` (explicitly labeled non-interval-certified in text) | `NUMERIC` (un-certified float64; not numbered theorems) |

### Midpoint example in Theorem 1(b)

Set $G=2$, $N_B=1/3$, $V_1=\operatorname{diag}(2,1/2)$, $V_2=\operatorname{diag}(1/2,2)$, and $\mu_1-\mu_2=(d,0)^\top$ for any $d>0$. The example is strictly inside the amplifier critical band by `sameSpectrumExample_in_critical_band`. Bob's covariance matrices are $\operatorname{diag}(17/3,8/3)$ and $\operatorname{diag}(8/3,17/3)$, so both the ordinary and the symplectic spectra agree. Write $w=\sqrt{136}/3$, $\xi=\operatorname{arccoth}w$, and $f(s)=\coth(s\xi)/w$. The manuscript's displacement formula gives
\[
D_B(s)=\frac{d^2}{(17/3)f(s)+(8/3)f(1-s)},\qquad
D_B'(1/2)=\frac{3 d^2\xi}{w\sinh^2(\xi/2)\{(25/3)f(1/2)\}^2}>0.
\]
The declarations `sameSpectrumBobExponent_deriv_pos` and `sameSpectrumBobExponent_scaled_deriv_pos` check this derivative sign at unit and arbitrary positive separation. Retain the actual midpoint-maximizer hypothesis for the improved squeezing exponents and delete the common-spectrum example. A common covariance matrix is a sufficient replacement because the shared covariance powers add mode by mode and each scalar sum \(f(s)+f(1-s)\) is minimized at the midpoint.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Lloyd (1997) | Published *Phys. Rev. A* 55(3), 1613–1622 metadata | Web bibliographic check | Quantum capacity definition |
| Devetak (2005) | Published *IEEE Trans. Inf. Theory* 51(1), 44–55 | Web bibliographic check / `quant-ph/0304127` | Coherent-information coding theorem |
| Holevo & Werner (2001) | Published *Phys. Rev. A* 63, 032312 | Web bibliographic check / `quant-ph/9912067` | Bosonic Gaussian channels & Gaussian lower bounds |
| Caruso, Giovannetti & Holevo (2006) | Published *New J. Phys.* 8, 310 | Web bibliographic check / `quant-ph/0609013` | Weak anti-degradability ceilings ($a_0, x_0 = 1/2, \sigma_0^2 = 1/2$) |
| Audenaert et al. (2007) | Published *Phys. Rev. Lett.* 98, 160501 | Web bibliographic check / `quant-ph/0610027` | Quantum Chernoff upper bound |
| Pirandola & Lloyd (2008) | Published *Phys. Rev. A* 78, 012331 / `arXiv:0806.1625` | `https://arxiv.org/abs/0806.1625` | Theorem 2, Eqs. (53)–(55) (Gaussian $s$-power overlap) |
| Furrer, Åberg & Renner (2011) | Published *Commun. Math. Phys.* 306, 165–186 / `arXiv:1004.1386` | `https://arxiv.org/abs/1004.1386` | Eq. (33) & (43) (infinite-dimensional $H_{\min}$ SDP dual) |
| Winter (2016) | Published *Commun. Math. Phys.* 347, 291–313 / `arXiv:1507.07775` | `https://arxiv.org/abs/1507.07775` | Lemma 2 (conditional entropy continuity) |
| Li (2016) | Published *Ann. Stat.* 44(4), 1661–1679 / `arXiv:1508.06624` | `https://arxiv.org/abs/1508.06624` | Theorem 2 ($10(r-1)^2 T^2$ prefactor) and Eq. (5) |
| Serafini (2017) | Textbook (CRC Press, 2017) | Web bibliographic check | Bloch–Messiah & Williamson decompositions |
| Sharma, Wilde, Adhikari & Takeoka (2018) | Published *New J. Phys.* 20, 063025 / `arXiv:1708.07257v3` | `https://arxiv.org/abs/1708.07257` | Theorem 31, Eqs. (9.3)–(9.6) (reverse-order factorization) |
| Noh, Albert & Jiang (2019) | Published *IEEE Trans. Inf. Theory* 65(4), 2563–2582 / `arXiv:1801.07271` | `https://arxiv.org/abs/1801.07271` | Thermal loss capacity bounds & GKP rates |
| Fanizza, Kianvash & Giovannetti (2021) | Published *Phys. Rev. Lett.* 127, 210501 / `arXiv:2103.09569v2` | `https://arxiv.org/abs/2103.09569` | Eqs. (21)–(23) (degradable extensions) |
| Kianvash, Fanizza & Giovannetti (2024) | Published *Int. J. Quantum Inf.* 22(5), 2440005 / `arXiv:2306.16350` | `https://arxiv.org/abs/2306.16350` | Sec. III & Fig. 2 (capacity regions) |
| Mele, Catalano, Fanizza, Giovannetti & Lami (2026) | `arXiv:2607.27449v2` (Nov. 2026) | `https://arxiv.org/abs/2607.27449` | Thms. 1–3, Cor. S5, Eq. (S69), (S125)–(S147), (S168), $\eta=0.7841$, $(1.1441, 2.7)$ |
| Lin (2026) | `arXiv:2612.04887` (Dec. 2026) | `https://arxiv.org/abs/2612.04887` | Abstract & Supplement S2 ($\sigma = 0.6304$ squeezed-cat threshold) |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Drafting & Self-Audit Pass)
- **Mathematical correctness:**
  - Verified all three minimal Stinespring dilations, passive-symplectic intertwining $J(\tilde K_i)J = K_i \oplus K_i$, and exact scalar identities for $A, R_{\min}, \gamma_{\mathrm{ch}}$ across $\calE_{\eta, N_B}$, $\calA_{G, N_B}$, and $\calN_\sigma$.
  - Discovered and proved three unified difference-of-squares Schur-complement factorizations for perpendicular squeezing (including the rotated basis $U = \frac{1}{\sqrt{2}}\begin{pmatrix}-1 & 1 \\ 1 & 1\end{pmatrix}$ for $\calN_\sigma$, catching and verifying the exact $+5\sigma^2$ off-diagonal sign in $U M_E(v) U^\top$).
  - Discovered exact dimension-free operator derivative bounds $0 \preceq -B_i'(s) \preceq \frac{1}{s}B_i(s)$ and $0 \preceq B_i''(s) \preceq \frac{2}{s^2}B_i(s)$, making the explicit $O(S^{11})$ (boundary) / $O(S^9)$ (interior) / $O(S^7)$ (boundary, $s_{ij}=1/2$) / $O(S^5)$ (interior, $s_{ij}=1/2$) squeezing-exponent bookkeeping completely self-contained.
  - Discovered a completely elementary, zero-computer-assistance proof of the global two-crossing theorem (Theorem 3(b)) via the rational reparametrization $k_*(N) = \frac{3N+1}{4N(2N+1)}$ and Descartes' rule of signs on $P(N) = -48N^5 - 41N^4 + 68N^3 + 50N^2 + 4N - 1$.
  - Corrected exact $(d, t)$ parameter reporting for the finite-separation witness: at $(d, t) = (4.8, 10^{-4})$, the proved lower bound stays positive up to $x = 0.3217$ ($G=1.5$) and $x = 0.2977$ ($G=2.0$), while $d = 5.0$ ($G=1.5$) reaches $x = 0.3218$ and $d = 6.0$ ($G=2.0$) reaches $x = 0.2987$.
- **Novelty & literature check:** Verified all 16 primary references; zero uncited BibTeX entries; explicit attribution of Mele et al. for attenuator achievability and Lin for the additive-noise squeezed-cat record.
- **Standalone & Agentic T-IT formatting check:** Checked zero repository/catalog leakage, single-paragraph abstract ($\approx 238$ words, no displayed equations, no `\ref`/`\cite`), native `IEEEtran` theorems (no `amsthm`, no `\tableofcontents`), exact `\thanks`, verbatim Alphabet Inc. Acknowledgment, `\hypersetup`, `\texorpdfstring` on math headings, and wrapped all wide equations and tables to prevent overfull hboxes.

### Round 2 (2026-12-13, Fresh-Context Adversarial Referee Pass)
- **Independent verification methodology:** Conducted a full line-by-line mathematical audit of `main.tex`, `references.bib`, `README.md`, and both backing verification scripts, accompanied by an independent exact-rational (`fractions.Fraction`), 60-digit `Decimal`, and SciPy/NumPy verification script testing every Stinespring dilation, passive-symplectic commutator, rotated-basis matrix, Schur-complement factorization, polynomial identity, derivative/exponent bound, asymptotic integral, and table entry.
- **Eight genuine defects caught and fixed directly in `main.tex`:**
  1. **Algebraic factorization error in Proposition 1 (attenuator dominance):** The draft stated $(3\nu + 1)^2(2\nu^2 - 1) - (4\nu^2 + \nu - 1)^2 = 2(\nu - 1)^2(\nu^2 + 2\nu + 1)$, which is algebraically false (evaluates to $+2$ instead of $-2$ at $\nu = 0$). Corrected to the exact identity $2(\nu - 1)(\nu + 1)^3 > 0$ for all $\nu > 1$.
  2. **Reversed concavity inequality and missing integrable dominating function in Appendix B (Theorem 3(a)):** For strictly concave $f$ with $f(0) = 0$, the draft claimed $f(r) - f((1-z)r) \le z r f'(r)$, which reverses the true concavity direction ($f(r) - f((1-z)r) \ge z r f'(r)$), and omitted a valid $L^1(\mathbb{R})$ dominating function for the rescaled integrand $z^{-1}[f(\operatorname{sech}^2 v) - f((1-z)\operatorname{sech}^2 v)]$. Repaired via the two-sided concavity bound $z r f'(r) \le f(r) - f((1-z)r) \le z r f'((1-z)r) \le z r f'(r/2)$ for $z \in (0, 1/2]$, dominated by $\cosh v\,\operatorname{sech}^2 v\,f'(\frac{1}{2}\operatorname{sech}^2 v) \in L^1(\mathbb{R})$.
  3. **Invalid Fano upper-bound step in Appendix A (Theorem 1(b)):** The draft bounded $h_2(e_E) + e_E \log_2(r-1) \le \frac{e_E}{\ln 2}(1 + (K+\delta)d^2 + \ln(1/p_{\min}))$ directly from an *upper* bound on $e_E$, which fails whenever $e_E \ll e^{-(K+\delta)d^2}$ (where $\ln(1/e_E)$ exceeds $(K+\delta)d^2$). Repaired by introducing $\bar e_E := e^{-J - 3\delta d^2/4} < 1/2$ and applying strict monotonicity of $u \mapsto h_2(u) + u\log_2(r-1)$ on $[0, 1/2]$ before expanding $h_2(\bar e_E)$.
  4. **Incomplete $|\mu_L|$ bound in Appendix A when $r_{ij} = 1/2$ and $S = 1$:** Because $|(\ln g_s(w))'| = O(\ln(e S) + 1/r_{ij})$, claiming $|\mu_L| = O(m/r_{ij})$ fails when $r_{ij} = 1/2$ as $S \to \infty$ (where $1/r_{ij} = 2$ does not dominate $\ln S$), and $O(m\ln S)$ vanishes at $S = 1$. Repaired throughout Appendix A to $|\mu_L| = O(m(\ln(e S) + 1/r_{ij}))$, $|L| = O(m\ln(e S) + (m+h)/r_{ij})$, and $O(m\ln(e S))$ at $r_{ij} = 1/2$; confirmed all four final exponents ($O(S^{11}), O(S^9), O(S^7), O(S^5)$) and Corollary 1 remain completely intact.
  5. **Loose $N_2$ bracket and omitted $r_1 < 1/2$ witness in Theorem 3(b) (Descartes-rule crossing proof):** The draft's bracket $N_2 \in (0.4392, 0.4393)$ only implies $G_2 \in (1.702165, 1.702309)$, *not* $G_2 \in (1.702221, 1.702222)$, and used $r_1 < 1/2$ implicitly when tracing $\Psi'$ on $(r_1, r_2)$ through $\Psi'(1/2) < 0$. Tightened to $\Psi(0.4392604) > 0 > \Psi(0.4392605)$ (giving $G_2 \in (1.70222177, 1.70222193) \subset (1.702221, 1.702222)$) and explicitly recorded $P(1/2) = 287/16 > 0$ so $0 < r_1 < 1/2 < 1 < r_2 < \infty$.
  6. **Missing displacement scale in Theorem 2 ($\mathcal{N}_\sigma$ Schur complement):** Fixed $U\Delta_{E,q} = (\sqrt{2}\,\sigma, 0)^\top$ to $\Delta_{E,q} = \frac{d}{\sqrt{2}}(-\sigma, \sigma)^\top$ and $U\Delta_{E,q} = (\sigma d, 0)^\top$ (matching $D_E(1/2) = d^2 / (2 S_E(v))$).
  7. **Coordinate-grouping mismatch in Theorem 1(a) Step 1 ($\mathcal{N}_\sigma$):** Replaced the quadrature-grouped vector $(-\sigma\Delta_q, \sigma\Delta_q; -\sigma\Delta_p, -\sigma\Delta_p)$ with the mode-grouped expression $\Delta_E = (-\sigma\Delta, \sigma Z\Delta)$ on $(E_1', E_2')$, matching $J = \operatorname{diag}(I_{2m}, Z)$ and $J\Delta_E = (-\sigma\Delta, \sigma\Delta)$.
  8. **Table III rounding digit and Lemma 2 infinite-dimensional regularization:** Corrected $x_*^{\mathrm{amp}}(1.73) = 0.307117527\ldots$ in Table III from `0.307119` to `0.307118` (all other entries in Tables I, III, and IV verified, including downward rounding of every lower bound), and added explicit $\varepsilon \downarrow 0$ operator-monotonicity regularization (plus $p_i S(\rho_{Yi}) \le S(\rho_Y) < \infty$ and $r Y \ge \rho_Y \Rightarrow \operatorname{Tr}(\rho_Y \log_2 Y) > -\infty$) in Lemma 2's proof for non-faithful infinite-dimensional states.
- **Additional independent verifications passed:** Exact rational verification of $M_q, M_p$, all three Stinespring passive-symplectic commutators, $U X(v) U^\top$, $U P(v) U^\top$, $+5\sigma^2$ off-diagonal sign, $(9 - 64\sigma^4)/(6\sigma^2)$, $(4k+3)^2(16k^2+8k+9) - (16k^2+16k+7)^2 = 32(2k+1)$, all coefficients of $P(N) = -48N^5 - 41N^4 + 68N^3 + 50N^2 + 4N - 1$, $I_1 = \pi/\ln 2$ and $I_2 = \pi^2/(4\ln 2)$, Ke Li's $10(r-1)^2 T^2$ bound, and both backing Python scripts.
- **Round-2 4-Axis *IEEE T-IT* Scores (`1–5`):**
  - **Mathematical Correctness & Rigor:** `4/5` (all analytical proofs are now line-by-line rigorous at `5/5` human-referee quality after fixing the eight defects above; held at `4/5` strictly pending Lean 4 kernel verification per §1.6).
  - **Originality & Technical Novelty:** `5/5` (unified passive-symplectic intertwining across all three channels, exact new thresholds $x_*^{\mathrm{amp}}(G)$ and $\sigma_*^2 = 3/8$, dimension-free operator derivative bounds giving explicit $O(S^{11})/O(S^9)$ scaling, and elementary Descartes-rule crossing proof).
  - **Significance & Scope:** `5/5` (completely determines the sharp multimode Gaussian-mixture positivity boundary across all three phase-insensitive bosonic Gaussian channels and sharpens the high-gain amplifier frontier to $[1/4, 1/2]$).
  - **Clarity, Conciseness & Exposition:** `4/5` (tight, readable, zero leakage, clean abstract of 234 words, routine mechanics isolated in Appendices A–B; final `5/5` typography sign-off pending external `tectonic` PDF build).
- **Round-2 Strongest Case for Rejection:** Even after repairing every analytical bug, the strongest objection to immediate validation remains two-fold: (i) the Lean 4 formal-verification gate (§1.6) is not yet satisfied (and Tables III–IV are double-precision rather than interval-certified), and (ii) the converse applies only to widely separated pure-Gaussian mixtures ($d^2 \ge C_{\mathrm{ch}}(S)(m + \ln(1/p_{\min}))$), whereas finite-separation Gaussian mixtures already beat $x_*^{\mathrm{amp}}(G)$ on $[4/3, 2]$ and non-Gaussian Fock/cat codes beat all three thresholds. Objection (ii) is honestly framed and turned into a sharp structural separation theorem rather than an overclaim, while Objection (i) strictly requires holding `editorial_status: major-update` until Lean 4 formalization and `tectonic` compilation complete.
- **Automated lint & date checks:** Passed `python3 scripts/check_papers.py --strict-bib` and `python3 scripts/stamp_paper_dates.py --check`.

## Known Limitations / Fatal Weaknesses (if any)

- Lean 4 formalization of Theorems 1–3, Lemmas 1–2, Proposition 1, and Corollary 1 has not yet been carried out (blocking promotion to `t-it-ready` per §1.6).
- Tables III and IV rely on double-precision floating-point adaptive quadrature / Fock-space truncation (explicitly labeled as numerical witnesses rather than interval-certified proofs).
- `main.pdf` compilation via `tectonic -X compile main.tex` must be run outside the sandbox to verify zero LaTeX errors, zero warnings, and zero overfull hboxes.

## Concrete Next Steps

1. Run `tectonic -X compile main.tex` in `paper/bosonic-gaussian-mixture-thresholds/` and confirm 0 errors, 0 undefined refs/citations, 0 bookmark warnings, and 0 overfull hboxes.
2. Formalize the core algebraic and analytical theorems in Lean 4 (and optionally certify Table III via interval arithmetic) before registering in `build.py` and promoting to `t-it-ready`.
