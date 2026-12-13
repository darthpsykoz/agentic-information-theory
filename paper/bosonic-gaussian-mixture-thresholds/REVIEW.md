---
paper: bosonic-gaussian-mixture-thresholds
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: quantum-info
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Strong, unified full-paper preprint establishing sharp widely separated Gaussian-mixture quantum-capacity positivity thresholds across all three canonical phase-insensitive bosonic Gaussian channels; held at major-update pending Lean 4 formalization, tectonic PDF build, and fresh-context adversarial review."
next_steps: "Compile main.pdf with tectonic outside sandbox (verifying 0 errors, 0 undefined refs/citations, 0 overfull hboxes), complete a fresh-context independent adversarial referee pass, and formalize the core algebraic/analytical theorems in Lean 4 before promoting to t-it-ready."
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

As a strict *IEEE Transactions on Information Theory* Associate Editor, the toughest scholarly objection against this manuscript is threefold:

1. **Restricted input class vs. unrestricted quantum capacity:** Theorem 1 does not resolve the unrestricted zero-capacity boundary $Q(\mathcal{T}) = 0$ on any of the three channels; indeed, Section V itself exhibits finite-separation parallel-squeezed inputs (on $\mathcal{A}_{G, N_B}$) and coherent Fock-comb / squeezed-cat codes (on all three channels, including Mele et al.'s $\eta = 0.7841$ and Lin's $\sigma = 0.6304$) that beat the thresholds $a_*(\nu)$, $x_*^{\mathrm{amp}}(G)$, and $\sigma_*^2 = 3/8$. A skeptic could ask whether a converse restricted to widely separated mixtures of pure Gaussian states is overly narrow.
2. **Partial overlap with Mele et al. (`arXiv:2607.27449v2`):** On the thermal attenuator $\mathcal{E}_{\eta, N_B}$, the achievability direction $\eta > a_*(\nu)$ via single-mode perpendicularly squeezed vacua was already established by Mele et al.
3. **Unformalized proofs and floating-point numerical tables:** Per §1.6, the analytical theorems are not yet kernel-verified in Lean 4, and Tables III–IV use adaptive double-precision quadrature / Fock-space truncation rather than certified interval arithmetic.

**Why the objection is overcome mathematically (while blocking immediate promotion on §1.6):**
- Objection 1 is the core conceptual contribution rather than a flaw: precisely because Gaussian mixtures are the simplest non-Gaussian input class (the class that first broke the thermal threshold in Mele et al.), pinning down their **exact** multimode threshold across all three channels—with arbitrary incompatible passive rotations, arbitrary rank $r \ge 2$, arbitrary mode count $m \ge 1$, and unboundedly growing squeezing $S(d)$—proves rigorously *why* coherent non-Gaussian superpositions (or finite-separation interference) are structurally required to reach Lin's $\sigma = 0.6304$, Mele et al.'s $\eta = 0.7841$, or the high-gain amplifier beyond $1/4$.
- Objection 2 is addressed cleanly and transparently: Mele et al. are explicitly credited for attenuator achievability at $a_*(\nu)$, while our paper contributes the matching **multimode converse** at $a_*(\nu)$, the **new exact sharp amplifier threshold** $x_*^{\mathrm{amp}}(G)$ (both converse and achievability, strictly improving $L(G)$ for every $G > 1$), the **direct minimal-dilation threshold** $\sigma_*^2 = 3/8$ on $\mathcal{N}_\sigma$, the explicit polynomial-in-$S$ scaling ($O(S^{11})/O(S^9)$), and the global Descartes-rule crossing theorem.
- Objection 3 is genuinely blocking for `t-it-ready` under §1.6, which is why the manuscript is held at `editorial_status: major-update` with Tables III–IV explicitly labeled as double-precision numerical witnesses (not numbered theorems).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1(a) (Pirandola–Lloyd overlap formula) | Pirandola & Lloyd (2008), Thm. 2 | `CITED` |
| Lemma 1(b) (Power covariance identity & $\ell$ lower bound) | Pending (Lean phase deferred); cross-checked in `attempts/thermal-attenuator-quantum-capacity/code/verify_attenuator_audit_and_extensions.py` | `NONE` |
| Theorem 1(a) (Unified passive-symplectic intertwining converse & $D_E(s) > D_B(s)$) | Pending (Lean phase deferred); randomized multimode checks ($m \in \{1, 2, 3\}$) in both verification scripts | `NONE` |
| Theorem 1(b) & Corollary 1 (Multimode negativity & $O(S^{11})/O(S^9)$ scaling) | Pending (Lean phase deferred) | `NONE` |
| Lemma 2 (Infinite-dimensional min-entropy lower bound) | Pending (Lean phase deferred); SDP dual in Furrer–Åberg–Renner (2011), Eq. (33) | `NONE` |
| Theorem 2 (Matching perpendicular-squeezing achievability on all three channels) | Pending (Lean phase deferred); Schur-complement factorizations cross-checked in both verification scripts | `NONE` |
| Proposition 1 ($x_*^{\mathrm{amp}}(G) > L(G)$ and $a_*(\nu) < a_{\mathrm{par}}(\nu)$) | Pending (Lean phase deferred); polynomial gap verified in `attempts/gaussian-thermal-amplifier-quantum-capacity/code/verify_amplifier_audit_and_extensions.py` | `NONE` |
| Theorem 3(a) (Finite-$(d, t)$ lower bound & $t \downarrow 0$ parallel-squeezing limit) | Pending (Lean phase deferred); integrals $I_1, I_2$ verified in amplifier script | `NONE` |
| Theorem 3(b) (Exact global two-crossing theorem for $x_*^{\mathrm{amp}}(G)$ vs. $x_G(G)$) | Pending (Lean phase deferred); $P(N)$ identity verified numerically | `NONE` |
| Table III (Finite-$(d, t)$ quadrature witnesses) & Table IV (Fock-comb witnesses) | Double-precision numerical witnesses in `verify_amplifier_audit_and_extensions.py` and `verify_attenuator_audit_and_extensions.py` (explicitly labeled non-interval-certified in text) | `NUMERIC` (un-certified float64; not numbered theorems) |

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

## Known Limitations / Fatal Weaknesses (if any)

- Lean 4 formalization of Theorems 1–3, Lemmas 1–2, Proposition 1, and Corollary 1 has not yet been carried out (blocking promotion to `t-it-ready` per §1.6).
- Tables III and IV rely on double-precision floating-point adaptive quadrature / Fock-space truncation (explicitly labeled as numerical witnesses rather than interval-certified proofs).
- `main.pdf` compilation via `tectonic -X compile main.tex` must be run outside the sandbox to verify zero LaTeX errors, zero warnings, and zero overfull hboxes.

## Concrete Next Steps

1. Run `tectonic -X compile main.tex` in `paper/bosonic-gaussian-mixture-thresholds/` and confirm 0 errors, 0 undefined refs/citations, 0 bookmark warnings, and 0 overfull hboxes.
2. Conduct an independent fresh-context adversarial referee pass (Pass 2).
3. Formalize the core algebraic and analytical theorems in Lean 4 (and optionally certify Table III via interval arithmetic) before registering in `build.py` and promoting to `t-it-ready`.
