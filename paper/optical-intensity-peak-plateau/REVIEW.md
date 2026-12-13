---
paper: optical-intensity-peak-plateau
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Strong flagship Full-Paper Preprint unifying four rigorously proved finite-SNR results for the optical intensity channel (universal binary optimality, peak-inactive binary plateau, sharp exponential peak-penalty law, and zero-slack piecewise Gaussian–exponential duality bound). Pass-2 fresh-context adversarial audit fixed three minor boundary/exponent edge cases, verified Li (2025) primary-source metadata, and tightened the abstract; held at major-update solely pending §1.6 Lean 4 gate."
next_steps: "Recompile main.pdf after Pass-2 fixes and formalize core analytic theorems in Lean 4 once continuous-alphabet Bridge/Known infrastructure is ready."
tags: [optical-intensity-channel, channel-capacity, discrete-input, peak-power, duality-bounds, kkt-conditions]
---

# Peer Review Record — `optical-intensity-peak-plateau`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, gated solely by §1.6 Lean 4 formal-verification requirement; Pass-2 adversarial refereeing completed)
- **Preprint category:** `Full-Paper Preprint`
- **4-Axis *IEEE T-IT* Assessment (Updated Pass 2):**
  - **Correctness & Rigor:** `4/5` — Every numbered theorem, lemma, and proposition (Theorems 1–4, Lemma 1, Propositions 1–2) has been independently audited line by line and cross-checked numerically (`g'(x)` cancellation, `U_1` Table II values and low-SNR inequality, `A_conv = 2.92167`, `delta_0 = 0.83992368`, Prop. 1 Hermite norm bound); held below `5/5` strictly by the §1.6 Lean 4 gate.
  - **Originality & Technical Novelty:** `4.5/5` — Four genuinely new results: (i) the peak-inactive binary plateau theorem ($A \notin \supp(P^*)$ on $(x_1^*, x_2)$ of diverging width $\sim \sqrt{2\ln(1/\mathcal{E})}$ and non-concavity of $C_B^{\mathrm{abs}}(A, \mathcal{E})$ in $A$), (ii) the sharp two-sided exponential peak-penalty law $C_A(m) - F_R(m) = \Theta_m(e^{-C_A'(m)R})$ with bounded support gaps, (iii) the exact derivative cancellation $g'(x) = \Phi(\delta-x)(x-\lambda) - K\varphi(\delta-x)$ yielding a zero-slack single-parameter bound $U_1(\mathcal{E}; \delta)$ simultaneously sharp at high, low, and moderate SNR, and (iv) the universal $\sech^2$-curvature binary threshold $A_{\mathrm{conv}} > \sqrt{2\pi}$ valid across all duty cycles $\alpha \in (0, 1]$.
  - **Significance & Scope:** `4.5/5` — Shrinks the moderate-SNR closed-form gap from $0.56$–$0.82$ bits to $0.0037$–$0.0051$ bits, discovers an unexpected failure of peak-boundary occupancy and peak-concavity in asymmetric optical channels, and quantifies the exact exponential cost of peak clipping.
  - **Clarity, Conciseness & Exposition:** `4.5/5` — Clean standalone IEEEtran structure; technical low-$\mathcal{E}$ asymptotics placed in Appendix A; clear separation of proved theorems from numerical benchmarks; zero repository leakage and 13/13 cited BibTeX entries.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A tough *IEEE T-IT* referee could raise three objections:
1. **Unification breadth vs. single-theme focus:** The paper combines four results spanning both Model~A and Model~B; a referee could ask whether Model~B (binary plateaus) and Model~A (peak-penalty + zero-slack duality) would read even more tightly if their connection (via $F_R(m) = C_B^{\mathrm{abs}}(R, m)$ and KKT geometry) is emphasized even more explicitly in Sections III–V.
2. **Double-precision numerical illustrations:** The numerical tricritical point $\mathcal{E}_c \approx 0.09161$ and the $10^{-5}$-bit dual brackets in Section VI use float64 quadrature rather than certified interval arithmetic. While the paper labels Section VI cleanly as numerical illustrations rather than theorems, upgrading $A_{\mathrm{conv}} > 2.92$ and Table II to outward-rounded interval arithmetic would further strengthen the manuscript.
3. **Analytic low-SNR range vs. full tricritical proof:** Theorem 2 proves plateau existence for all sufficiently small $\mathcal{E} > 0$, while the exact tricritical value $\mathcal{E}_c \approx 0.09161$ and uniqueness of the tricritical transition remain numerical observations (candidly noted as an open problem in Section VII).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1 (Atom at zero & active-average binary structure) | None yet (analytically audited) | `NONE` |
| Theorem 1 (Curvature unimodality, universal binary region $A_{\mathrm{conv}} > \sqrt{2\pi}$, scalar criterion) | None yet (analytically audited; $A_{\mathrm{conv}} \approx 2.92167$ cross-checked) | `NONE` |
| Theorem 2 (Peak-inactive binary plateau & low-$\mathcal{E}$ asymptotics) | None yet (analytically audited) | `NONE` |
| Proposition 1 (Effective peak cutoff & finite-grid computability) | None yet (analytically audited) | `NONE` |
| Theorem 3 (Sharp peak-penalty law $C_A(m) - F_R(m) = \Theta_m(e^{-\lambda R})$ & support bounds) | None yet (analytically audited) | `NONE` |
| Theorem 4 (Zero-slack piecewise Gaussian–exponential duality bound $U_1(\mathcal{E}; \delta)$) | None yet (analytically audited; $\delta_0$, Table II, and low-SNR bound cross-checked) | `NONE` |
| Proposition 2 (Shifted-exponential dual tail lemma & quadratic grid supremum) | None yet (analytically audited) | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Lapidoth, Moser & Wigger (2009) | *IEEE Trans. Inf. Theory* 55(10):4449–4461, Oct. 2009 | arXiv:0903.1820 | Thms. 6, 14, 15; eqs. (46), (48) |
| Chan, Hranilovic & Kschischang (2005) | *IEEE Trans. Inf. Theory* 51(6):2073–2088, Jun. 2005 | Published journal | Discreteness & KKT conditions |
| Fahs & Abou-Faycal (2018) | *IEEE Trans. Inf. Theory* 64(2):1178–1198, Feb. 2018 | arXiv:1602.00878 | Unbounded discrete support under average cost |
| L.-G. Li (2025) | *IEEE Trans. Inf. Theory* 71(10):7504–7517, Oct. 2025 | Verified published metadata (arXiv:2310.15756) | Low-SNR asymptotics $\mathcal{E}\sqrt{\frac{1}{2}\ln(1/\mathcal{E})}$ |
| Barletta & Dytso (2026) | arXiv:2604.14915, Apr. 2026 | arXiv:2604.14915 | Thms. 1–3 (near-optimal support size) |
| Guo, Shamai & Verdú (2005) | *IEEE Trans. Inf. Theory* 51(4):1261–1282, Apr. 2005 | Published journal | I-MMSE relation |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Drafting & Self-Audit)
- Audited Theorems 1–4, Lemma 1, and Propositions 1–2 line by line; numerically cross-checked `g'(x)` cancellation (`< 1e-10`), `U_1` gap (`0.0037`–`0.0051` bits), and empirical `e^{\lambda R}(C_A(1) - F_R(1)) -> 0.30` bits. Flagged Li (2025) published journal metadata for Pass-2 confirmation.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Pass)
- **Line-by-line mathematical audit and fixes applied in `main.tex` and `references.bib`:**
  1. *Theorem 1(2) boundary case fixed (`main.tex`):* The converse proof of the scalar criterion $h'_{A, \alpha}(A) \ge 0$ when $h''_{A, \alpha}(A) \le 0$ previously handled $h''(A) = 0, A = c$ and then assumed $c - r < A$, omitting the boundary case $A = c - r$ (where $h''_{A, \alpha}(A) = 0$ and $A < c$). Fixed cleanly: whenever $h''_{A, \alpha}(A) = 0$ and $A \le c$, unimodality gives $h'' > 0$ on $[0, A)$ so strict convexity on $[0, A]$ immediately implies $h < 0$ on $(0, A)$.
  2. *Appendix A Gaussian-tail exponent fixed (`main.tex`):* For $\Delta \in [\frac{1}{2}x_1^*, 2x_1^*]$ ($s \ge \frac{1}{2}x_1^*$), splitting $\E[\ln(1 + e^{-x_1^*(s + Z)})]$ at $Z = -s/2$ gives a tail of order $O(x_1^* e^{-s^2/8}) = O(x_1^* e^{-(x_1^*)^2/32})$, not $O(e^{-(x_1^*)^2/8})$ as printed. Corrected both occurrences (still super-polynomially smaller than the $O(1/x_1^*)$ main error).
  3. *Proposition 2(2) degenerate constant-difference edge case clarified (`main.tex`):* Noted explicitly that if $Q_1 - Q_2$ is constant (forcing $f'' \equiv 1$ on $[x_i, x_{i+1}]$), $Q_1 \equiv Q_2$ is convex and maximized at $\{0, h\}$ rather than having a unique crossing $t^*$.
  4. *Abstract tightened and notation unified (`main.tex`):* Trimmed abstract from 259 words to ~233 words (within the 150–250 word guideline of §1.1) and unified `\log` $\to$ `\ln` to match the rest of the paper.
  5. *Primary-source verification of Li (2025) (`references.bib`):* Verified published bibliographic details (*IEEE Trans. Inf. Theory*, vol. 71, no. 10, pp. 7504–7517, Oct. 2025, author Long-Guang Li) and updated `author = {L. Li}` to `author = {L.-G. Li}`.
- **Verification checks:** Independently re-verified Proposition 1's Hermite norm bound ($\|w(u+Z)\|_2 \le 3(1+R^2) \le 5(1+R^2)$), Theorem 3's double-smoothing and signed mass-restoration proofs, Theorem 4's exact derivative cancellation, $\delta_0 = 0.83992368$, high-SNR $1/\mathcal{E}$ coefficient, all four steps (i)–(iv) and monotonicity of the low-SNR inequality for $\delta \ge 3$ ($-0.132543 < -0.1325$), Table II $U_1(\mathcal{E})$ and $\delta^*$ values to 6 digits, $A_{\mathrm{conv}} = 2.921668$, 13/13 cited BibTeX entries, and zero repository leakage (`check_papers.py --strict-bib` clean).
- **Disposition:** Mathematically publication-ready as a **Full-Paper Preprint**; held at `editorial_status: major-update` strictly due to the §1.6 Lean 4 formal-verification gate (Correctness capped at `4/5` until Lean proofs are completed).
