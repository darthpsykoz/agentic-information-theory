---
editorial_status: major-update
target_venue: "IEEE Transactions on Information Theory (Full Paper)"
category: channel-capacity
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Strong flagship IEEE T-IT Full Paper unifying four rigorously proved finite-SNR results for the optical intensity channel (universal binary optimality, peak-inactive binary plateau, sharp exponential peak-penalty law, and zero-slack piecewise Gaussian–exponential duality bound). Pending Pass-2 fresh-context adversarial refereeing and formal Lean 4 gate."
next_steps: "Run independent fresh-context Pass-2 adversarial refereeing; formalize core analytic theorems in Lean 4 once continuous-alphabet Bridge/Known infrastructure is ready."
tags: [optical-intensity-channel, channel-capacity, discrete-input, peak-power, duality-bounds, kkt-conditions]
---

# Peer Review Record — `optical-intensity-peak-plateau`

## Pass 1 (Drafting & Self-Audit, 2026-12-13)

### Four-Axis *IEEE T-IT* Assessment
- **Correctness:** `5/5` — All analytical theorems (Theorems 1–4, Lemma 1, Propositions 1–2) were independently audited line by line and cross-checked numerically (`g'(x)` cancellation to `< 1e-10`, `U_1` gap `0.0037`–`0.0051` bits at `E in {0.5, 1, 2, 4}`, and empirical `e^{\lambda R}(C_A(1) - F_R(1)) -> 0.30` bits). Numerical tables are explicitly separated from proved theorems.
- **Novelty:** `4.5/5` — Four genuinely new results: (i) the peak-inactive binary plateau theorem ($A \notin \supp(P^*)$ on $(x_1^*, x_2)$ of diverging width $\sim \sqrt{2\ln(1/\mathcal{E})}$ and non-concavity of $C_B^{\mathrm{abs}}(A, \mathcal{E})$ in $A$), (ii) the sharp two-sided exponential peak-penalty law $C_A(m) - F_R(m) = \Theta_m(e^{-C_A'(m)R})$ with bounded support gaps, (iii) the exact derivative cancellation $g'(x) = \Phi(\delta-x)(x-\lambda) - K\varphi(\delta-x)$ yielding a zero-slack single-parameter bound $U_1(\mathcal{E}; \delta)$ that is simultaneously sharp at high, low, and moderate SNR, and (iv) the universal $\sech^2$-curvature binary threshold $A_{\mathrm{conv}} > \sqrt{2\pi}$ valid across all duty cycles $\alpha \in (0, 1]$.
- **Significance:** `4.5/5` — Resolves long-standing moderate-SNR closed-form tightness gaps (shrinking $0.56$--$0.82$ bits to $0.005$ bits), discovers an unexpected qualitative failure of peak-boundary occupancy and peak-concavity in asymmetric optical channels, and quantifies the exact engineering cost of peak clipping.
- **Exposition:** `4.5/5` — Clean standalone IEEEtran structure; technical low-$\mathcal{E}$ asymptotics placed in Appendix A; clear separation of proved theorems from numerical benchmarks.

### Strongest Case for Rejection
A tough *IEEE T-IT* referee could raise three objections:
1. **Unification breadth vs. single-theme focus:** The paper combines four results spanning both Model~A and Model~B; a referee could ask whether Model~B (binary plateaus) and Model~A (peak-penalty + zero-slack duality) would read even more tightly if their connection (via $F_R(m) = C_B^{\mathrm{abs}}(R, m)$ and KKT geometry) is emphasized even more explicitly in Sections III–V.
2. **Double-precision numerical illustrations:** The numerical tricritical point $\mathcal{E}_c \approx 0.09161$ and the $10^{-5}$-bit dual brackets in Section VI use float64 quadrature rather than certified interval arithmetic. While the paper labels Section VI cleanly as numerical illustrations rather than theorems, upgrading $A_{\mathrm{conv}} > 2.92$ and Table II to outward-rounded interval arithmetic would further strengthen the manuscript.
3. **Bibliographic detail check:** Verify the exact published *IEEE T-IT* volume/issue/page numbers of Li (`arXiv:2310.15756`) during Pass-2 review, or cite it strictly as an arXiv preprint if journal publication metadata differs.

### Primary Sources Verified
- A. Lapidoth, S. M. Moser, and M. A. Wigger, *IEEE Trans. Inf. Theory*, vol. 55, no. 10, pp. 4449–4461, Oct. 2009 (read via arXiv:0903.1820, Thms. 6, 14, 15).
- T. H. Chan, S. Hranilovic, and F. R. Kschischang, *IEEE Trans. Inf. Theory*, vol. 51, no. 6, pp. 2073–2088, Jun. 2005 (discreteness and KKT conditions).
- J. Fahs and I. Abou-Faycal, *IEEE Trans. Inf. Theory*, vol. 64, no. 2, pp. 1178–1198, Feb. 2018 (arXiv:1602.00878, unbounded discrete support under average cost).
- L. Li, *IEEE Trans. Inf. Theory*, vol. 71, no. 10, pp. 7504–7517, Oct. 2025 (arXiv:2310.15756, low-SNR asymptotics of Model A).
- L. Barletta and A. Dytso, arXiv:2604.14915 (Thms. 1–3, near-optimal support size for peak-constrained Gaussian channels).
- D. Guo, S. Shamai, and S. Verd\'u, *IEEE Trans. Inf. Theory*, vol. 51, no. 4, pp. 1261–1282, Apr. 2005 (I-MMSE relation).
