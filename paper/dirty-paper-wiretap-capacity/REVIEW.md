---
paper: dirty-paper-wiretap-capacity
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: security-privacy
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Landmark full-paper resolution of the scalar degraded Gaussian dirty-paper wiretap channel (exact weak/strong secrecy capacity, non-asymptotic equivocation converse, Q -> infinity phase diagram, and certified benchmark at (1,1,1,2)); passed independent fresh-context Round 2 adversarial audit after resolving three edge-case and citation defects, and held at major-update solely pending Lean 4 kernel formalization."
next_steps: "1. Formalize the main theorems and lemmas in Lean 4 with kernel replay and standard-axiom checks (per §1.6). 2. Conduct a post-formalization Lean-to-paper correspondence audit. 3. Upon clearing the Lean gate, promote to t-it-ready (full-paper), stamp verified date, register slug in build.py, and rebuild publication site."
tags: [wiretap-channel, dirty-paper-coding, gaussian-channel, i-mmse, secrecy-capacity, strong-secrecy, noncausal-state]
---

# Peer Review & Editorial Ledger: `dirty-paper-wiretap-capacity`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — passed independent fresh-context Round 2 adversarial mathematical, computational, literature, and standalone audit; held at `major-update` strictly pending Lean 4 kernel formalization per §1.6).
- **Preprint category:** `Full-Paper Preprint` — resolves an open problem posed in 2006 (exact secrecy capacity of the scalar degraded Gaussian dirty-paper wiretap channel with identical state gain), introduces a reusable I-MMSE + conditional-estimation Minkowski ODE comparison converse yielding a non-asymptotic finite-blocklength equivocation bound, proves self-contained continuous-alphabet strong-secrecy achievability directly on $\R^n$, derives the exact three-regime $Q \to \infty$ phase diagram, and evaluates the canonical $(1,1,1,2)$ benchmark algebraically and with certified outward-rounded rational bounds.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 2 independent adversarial pass):**
  - **Correctness & Rigor:** `4/5` (all analytical proofs, quantifiers, boundary cases, Table I–II entries, Fig. 1 coordinates, exact polynomial identities, and outward-rounded rational inequalities independently verified after fixing three Round-2 defects; held below `5/5` strictly because Lean 4 kernel formalization per §1.6 is not yet completed).
  - **Originality & Technical Novelty:** `5/5` (the I-MMSE + no-intercept linear-estimation Minkowski ODE comparison converse completely bypasses Csisz\'ar--K\"orner single-letter auxiliary identification, requires neither zero mean nor Gaussianity nor i.i.d.\ coordinates, and directly yields a non-asymptotic finite-blocklength inequality).
  - **Significance & Scope:** `5/5` (settles the exact weak and strong secrecy capacity of the canonical scalar degraded Gaussian dirty-paper wiretap channel across all $(P, Q, N_Y, N_Z) \in [0, \infty)^4$, resolves the canonical benchmark $(1,1,1,2)$, proves $w(v^*) > 0$ globally, and exposes the three-regime $Q \to \infty$ phase diagram including the strictly sub-Costa intermediate regime $P < N_Z < P + 2N_Y$).
  - **Clarity, Conciseness & Exposition:** `5/5` (self-contained single-paragraph abstract, crisp quantitative prior-art positioning with Table I and Fig. 1, clear 4-step proof roadmap before technical lemmas, routine algebraic verifications and exact rational certification cleanly relegated to Appendices A--B, zero repository leakage).
- **Standalone compliance:** Zero codebase/catalog leakage verified (`scripts/check_papers.py --compile dirty-paper-wiretap-capacity --strict-bib`).
- **Build check:** `python3 scripts/check_papers.py --compile dirty-paper-wiretap-capacity --strict-bib` — 0 errors, 0 warnings, 0 undefined refs/citations, 0 hyperref warnings, 0 overfull hboxes (for `dirty-paper-wiretap-capacity`), and `python3 scripts/stamp_paper_dates.py --check` passed.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Adversarial objection:** A demanding *IEEE T-IT* referee could raise three substantive objections:
  1. *Scope restricted to identical state gain ($\beta = 1$):* The entire I-MMSE ODE comparison engine depends on both Bob and Eve observing noisy versions of the *same* scalar sum $T = X + S$, placing $Y$ and $Z$ on a single SNR trajectory $W_t = \sqrt{t}\,T + N$. Consequently, the paper leaves open the unequal-state-gain Gaussian model $Z = X + \beta S + Z_Z$ ($\beta \ne 1$, where positive secrecy capacity arises even when $N_Y > N_Z$), MIMO/vector dirty-paper wiretap channels, causal-state encoding, and general discrete memoryless state-dependent wiretap channels.
  2. *Non-elementary form of the capacity formula:* Although closed-form in terms of an explicit two-branch function $\Phi(v, k_{\min}(v))$, $C_s(P, Q, N_Y, N_Z)$ remains a one-dimensional optimization whose optimizer is an algebraic number of high degree (e.g., a root of a degree-9 polynomial at $(1,1,1,2)$), rather than a formula in elementary radicals.
  3. *Formal verification not yet completed:* Per the Agentic Information Theory Lean gate (§1.6), the operational capacity and finite-blocklength theorems still lack kernel-checked Lean 4 proofs (even though the analytical proofs are completely elementary once vector I-MMSE is invoked and Theorem 3's rational arithmetic is independently verified).
- **Assessment of objection:** Objections (1) and (2) do not justify rejection or downgrade to a Note. The identical-gain degraded scalar Gaussian dirty-paper wiretap channel $Y = X + S + Z_Y$, $Z = X + S + Z_Z$ is the flagship benchmark studied by Mitrpant--Han Vinck--Luo (2006), Chen--Han Vinck (2008), El-Halabi--Liu--Georghiades--Shamai (2012, constant half-bit gap), and Goldfeld--Cuff--Permuter (2020), and proving that single-auxiliary Gaussian Costa-style binning is globally optimal—via a finite-blocklength I-MMSE conditional-estimation comparison method that eliminates auxiliary-variable identification—is a genuine full-paper breakthrough. The scope boundary ($\beta = 1$ vs.\ $\beta \ne 1$) is delineated accurately and candidly in Remark 1 and Section VI without overclaiming. Objection (3) is purely procedural under §1.6 and is appropriately enforced by keeping `editorial_status: major-update` until the Lean 4 formalization is completed and independently audited.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

The entry module `InfoTheory.PaperProofs.DirtyPaperWiretapCapacity` and its `DirtyPaperWiretapCapacitySupport.Comparison` module pass `lake build`, `lake env leanchecker`, and the entry module’s standard-axiom guard. The entry and the added `DirtyPaperWiretapCapacitySupport.Benchmark` module also passed these checks after the benchmark update.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Exact Weak and Strong Secrecy Capacity) | Operational identification of the scalar optimum and peak-power achievability remain pending. | `NONE` |
| Theorem 1, noiseless-Bob scalar divergence step | `InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.scalarValue_tendsto_noiseless` verifies that the scalar optimum diverges as Bob's positive noise variance approaches zero for positive state and input power. | `MATCH` (scalar proof component) |
| Theorem 2 (Non-Asymptotic Finite-Blocklength and Equivocation Converse) | Pending Lean 4 formalization | `NONE` |
| Theorem 3, degree-nine root, scalar maximization, and decimal bracket at $(1,1,1,2)$ | `DirtyPaperWiretapCapacity.benchmark_unique_root`, `benchmarkRatio_deriv`, `benchmark_ratio_unique_max`, `benchmark_phi_substitution`, `benchmark_scalar_max`, and `benchmark_bits_bracket`. The derivative is negative across $[0,1/2]$ for the critical-point polynomial, and rational endpoint evaluations and log-series bounds certify the printed decimal values for the scalar maximum. | `MATCH` |
| Theorem 3, operational benchmark capacity and binning parameters | The verified scalar calculation gives the benchmark capacity if the capacity formula of Theorem 1 holds. The operational theorem and the reported correlation and binning approximations remain pending in Lean. | `WEAKER` |
| Corollary 1 (Strict Positivity of $w(v^*)$) | `InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.tradeoff_pos_of_maximizer` proves strict positivity at every global maximizer on the exact feasible interval, including the case $w(v^*)=0$ by a smooth local lower comparison. | `MATCH` |
| Corollary 2 (Exact Three-Regime $Q \to \infty$ Limit) | `InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.scalarValue_tendsto_infiniteState` gives all three printed branches, including the boundary equalities, for the exact scalar supremum divided by $\log 2$. The equality with the operational secrecy capacity still depends on Theorem 1. | `WEAKER` (exact scalar limit) |
| Lemma 1 (Second-Moment Feasibility) | `DirtyPaperWiretapCapacity.feasible_iff`, `minCorrelation_feasible` | `WEAKER` (exact scalar domain and minimum correlation; Gaussian normalization, independence, and derivation from block-code moments remain pending) |
| Lemma 2 (I-MMSE Regularity and Baseline Bounds) | Pending Lean 4 formalization | `NONE` |
| Lemma 3 (Properties of the Scalar Gaussian Comparison Law) | `DirtyPaperWiretapCapacity.denominator_pos`, `phi_branches_eq` | `WEAKER` (strict positivity of the penalty denominator and agreement of the two rate branches, including zero residual; Gaussian mutual information and conditional-variance claims remain pending) |
| Lemma 4 (ODE Comparison in the Interior Regime $0 < w < A$) | `DirtyPaperWiretapCapacity.mmse_comparison`, `interior_endpoint_comparison` | `WEAKER` (conditional scalar MMSE comparison and endpoint inequality; the derivation of the hypotheses from I-MMSE and conditional estimation remains pending) |
| Lemma 5 (Continuity and Monotonicity of $\Phi(v, k)$) | `DirtyPaperWiretapCapacity.continuousOn_phi`, `antitone_phi`, `exists_phi_maximizer` | `MATCH` |
| Lemma 6 (Continuous-Alphabet Gaussian Soft Covering) | Pending Lean 4 formalization | `NONE` |
| Lemma 7 (Reliability and Strong Secrecy via Maximal Coupling) | Pending Lean 4 formalization | `NONE` |

The continuation passed the targeted entry build, standard-axiom guard, and kernel replay of the entry and the three changed support modules `DirtyPaperWiretapCapacitySupport.Scalar`, `Optimizer`, and `InfiniteState`. The new proofs use no cited-theorem hypotheses. The manuscript can state the verified scalar limit independently of the operational identification in Theorem 1.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Wyner (1975) | Published bibliographic record (*Bell Syst. Tech. J.*, vol. 54, no. 8, pp. 1355--1387, Oct. 1975) | Standard wiretap channel formulation | Wiretap channel model, weak secrecy, and rate--equivocation region |
| Csisz\'ar--K\"orner (1978) | Published bibliographic record (*IEEE Trans. Inf. Theory*, vol. IT-24, no. 3, pp. 339--348, May 1978) | Standard broadcast confidential-message theorem | Single-letter confidential-message rate region |
| Leung-Yan-Cheong--Hellman (1978) | Published bibliographic record (*IEEE Trans. Inf. Theory*, vol. IT-24, no. 4, pp. 451--456, Jul. 1978) | Standard Gaussian wiretap capacity | State-free Gaussian wiretap capacity $\frac{1}{2}\log_2\frac{1+P/N_Y}{1+P/N_Z}$ |
| Gel'fand--Pinsker (1980) | Published bibliographic record (*Probl. Control Inf. Theory*, vol. 9, no. 1, pp. 19--31, 1980) | Standard noncausal-state capacity | Noncausal state capacity formula |
| Costa (1983) | Published bibliographic record (*IEEE Trans. Inf. Theory*, vol. IT-29, no. 3, pp. 439--441, May 1983) | Standard dirty-paper coding paper | Dirty-paper capacity $\frac{1}{2}\log_2(1 + P/N_Y)$ |
| Guo--Shamai--Verd\'u (2005) | arXiv:cs/0412108 / *IEEE Trans. Inf. Theory*, vol. 51, no. 4, pp. 1261--1282, Apr. 2005 | `https://arxiv.org/pdf/cs/0412108` | Theorem 2 (vector I-MMSE identity $\frac{d}{d\,\mathrm{snr}} I(\mathbf{X}; \sqrt{\mathrm{snr}}\,\mathbf{H}\mathbf{X}+\mathbf{N}) = \frac{1}{2}\mathrm{mmse}(\mathrm{snr})$ for $\E\|\mathbf{X}\|^2 < \infty$) |
| Mitrpant--Han Vinck--Luo (2006) | Published bibliographic record (*IEEE Trans. Inf. Theory*, vol. 52, no. 5, pp. 2181--2190, May 2006) | IEEE/open-access metadata & restatements | Gaussian dirty-paper wiretap achievable region and positive rate when $N_Y > N_Z$ under unequal state gains |
| Liu--Chen (2007) | Published bibliographic record (*Proc. 41st Asilomar Conf. ACSSC*, pp. 893--897, Nov. 2007) | IEEE/Asilomar metadata | Two-sided CSI wiretap channel achievable rate--equivocation region |
| Chen--Han Vinck (2008) | Published bibliographic record (*IEEE Trans. Inf. Theory*, vol. 54, no. 1, pp. 395--402, Jan. 2008) | IEEE metadata + Goldfeld--Cuff--Permuter (2020) restatement | Single-auxiliary inner bound $\max[I(U;Y) - \max\{I(U;S), I(U;Z)\}]^+$ and Gaussian dirty-paper wiretap evaluation |
| Guo--Wu--Shamai--Verd\'u (2011) | arXiv:1004.3332 / *IEEE Trans. Inf. Theory*, vol. 57, no. 4, pp. 2371--2385, Apr. 2011 | `https://arxiv.org/pdf/1004.3332` | Verified Theorem 1 is MMSE concavity in $P_X$ while Proposition 7 is scalar $C^\infty$ smoothness for $\mathrm{snr} > 0$; removed erroneous `[Thm. 1]` citation in Round 2 |
| Chia--El Gamal (2012) | Published bibliographic record (*IEEE Trans. Inf. Theory*, vol. 58, no. 5, pp. 2838--2849, May 2012) | IEEE metadata | Causal-state wiretap channel model and inner/outer bounds |
| El-Halabi--Liu--Georghiades--Shamai (2012) | arXiv:1101.1688v3 / *IEEE Trans. Inf. Theory*, vol. 58, no. 6, pp. 3419--3429, Jun. 2012 | `https://arxiv.org/pdf/1101.1688` | Deterministic view and half-bit gap for degraded Gaussian dirty-paper wiretap channel |
| Cuff (2013) | arXiv / *IEEE Trans. Inf. Theory*, vol. 59, no. 11, pp. 7071--7096, Nov. 2013 | IEEE/arXiv metadata | Soft covering lemma for channel resolvability / synthesis |
| Goldfeld--Cuff--Permuter (2020) | arXiv:1608.00743 / *IEEE Trans. Inf. Theory*, vol. 66, no. 3, pp. 1497--1519, Mar. 2020 | `https://arxiv.org/pdf/1608.00743` | Semantic-security/strong-secrecy noncausal-state wiretap inner bounds via soft covering and special exact cases |
| Bunin--Goldfeld--Permuter--Shamai--Cuff--Piantanida (2020) | Published bibliographic record (*IEEE Trans. Inf. Forensics Security*, vol. 15, pp. 1541--1556, 2020) | IEEE/DBLP metadata | Exact 6-author list verified; key and message semantic-security over state-dependent channels |
| Sreekumar--Bunin--Goldfeld--Permuter--Shamai (2021) | Published bibliographic record (*IEEE Trans. Inf. Theory*, vol. 67, no. 3, pp. 1433--1445, Mar. 2021) | IEEE/ORCID/BGU metadata | Exact 5-author list and pages 1433--1445 verified; cost-constrained wiretap channels |

## Round-by-Round Review Log

### Round 1 (2026-12-12, drafting and internal verification pass)
- **Mathematical correctness:** Drafted full standalone manuscript incorporating the complete I-MMSE + conditional-estimation ODE comparison converse, the non-asymptotic finite-blocklength and equivocation converse (Theorem 2), self-contained continuous-alphabet strong-secrecy achievability (Lemmas 6--7), strict positivity of $w(v^*)$ (Corollary 1), the exact three-regime $Q \to \infty$ phase diagram (Corollary 2), and the exact algebraic evaluation at $(1,1,1,2)$ (Theorem 3) with exact rational certification of $0.3157933583 < C_s(1,1,1,2) < 0.3157933584$ bits/use.
- **Computational verification performed during drafting:**
  - Verified exact polynomial identity $p'(x)q(x) - p(x)q'(x) = 2f(x)$ using `fractions.Fraction`.
  - Verified $f'(x) \le -80 + 2166949/390625 < -74 < 0$ on $[0, 1/5]$, $f(x_{\mathrm{lo}}) > 0 > f(x_{\mathrm{hi}})$ for $x_{\mathrm{lo}} = 1613959071 \times 10^{-10}$, $x_{\mathrm{hi}} = 1613959072 \times 10^{-10}$, and the MVT rational bound $1.5492679854307283491 < r_{\mathrm{lo}} < p(x^*)/q(x^*) \le r_{\mathrm{hi}} < 1.5492679854307283493$, strictly certifying $0.3157933583 < C_s(1,1,1,2) < 0.3157933584$.
  - Corrected the 6-decimal rounding of the separate genie/wiretap outer bound in Table I to its exact closed form $\frac{1}{2}\log_2\frac{1+\sqrt{5}}{2} = 0.3471209568\ldots \approx 0.347121$ (at $v = 1 + \sqrt{5}$).
- **Novelty & literature check:** Verified exact bibliographic metadata for all 16 cited references.
- **Standalone & Agentic T-IT formatting check:** Zero internal codebase/catalog leakage, zero uncited BibTeX entries, single-paragraph self-contained abstract, native `IEEEtran` theorems, clean `\markboth`, `\thispagestyle{plain}`, valid `% PAPER-DATE`, and verbatim Alphabet Inc. personal-capacity disclaimer in `\section*{Acknowledgment}`.

### Round 2 (2026-12-12, independent fresh-context adversarial referee pass)
- **Line-by-line proof & edge-case audit:** Audited every theorem, corollary, lemma, proof step, quantifier, sign check, Table I--II entry, all 73 Fig. 1 TikZ coordinates, Appendix A identities (also tested across 200 random parameter tuples), and Appendix B exact polynomial and `fractions.Fraction` / 60-digit `Decimal` outward-rounding computations.
- **Substantive defects caught and fixed directly in `main.tex`:**
  1. *Noiseless edge case ($N_Y = N_Z = 0$) in Definition 1 and equivocation converse (Theorem 2):* Under the Round-1 wording ($|\mathcal{M}_n| \ge 2^{nR}$ without an upper rate cap), a super-exponential codebook $|\mathcal{M}_n| = 2^{n^2}$ at $N_Y = N_Z = 0, P > 0$ could achieve $P_e^{(n)} = 1/n \to 0$ yet $\frac{1}{n}H_2(M \mid Z^n) \to 1 > 0 = C_s$; the Round-1 proof ruled out super-exponential $|\mathcal{M}_n|$ only for $N_Y > 0$. **Fixed:** Adopted the standard Wyner/Csisz\'ar--K\"orner rate--equivocation definition ($\lim_{n\to\infty}\frac{1}{n}\log_2|\mathcal{M}_n| = R$) in Definition 1, and decoupled the weak-secrecy converse in the proof of Theorems 1--2 via $(1 - P_e^{(n)})R - \frac{1}{n} \le \frac{1}{n}I_2(M; Y^n) \le \frac{1}{n}I_2(M; Z^n) + C_s$ so weak secrecy holds unconditionally for all $|\mathcal{M}_n| \ge 2^{nR}$ and all $N_Y, N_Z \ge 0$.
  2. *Case 4 ($N_Y = 0 < N_Z$) intermediate inequality and decoder derandomization (Section IV):* The Round-1 proof of $C_s(P, Q, 0, B) = +\infty$ asserted $C_s(P, Q, A, B) \ge \frac{1}{\log 2}\min\{L_{1/A}(P), H_{1/A}(P+Q)\}$ for arbitrary $A > 0$, which fails whenever $0 < w(P+Q, \sqrt{Q}) < A$ (e.g., at $(P,Q,A,B)=(1,4,1,2)$ where $w = 2\sqrt{7}-5 \approx 0.2915 \in (0, 1)$). Furthermore, adding local Gaussian noise at Bob requires derandomization to satisfy the deterministic decoder $\phi_n(Y^n)$ of Section II-A. **Fixed:** Restricted to $0 < A < B$ with $A < w$ whenever $w > 0$ (valid since $w$ is independent of $A$), and added averaging over $\tilde{Z}_Y^n$ to obtain a deterministic shift $\tilde{z}_Y^n$.
  3. *Incorrect theorem number in `GuoWuShamaiVerdu11` (Lemma 2 proof):* Round 1 cited `\cite[Thm.~1]{GuoWuShamaiVerdu11}` for $C^\infty((0,\infty))$ smoothness of vector Gaussian mutual information. Primary-source inspection showed Theorem 1 of Guo--Wu--Shamai--Verd\'u (2011) is concavity of MMSE in $P_X$, while smoothness is Proposition 7 (stated for scalar inputs). **Fixed:** Simplified Lemma 2(1) and Lemma 4(2) to rely strictly on differentiability (hence continuity) on $(0, \infty)$ from `\cite[Thm.~2]{GuoShamaiVerdu05}` and the elementary Mean Value Theorem, citing `\cite{GuoWuShamaiVerdu11}` only generally for further MMSE regularity properties.
- **Additional precision & exposition refinements applied in `main.tex`:**
  - Restricted Theorem 1's peak-power achievability quantifier cleanly to $R \in [0, C_s(P,Q,N_Y,N_Z))$ (plus $R = 0$ when $C_s = 0$).
  - Noted explicitly in Lemma 3(1) that $B - 2w = M_0^2 + r \ge (\sqrt{v+B}-\sqrt{v})^2 > 0$ holds for all $(v, k) \in \mathcal{F}(P, Q)$ including $r = 0$, and eliminated a minor circular phrasing at $w = A$ in the proof of Lemma 3(4).
  - Tightened Section I-A's description of Liu--Chen (2007) to two-sided state information (removing an unverified attribution of encoder-only superposition refinements).
  - Clarified relative openness excluding $v_{\max}$ in Corollary 1, added the one-line justification of $0 \le \Phi(v, k) \le L_a(r)$ and cross-branch uniform convergence in Corollary 2, and updated Table II row 1 to display the full maximizer interval $u^* \in [0, P - B]$ ($w_\infty \le 0$) when $B \le P$.
- **Independent verification results:**
  - Confirmed abstract length (223 words, single paragraph, no `\ref`/`\cite`/displayed equations), 16/16 BibTeX entries cited with zero uncited keys, and exact author/page/volume metadata across all 16 references.
  - Confirmed all 73 TikZ curve coordinates in Fig. 1 match exact values within $\le 1.5 \times 10^{-4}$, all 7 rows of Table I match to 6 decimal places, all Appendix A identities hold across 200 random parameter tuples, and all Appendix B exact polynomial and outward-rounded rational inequalities hold identically.
  - Confirmed Remark 1's claim that positive secrecy capacity arises for $N_Y > N_Z$ even at $\beta = 0$ (explicitly checked at $(P,Q,N_Y,N_Z)=(1,100,2,1)$ with Costa $\alpha = 1/3$).

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for `t-it-ready`:** Lean 4 formalization of the main results (per §1.6) has not yet been completed.
- **Non-blocking primary-source note:** Full PDFs of the published IEEE journal versions of Mitrpant--Han Vinck--Luo (2006) and Chen--Han Vinck (2008) were not locally available; their bibliographic metadata and statements were verified via open-access records and faithful restatements in Goldfeld--Cuff--Permuter (2020) and El-Halabi *et al.* (2012).

## Concrete Next Steps

1. Formalize Theorems 1--3, Corollaries 1--2, and Lemmas 1--7 in Lean 4 and certify every module with `lake build`, `lake env leanchecker`, and standard-axiom guards.
2. Perform a post-formalization Lean-to-paper correspondence audit updating the Paper-to-Lean Verification Map in `REVIEW.md`.
3. Upon clearing the Lean gate, promote `REVIEW.md` to `editorial_status: t-it-ready` with `paper_type: full-paper`, run `python3 scripts/stamp_paper_dates.py --compile`, verify `check_papers.py`, register `dirty-paper-wiretap-capacity` in `build.py`, and rebuild the publication site.
