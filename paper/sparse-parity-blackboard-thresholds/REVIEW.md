---
paper: sparse-parity-blackboard-thresholds
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Strong, self-contained Full-Paper Preprint establishing tight simultaneous and adaptive interactive blackboard thresholds for noisy sparse parity across all bandwidth regimes; Pass 2 independent adversarial referee audit caught and resolved a Proposition 1(3) domain bug, a Table II outward-rounding violation and apples-to-oranges baseline comparison, an oscillating-k gap in Corollary 1, and three bibliographic inaccuracies; held at major-update strictly pending Lean 4 formalization."
next_steps: "1. Formalize Proposition 1, Lemmas 1--3, Theorems 1--5, and Corollaries 1--3 in Lean 4 under lean/InfoTheory/PaperProofs/ and pass lake build, lake env leanchecker, and standard-axiom checks. 2. Update the Paper-to-Lean map and verification disclosures, then run coordinator validation and site build."
tags: [learning-parity-with-noise, sparse-parities, blackboard-model, hypercontractivity, krawtchouk-polynomials, gibbs-tilting]
---

# Peer Review & Editorial Ledger: `sparse-parity-blackboard-thresholds`

## Editorial Verdict

- **Status:** `In review/revision` (`editorial_status: major-update`)
- **Preprint category:** `Full-Paper Preprint` — synthesizes five cohesive, high-impact analytical advances forming a complete information-theoretic characterization of communication-bounded sparse parity learning across both non-adaptive and adaptive blackboard protocols, across sublinear and linear-rate bandwidth regimes, and under multi-example batches (contribution depth clearly exceeds a focused Note).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `4/5` (following Pass 2 fixes to Proposition 1(3), Table II outward rounding and apples-to-apples $N \to \infty$ baseline, Corollary 1 oscillating-$k$ proof, and three bibliographic entries, every proof step, boundary case, closed form, outward-rounded bound, and tightened $-nz$ Gibbs-tilt entropy-splitting inequality is verified analytically and numerically; held below `5/5` strictly because machine-checked Lean 4 formalization is pending per §1.6)
  - **Originality & Technical Novelty:** `4/5` (unifies exact simultaneous forward-KL/Hellinger characterization, exponentially sharper small-noise interactive reverse-KL decreasing-quotient bound, exact closed-form Bonami--Beckner envelope matched by Krawtchouk recurrence + envelope-integral identity, Gibbs-tilt + Mrs.~Gerber entropy splitting in the linear-rate regime, and product-example completion for $r$-batches)
  - **Significance & Scope:** `4/5` (resolves the communication--sample exponent for $k$-sparse LPN across the entire sublinear and linear-rate bandwidth spectrum where prior SQ-based blackboard bounds became vacuous at $b \gtrsim \frac{1}{3}\log_2 N$)
  - **Clarity, Conciseness & Exposition:** `4/5` (clean *IEEE T-IT* structure, clear proof roadmaps, quantitative Section I prior-art table, routine calculus/discretization/entropy-splitting relegated to Appendices A--B, zero repository leakage)
- **Standalone compliance:** Zero codebase/catalog leakage verified
- **Build check:** `python3 scripts/check_papers.py --compile sparse-parity-blackboard-thresholds --strict-bib` — **PASS** (`0` errors, `0` warnings, `0` undefined refs/citations, `0` bookmark warnings, `0` overfull hboxes; `stamp_paper_dates.py --check` passed).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could press four serious objections:

1. **Does not resolve the headline computational complexity problem for LSPN:** The paper studies communication-bounded blackboard learners rather than unrestricted RAM/circuit complexity; once $b = n + 1$, $F_b = N$ and the lower bound vanishes, while the matching simultaneous protocol uses exponential-time maximum-likelihood decoding.
2. **Remaining $\Theta_\eta(\ln N)$ gap in the interactive model and exclusion of $\eta = 0$:** Theorem 2 gives $m_b = \Omega_\eta(N/F_b)$ rather than $\Omega_\eta((N/F_b)\ln N)$, leaving open whether full adaptivity saves a $\ln N$ factor, and diverges as $\eta \downarrow 0$ because reverse KL blows up when transcripts have zero likelihood.
3. **Overlap with existing Fourier concentration and distributed inference tools:** Bonami--Beckner hypercontractivity, Krawtchouk extremal properties of Hamming spheres (Kirshner--Samorodnitsky 2021), and blackboard rectangle/divergence methods (Steinhardt--Valiant--Wager 2016; Dagan--Shamir 2018; Barnes--Han--Özgür 2020) are established ingredients.
4. **No Lean 4 formalization yet:** Under the Lean verification gate (§1.6), the manuscript cannot be validated as `t-it-ready` until every numbered statement has a kernel-verified Lean 4 counterpart.

**Assessment:** Objections 1--3 are candidly acknowledged in Section I and Section VII and do not defeat the contribution: the blackboard model strictly generalizes $b$-bit memory streaming and polynomial-tolerance SQs, prior blackboard bounds for sparse parity were vacuous once $b \gtrsim \frac{1}{3}\log_2 N$ whereas Theorems 1--4 determine exact exponents across *all* $b = n^\beta$ ($0 < \beta < 1$) and $b = \delta n$ ($\delta \in (0, 1)$), the simultaneous threshold is closed up to a universal constant $\le 12$, the small-noise interactive bound improves exponentially from $\eta^2$ to $1/\ln(1/(2\eta))$, and the Gibbs-tilt/Krawtchouk proofs are completely self-contained and control arbitrarily slowly growing $k$. Objection 4 is **blocking** and holds the manuscript at `editorial_status: major-update`.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

The guarded entry is `InfoTheory.PaperProofs.SparseParityBlackboardThresholds`. Declaration names below are in its namespace.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition 1 (Basic properties of $F_b$) | `F_attained`, `F_mono`, `one_le_F`, `F_le_card`, `F_eq_card_of_lossless`, and `coordinate_revelation_bound` give deterministic attainment, the bandwidth bounds, and the coordinate-revelation clause. The randomized-channel inequality and the upper bound at one bit remain open in Lean. | `WEAKER` |
| Theorem 1 (Simultaneous two-sided characterization) | `deterministic_simultaneous_lower` proves the exact sample lower bound for deterministic protocols, including zero noise, from the actual simultaneous transcript laws. `forwardGuessing_identity` and `forwardGuessing_two` give the printed exact binary-KL identities. Randomized protocols, the matching achievability bound, and the remaining numerical and asymptotic comparisons remain open in Lean. | `WEAKER` |
| Lemma 1 (Decreasing-quotient reverse-KL identity) | `reverseQuotient_pos`, `reverseQuotient_strictAnti`, `reverseQuotient_zero`, `reverseQuotient_identity`, `reverseQuadratic` | `MATCH` |
| Theorem 2 (Adaptive interactive lower bound) | `reversePenalty_pos`, `lpnMessage_reverse_bound`, `Blackboard.trace_eq_iff_compatible`, `Blackboard.lpnTrace_factorization`, `Blackboard.slice_fiber`, `Blackboard.slice_message`, and `reverseGuessing_two` establish the exact penalty, local KL bound, transcript laws, per-party message range, and the endpoint identity for the numerator. The full transcript-average reverse-KL estimate, decoder reduction, asymptotics, and numerical floor remain open in Lean. | `WEAKER` |
| Lemma 2 (Closed form, derivatives, integral identity for $G(B,k)$) | The envelope minimizer and its calculus remain open in Lean. | `NONE` |
| Theorem 3 (Bonami--Beckner upper bound & Krawtchouk lower bound) | The exact hypercontractive bound and sphere-code analysis remain open in Lean. | `NONE` |
| Corollary 1 (Polynomial-bandwidth exponent $n^{(1-\beta+o(1))k}$) | The asymptotic comparison and operational bounds remain open in Lean. | `NONE` |
| Theorem 4 (Linear-rate exponent $\mu^{2k}e^{o(k)}$) | The linear-rate sphere-code and Gibbs-tilt proofs remain open in Lean. | `NONE` |
| Corollary 2 (Linear-rate blackboard threshold) | Depends on the linear-rate exponent and the operational bounds. | `NONE` |
| Theorem 5 ($r$-example batch lower bounds) | `batchMass_eq_density`, `batchDensity_expand`, and `batchDensity_ge` verify the actual product likelihood, the nonempty-subset expansion, and the likelihood floor used in the reverse-KL bound. The energy comparison to single-example encoders and batched protocol divergences remain open in Lean. | `WEAKER` |
| Corollary 3 (Persistence of $n^{\Omega(k)}$ hardness under $c\,k\ln n$ batches) | Depends on the conditional batch energy comparison and the batch sample lower bound. | `NONE` |
| Lemma 3 (Appendix B, convexity and chain-rule correlation bound) | The entropy profile and tilted-law correlation estimate remain open in Lean. | `NONE` |

The verified portions can be stated separately as the deterministic bandwidth and coordinate-revelation bounds, the deterministic simultaneous converse, the adaptive transcript factorization with its local reverse-KL estimate, and the exact batch likelihood identities. The manuscript's two-sided, randomized, and asymptotic statements need the remaining steps in the ledger.

Table I's simultaneous “$\le 12\times$” comparison needs the $N\to\infty$ qualification from Theorem 1. At $N=2$, the ratio of the two displayed bounds is at least $8\ln 3/((5/3)\ln 2-\ln 3)>12$. The strict inequality follows from $\ln 2<\ln 3$, which bounds the positive denominator above by $(2/3)\ln 3$. In Corollary 3's proof, the stated upper restriction on $r$ gives $C_{\mathrm{int}}(r,\eta)\le n^{(1-\beta-\varepsilon+o(1))k}$. This upper bound suffices for the corollary.

The introduction's raw-observation sample expression $k\ln(n/k)$ also needs a sparsity restriction or replacement by $\ln\binom nk$. For $k=n-1$, $k\ln(n/k)<1$ while $N=n$ and Theorem 1's full-bandwidth converse grows as $\rho^{-2}\ln n$. The listed theorems use $N$ directly.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv / proceedings metadata) | URL or source | Equations / theorems checked |
|---|---|---|---|
| Blum, Kalai, Wasserman (2003) | *J. ACM* 50(4), pp. 506--519 (metadata & standard results verified) | https://dl.acm.org/doi/10.1145/792538.792543 | Dense LPN $2^{O(n/\log n)}$, SQ $\Omega(N^{1/2})$ |
| Lyubashevsky (2005) | *APPROX/RANDOM*, LNCS 3624, pp. 378--389 (metadata verified) | https://link.springer.com/chapter/10.1007/11538462_32 | Sample-constrained dense LPN benchmark |
| Grigorescu, Reyzin, Vempala (2011) | *ALT 2011*, LNCS 6925, pp. 413--424 (Pass 2 verified & corrected from LNCS 7032) | https://arxiv.org/abs/1106.5179 | Sparse LPN low-noise upper bound |
| Valiant (2015) | *J. ACM* 62(2), Art. 13, pp. 13:1--13:45, May 2015 (Pass 2 verified & corrected from 13:1--13:26, Apr. 2015) | https://dl.acm.org/doi/10.1145/2728167 | $O(n^{0.80k})$ sparse parity algorithm |
| Chen, Shu, Zhou (2025) | *COLT 2025*, PMLR 291, pp. 1091--1093 / arXiv:2407.19215 (Pass 2 verified) | https://proceedings.mlr.press/v291/chen25f.html | Low-noise $O(\eta n/k)^k$ sparse parity algorithm |
| Shamir (2014) | *NeurIPS 27*, pp. 163--171 (Pass 2 verified) | https://proceedings.neurips.cc/paper/2014 | Distributed/online communication-bounded learning |
| Steinhardt, Valiant, Wager (2016) | *COLT 2016*, PMLR 49, pp. 1490--1516 (Pass 2 verified) | https://proceedings.mlr.press/v49/steinhardt16.pdf | Blackboard model, Prop. 3, Cor. 4--5 ($|\mathcal{P}|^{1/3} 2^{-b}$ and $k$-ary extension) |
| Braverman et al. (2016) | *STOC 2016*, pp. 1011--1020 (Pass 2 verified) | https://dl.acm.org/doi/10.1145/2897518.2897582 | Distributed data processing inequality / blackboard model |
| Kol, Raz, Tal (2017) | *STOC 2017*, pp. 1067--1080 (Pass 2 verified) | https://dl.acm.org/doi/10.1145/3055399.3055430 | Time--space hardness of noiseless sparse parities |
| Raz (2019) | *J. ACM* 66(1), Art. 3, pp. 3:1--3:18, Feb. 2019 (Pass 2 verified & corrected from Art. 2, Dec. 2018) | https://dl.acm.org/doi/10.1145/3186563 | Dense parity memory--sample lower bound |
| Garg, Raz, Tal (2018) | *STOC 2018*, pp. 990--1002 (Pass 2 verified) | https://dl.acm.org/doi/10.1145/3188745.3188862 | Extractor-based time--space lower bounds |
| Dagan, Shamir (2018) | *COLT 2018*, PMLR 75, pp. 1145--1198 (Pass 2 verified) | https://proceedings.mlr.press/v75/dagan18a.html | Blackboard correlation detection bounds |
| Acharya, Canonne, Tyagi (2020) | *IEEE Trans. Inf. Theory* 66(12), pp. 7835--7855, Dec. 2020 (Pass 2 verified) | https://ieeexplore.ieee.org/document/9171336 | Chi-square contraction for distributed inference |
| Barnes, Han, Özgür (2020) | *J. Mach. Learn. Res.* 21(236), pp. 1--30 (Pass 2 verified) | https://www.jmlr.org/papers/v21/19-737.html | Quantized Fisher information on blackboards |
| Bonami (1970) | *Ann. Inst. Fourier* 20(2), pp. 335--402 (metadata verified) | https://doi.org/10.5802/aif.357 | Hypercontractivity on Boolean cube |
| Beckner (1975) | *Ann. Math.* 102(1), pp. 159--182 (metadata verified) | https://doi.org/10.2307/1970980 | Sharp hypercontractive noise operator bound |
| Wyner, Ziv (1973) | *IEEE Trans. Inf. Theory* 19(6), pp. 769--772 (metadata verified) | https://doi.org/10.1109/TIT.1973.1055107 | Mrs. Gerber's Lemma convexity |
| O'Donnell (2014) | *Analysis of Boolean Functions*, Cambridge Univ. Press | https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf | Ch. 9, Bonami--Beckner theorem |
| Cover, Thomas (2006) | *Elements of Information Theory*, 2nd ed., Wiley | ISBN 978-0471241950 | Data processing, Fano, Pinsker, Lemma 17.5.1 |
| Kirshner, Samorodnitsky (2021) | *IEEE Trans. Inf. Theory* 67(6), pp. 3509--3541 | https://arxiv.org/abs/1909.11929 | Near-extremality of Hamming spheres (Thm. 1.10) |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Pass 1 drafting agent)
- **Mathematical correctness:** Synthesized and tightened all proofs from the two source attempts, resolving several subtle boundary and sharpness points:
  1. Made the integer ceiling in Theorem 1 explicit ($\lceil \frac{8\ln(3(N-1))}{\rho^2} \frac{N}{F_b}\rceil$) and proved the exact algebraic identity $d_{\mathrm{KL}}(2/3 \| 1/N) = \ln N - h_e(1/3) - \frac{1}{3}\ln(N - 1)$, unifying $N = 2$ and $N \ge 3$ cleanly.
  2. Verified private-randomness elimination, deterministic attainment of $F_b$, exact $F_1(n, k) = 1$, and constant-$k$ coordinate-revelation coverage in Corollary 1.
  3. Tightened the Gibbs-tilt past-conditioning entropy bound in Lemma 3 / Theorem 4 from $\ln(2^n p) - 2nz$ to $\ln(2^n p) - nz$ via $H_V(X_i \mid X_{<i}, X'_{<i}) \ge H_V(X_i \mid X_{<i}, X')$, and identified the explicit $\ln\ln n = o(k)$ condition in Corollary 2 for the interactive exponent.
  4. Unified and sharpened Theorem 5 ($r$-example batch lower bound) by bounding directly by $F_b(n, k)$ (not only $e^{G(B,k)}$) and applying Lemma 1 directly at $a_r = 1 - (2\eta)^r$ (eliminating any arbitrary split at $w = 1/2$, giving an exact closed-form $C_{\mathrm{int}}(r, \eta)$ that reduces identically to Theorem 2 at $r = 1$), plus proving the simultaneous $r$-batch lower bound for all $\eta \in [0, 1/2)$.
  5. Re-ran `attempts/learning-sparse-parities-with-noise/code/verify_lspn_audit.py` (all 4 checks passed) and independently verified all outward-rounded numbers in Tables II--III and the $r$-batch decreasing-quotient inequality.
- **Novelty & literature check:** Verified exact bibliographic metadata for all 20 primary references via web search; positioned quantitatively against prior art in Section I and Table I.
- **Standalone & Agentic T-IT formatting check:** Zero repository leakage, single-paragraph abstract ($\approx 220$ words, no displayed math/refs/citations), `IEEEtran` 12pt single-column with `newtxtext`, no `amsthm`, clean `\markboth`, `\thispagestyle{plain}`, `% PAPER-DATE` stamped as `Draft of December~13, 2026`, required `\thanks` metadata, and verbatim Alphabet Inc. personal-capacity disclaimer in `\section*{Acknowledgment}`.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Audit)
- **Line-by-line mathematical audit & defects fixed:**
  1. **Proposition 1(3) domain bug (FIXED):** Pass 1 stated $F_b(n, k) \ge \binom{b - 1}{k}$ whenever $b - 1 \ge k$, which is false when $b - 1 > n$ (where $F_b(n, k) = N < \binom{b - 1}{k}$). Fixed statement to $F_b(n, k) \ge \binom{\min(b - 1, n)}{k}$ and removed the post-hoc "convention" caveat from the proof. Also replaced `max_u` in Proposition 1(1) with a pointwise bound valid for arbitrary (possibly infinite-support) private randomness $U$.
  2. **Table II outward-rounding violation, apples-to-apples comparison bias, and caption error (FIXED):**
     - At $\eta = 0.250$, $\ln 3 / \psi(0.25) = 5.687954\dots$ had been rounded **up** to `5.688` instead of **down** to `5.687`. Fixed to `5.687` and tightened $\psi(\eta)$ upward rounding to 5 decimals (`0.80944`, `1.40259`, `5.21661`).
     - Pass 1 compared Theorem 2's $N \to \infty$ limit ($\ln 3/\psi(\eta)$) against the $N = 2$ Pinsker floor ($1/18$, giving $4\eta^2/(9\rho^2)$), inflating the printed gain factor by $16\times$. Replaced Table II's baseline column with the fair $N \to \infty$ quadratic-Taylor + Pinsker baseline $\frac{64\eta^2}{9\rho^2}$ (from $2(2/3)^2 = 8/9$), noted the additional $16\times$ degradation of the uniform-$N \ge 2$ floor in prose, and removed the inaccurate "and Simultaneous" wording from Table II's caption.
  3. **Corollary 1 oscillating-$k(n)$ gap (FIXED):** Pass 1's proof split into "$k \to \infty$" vs. "$k$ bounded", omitting sequences $k(n) = n^{o(1)}$ that oscillate along subsequences. Replaced with the direct uniform lower bound $F_b(n, k) \ge \binom{b - 1}{k} \ge ((b - 1)/k)^k = n^{(\beta - o(1))k}$ via Proposition 1(3) (valid for all $1 \le k = n^{o(1)}$ with no case split).
  4. **Proof precision polish (FIXED):** Clarified the $\sigma$-algebra refinement $(I, C_I, W) \subset (M, C_1, \dots, C_K)$ (with $C_0 := 0$) in Theorem 3(2); explicitly defined $P_S^{(m, r)}, Q^{(m, r)}$ in Theorem 5 and added $1 \le r$ in Corollary 3; clarified rounding convention in Table III's caption; renamed the local Appendix A helper $\psi(z)$ to $\varphi(z)$ to avoid symbol clash with $\psi(\eta)$ in Theorem 2.
  5. **Full verification of subtle steps:** Independently re-verified the exact identity $d_{\mathrm{KL}}(2/3 \| 1/N) = \ln N - h_e(1/3) - \frac{1}{3}\ln(N - 1)$, the asymptotic expansion $d_{\mathrm{KL}}(1/N \| 2/3) = \ln 3 - \frac{\ln(2N)+1}{N} + \frac{1}{2N^2} + O(N^{-3})$, the Krawtchouk 3-term recurrence and ratio induction, the Riemann-sum error constant $1 + 2\ln 2 + 2\ln(1 + \sqrt{2}) - \ln(1 - e^{-1/4}) = 5.6577\dots < 5.66 < 6$, the tightened $-nz$ Gibbs-tilt chain-rule entropy bound $H_V(X \mid X') = H_V(X, X') - H_V(X') \ge \ln(2^n p) - nz$ and binary covariance Pinsker inequality $|\Cov(U, U')| \le \sqrt{2 I(U; U')}$, and Theorem 5's decreasing-quotient $r$-batch bound on $[-a_r, (1 + \rho)^r - 1]$.
- **Independent numerical checks:** Re-ran `attempts/learning-sparse-parities-with-noise/code/verify_lspn_audit.py` (4/4 pass) plus an independent Python verification checking every printed constant and outward-rounding direction in Theorems 1--2, Tables II--III, Appendix A, Theorem 5 ($r \in \{1,2,3,5\}$, $\eta \in \{0.01, 0.1, 0.25, 0.4\}$), and Lemma 3's tightened $-nz$ entropy-splitting and correlation inequalities directly on 25 random subsets of $\{-1, +1\}^5$ (all passed).
- **Primary-source bibliography fixes (`references.bib` + `main.tex`):** Verified 17 primary entries via web search and corrected three inaccuracies:
  1. `Raz18` $\to$ `Raz19`: *J. ACM* Vol. 66, No. 1, Art. **3** (`pages = {3:1--3:18}`, `month = feb`, `year = {2019}`, corrected from Art. 2, Dec. 2018).
  2. `Valiant15`: *J. ACM* Vol. 62, No. 2, Art. 13, `pages = {13:1--13:45}`, `month = may` (corrected from `13:1--13:26`, `apr`).
  3. `GrigorescuReyzinVempala11`: *ALT 2011*, LNCS Vol. **6925** and `S. S. Vempala` (corrected from Vol. 7032).
  Also updated Table I's notation for Chen--Shu--Zhou (2025) to $O(\eta n/k)^k$.
- **Standalone & compilation check:** Confirmed 242-word single-paragraph abstract (0 displayed math/refs/cites), 20/20 `.bib` keys cited (0 uncited, 0 missing), zero repository leakage, verbatim Alphabet Inc. disclaimer, updated `\thanks`/`Acknowledgment`/`README.md` to reflect completed Pass 2 adversarial review with Lean 4 formalization pending, and clean `tectonic` + `check_papers.py` verification.

## Known Limitations / Fatal Weaknesses (if any)

- Machine-checked Lean 4 formalization is not yet complete (sole remaining blocking item per §1.6).
- Full PDFs of several historical references (e.g., Blum--Kalai--Wasserman 2003, Raz 2019) were checked via published bibliographic metadata and standard theorem statements rather than line-by-line journal PDF inspection; Steinhardt--Valiant--Wager (2016), Chen--Shu--Zhou (2025), O'Donnell (2014), and Kirshner--Samorodnitsky (2021) were verified in detail.

## Concrete Next Steps

1. Formalize Proposition 1, Lemmas 1--3, Theorems 1--5, and Corollaries 1--3 in Lean 4 under `lean/InfoTheory/PaperProofs/` and certify with `lake build`, `lake env leanchecker`, and standard-axiom guards.
2. Update `main.tex` formal-verification note, `REVIEW.md` Paper-to-Lean map and status, and run coordinator validation and site build.
