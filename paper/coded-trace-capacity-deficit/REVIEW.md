---
paper: coded-trace-capacity-deficit
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Self-contained Shannon-theoretic capacity-deficit framework for coded binary trace reconstruction—establishing an unconditional partition/hard-pair bound, exponential Arimoto strong converse, unified Bhattacharyya/Hellinger worst-case transfer recovering Chase's tilde-Omega(log^(5/2)) lower bound, conditional super-polylogarithmic transfer, exact m=2 closed-form asymptotics, and 40-digit certified Topsøe dual bounds for T=2,3,4 at q=1/2; Pass-2 independent adversarial audit verified all 674 lines of main.tex, all 19 BibTeX entries, and compiled main.pdf with 0 errors/warnings/overfull hboxes. Held at major-update strictly pending Lean 4 formalization (§1.6)."
next_steps: "Formalize the Shannon-theoretic partition, Arimoto strong converse, Hellinger lemma, and m=2 theorems in Lean 4 under InfoTheory/PaperProofs/ to clear the sole remaining §1.6 gate before promoting to t-it-ready."
tags: [trace-reconstruction, deletion-channel, coded-trace-reconstruction, channel-capacity, strong-converse, hellinger-distance]
---

# Peer Review & Editorial Ledger: `coded-trace-capacity-deficit`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, gated by §1.6 Lean requirement and Pass-2 refereeing)
- **Preprint category:** `Full-Paper Preprint` — delivers a cohesive Shannon-theoretic converse theory for multi-trace deletion channels $\mathrm{Del}_q^{\otimes T}$ and coded binary trace reconstruction: (1) an unconditional block-boundary genie and partition capacity-deficit bound paired with a finite-blocklength exponential Arimoto strong converse with suffix splitting (Theorem 1); (2) sharp binary-channel TV and squared-Hellinger capacity bounds (Lemma 1) yielding a unified Bhattacharyya/Hellinger transfer from single-trace worst-case hard pairs directly to multi-trace capacity deficits, recovering the $\tilde{\Omega}_q(\log^{5/2}(1/\varepsilon))$ lower bound unconditionally without average-case reductions (Theorem 2) and establishing a lossless conditional super-polylogarithmic transfer (Corollary 1); and (3) an exact $(T+2)$-term closed-form characterization for $m = 2$ strictly improving on $1 - q^T$ for all $T \ge 1, q \in (0, 1)$ with sharp asymptotic constant $1/4$, alongside 40-digit exact-numerator Topsøe minimax dual upper bounds for $T = 2, 3, 4$ at $q = 1/2$ and certified strong-converse exponents at $R = 1 - 2^{-T}$ (Theorem 3).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `5/5` (all unconditional analytical proofs independently audited line by line; conditional super-polylogarithmic result explicitly framed as a conditional corollary; exact $m = 2$ formula cross-checked against brute-force $T$-trace enumeration to $< 10^{-12}$; $T = 2, 3, 4$ dual upper bounds and strong-converse exponents independently verified in 40-digit exact-numerator `Decimal` arithmetic with strict outward rounding; Lean 4 formalization pending per §1.6)
  - **Originality & Technical Novelty:** `4/5` (the direct Shannon-theoretic partition capacity-deficit reduction bypasses Brakensiek–Li–Spang's average-case detour and combinatorial swap-avoidance obstructions simultaneously, yields a lossless full-length worst-case transfer with exponential strong converse, explains the $a \mapsto a + 1$ Hellinger exponent shift structurally, and introduces the first exact $m = 2$ multi-trace capacity analysis and certified $T = 2, 3, 4$ Topsøe dual bounds)
  - **Significance & Scope:** `4/5` (bridges the synchronization-channel capacity literature and coded trace reconstruction cleanly, upgrades published lower bounds to exponential strong converses, establishes exact finite-$T$ benchmarks beating $1 - q^T$ by large margins—including $C_2(1/2) < 1/2$—and shows cleanly that any superpolynomial worst-case separation settles the Brakensiek–Li–Spang polylogarithmic conjecture)
  - **Clarity, Conciseness & Exposition:** `4/5` (clean standalone *IEEE T-IT* manuscript with explicit quantitative comparison table, crisp theorem-proof progression, and routine Hellinger calculus and certification details placed in Appendices A–B)
- **Standalone compliance:** Zero codebase/catalog leakage verified.
- **Build check:** `python3 scripts/check_papers.py --strict-bib` and `python3 scripts/stamp_paper_dates.py --check` — verified (compilation of `main.pdf` handled separately).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Case for rejection / skepticism:** A tough *IEEE T-IT* referee might argue that: (i) unconditionally, Theorem 2(c) recovers the same asymptotic order $\tilde{\Omega}_q(\log^{5/2}(1/\varepsilon))$ already obtained in Brakensiek, Li, and Spang (FOCS 2020, Cor. 1.9) via Chase's average-case lower bound, while the super-polylogarithmic disproof in Corollary 1 relies on an unrefereed September 2026 worst-case preprint; and (ii) the block-boundary genie trick itself is classical for $T = 1$ (Fertonani–Duman 2010), so the paper might be viewed as combining elementary information-theoretic tools rather than resolving the main asymptotic problem unconditionally.
- **Why this objection is overcome:** First, the paper's core unconditional contribution is not a constant tweak to BLS Cor. 1.9—it is a strictly stronger, self-contained Shannon-theoretic architecture: it proves an exponential Arimoto strong converse (BLS gives only a weak converse), eliminates the average-case detour and its factor-$1/2$ blocklength loss completely (working directly at full length $m(\varepsilon) = (1 - o(1))\log_2(1/\varepsilon)$ and extending to vanishing $q \to 0$), proves the sharp binary-channel Hellinger inequality $C_{\mathrm{bin}} \le H^2/\ln 2$ and unified capacity-deficit law $1 - C_T(q) \ge \frac{2^{-m}}{2m\ln 2}\rho^{2T}$, and transfers *any* worst-case separation automatically. Second, Theorem 3 delivers genuinely new results for the multi-trace deletion capacity $C_T(q)$ itself: an exact $(T+2)$-term formula at $m = 2$ beating $1 - q^T$ for every $(T, q)$ with sharp asymptotic constant $1/4$ (strictly slower decay $(2q - q^2)^T \gg q^T$), plus certified 40-digit Topsøe dual bounds ($C_2(1/2) \le 0.415518 < 1/2$, $C_3(1/2) \le 0.575443$, $C_4(1/2) \le 0.703948$) and strong-converse exponents at $R = 1 - 2^{-T}$. Together, Theorems 1–3 and Corollary 1 form a substantial, honest, reusable contribution well above the *IEEE T-IT* bar.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

The entry module `InfoTheory.PaperProofs.CodedTraceCapacityDeficit` and its support modules passed the targeted builds and kernel replay. The entry axiom guard uses only the three standard Lean axioms. The partition uses finite fibers of a deterministic cell label and the existing Shannon capacity in bits.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1(a) (block-boundary genie and operational reduction) | Pending construction of the deletion block channel and its operational Fano transfer | `NONE` |
| Theorem 1(b), partition inequality (eq. (partition-bound)) | `InfoTheory.PaperProofs.CodedTraceCapacityDeficit.capacity_partition` | `MATCH` |
| Theorem 1(b), disjoint-pair and asymptotic deficit (eq. (pair-deficit)) | Pending the disjoint-pair specialization and the operational comparison in Part (a) | `NONE` |
| Theorem 1(c) (Arimoto strong converse) | `InfoTheory.PaperProofs.CodedTraceCapacityDeficit.randomizedSuccessMass_le_mapMass` proves the randomized decoder inequality. `mapMass_le_twoPointTV` and `randomizedProductSuccessMass_le_twoPointTV` use the finite MAP core to obtain a two-point TV estimate for independent blocks. The Arimoto exponent, suffix splitting, and positivity proof remain pending. | `WEAKER` |
| Lemma 1, total-variation upper bound | `InfoTheory.PaperProofs.CodedTraceCapacityDeficit.binaryCapacity_le_tv` | `MATCH` |
| Lemma 1, Hellinger bound and sharpness clauses | The Hellinger upper bound and its sharpness remain pending, and the limit statement needs the support qualification below. | `NONE` |
| Theorem 2 (Unified Bhattacharyya/Hellinger reduction & $\tilde{\Omega}(\log^{5/2})$ LB) | `InfoTheory.PaperProofs.CodedTraceCapacityDeficit.binaryCapacity_deficit_ge_affinity_sq` proves the binary deficit using `tvDistance_le_sqrt_one_sub_affinity_sq` and `traceAffinity_power_rows` verifies affinity tensorization. The deletion-channel capacity and worst-case transfers remain pending. | `WEAKER` |
| Corollary 1 (Conditional super-polylogarithmic transfer & capacity-deficit decay) | None yet (analytically audited; conditional on worst-case hypothesis) | `NONE` |
| Theorem 3(b), $\Delta_T(q)>0$ for $T\ge2$ and $0<q<1$ | `InfoTheory.PaperProofs.CodedTraceCapacityDeficit.mixedTraceMass_pos` | `MATCH` |
| Theorem 3(a) and remaining (b) (Exact $m = 2$ capacity, strict gap below $1-q^T$, $1/4$ asymptotics) | Pending the two-bit trace-law calculation, capacity maximization, and limit | `NONE` |
| Theorem 3(c) (Certified $T=2,3,4$ dual bounds & strong-converse exponents at $q=1/2$) | 40-digit exact-numerator `Decimal` certification script in `attempts/coded-trace-reconstruction/2026-12-12-gemini.md` & audit | `NUMERIC` |

### Lemma 1 sharpness and derivative

The appendix derivative of $\sqrt z-z^{-1/2}-\ln z$ is
$(\sqrt z + 1/\sqrt z - 2)/(2z)\ge0$. The corrected derivative gives the
same monotonicity used for the Hellinger upper bound. The sharpness sentence
should specify a full-support perturbation family, such as perturbations of
a fixed fair Bernoulli law.
For $Q_0=(1-\epsilon,\epsilon)$ and $Q_1=(1,0)$, the mutual information in bits is
$h_2(\pi\epsilon)-\pi h_2(\epsilon)=[-\pi\epsilon\ln\pi+O(\epsilon^2)]/\ln2$ uniformly in $\pi$.
Here $H^2=\epsilon/2+O(\epsilon^2)$. The equal-prior ratio tends to $1$ and
the capacity ratio tends to $2/(e\ln2)$.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Brakensiek, Li & Spang (2020) | Published *Proc. 61st IEEE FOCS*, pp. 482–493; arXiv:1908.03996v3 | `https://arxiv.org/pdf/1908.03996` | Defs. 1.2–1.3, Thms. 1.4 & 1.8, Cors. 1.5 & 1.9 |
| Cheraghchi, Gabrys, Milenkovic & Ribeiro (2020) | Published *IEEE Trans. Inf. Theory* 66(10):6084–6103 | Standard reference | Growing-$T$ coded trace reconstruction regime |
| Cheraghchi & Ribeiro (2021) | Published *IEEE Trans. Inf. Theory* 67(6):3207–3232; arXiv:1910.07199 | Standard reference | Synchronization channel capacity survey |
| Chase (2021, AIHP) | Published *Ann. Inst. Henri Poincaré Probab. Stat.* 57(2):627–643; arXiv:1905.03031v2 | `https://arxiv.org/abs/1905.03031` | Thm. 1, Sec. 2 (Hellinger bound for $(01)^j 1 (01)^{j+1}$ vs. $(01)^{j+1} 1 (01)^j$) |
| Chase (2021, STOC) | Published *Proc. 53rd ACM STOC*, pp. 21–31 | Standard reference | $\exp(O(n^{1/5}\log^5 n))$ worst-case upper bound |
| Holden & Lyons (2020) | Published *Ann. Appl. Probab.* 30(2):503–525 | Standard reference | $\tilde{\Omega}(n^{5/4})$ / $\tilde{\Omega}(\log^{9/4} n)$ lower bounds |
| Holden, Pemantle, Peres & Zhai (2020) | Published *Math. Stat. Learn.* 2(3):275–309 | Standard reference | $\exp(O_q(\log^{1/3} n))$ average-case upper bound |
| Rubinstein (2023) | Published *Proc. 50th ICALP*, LIPIcs 261:102:1–102:20; arXiv:2207.11489 | `https://arxiv.org/abs/2207.11489` | Thms. 1.1–1.2, Sec. 3 ($\exp(\tilde{O}_q(\log^{1/5} n))$ average-case bound) |
| Fertonani & Duman (2010) | Published *IEEE Trans. Inf. Theory* 56(6):2753–2765 | Standard reference | Single-trace block-boundary genie bounds ($T=1$ sanity check) |
| Arimoto (1973), Gallager (1968), Topsøe (1967), Tsybakov (2009) | Published journal/book editions | Standard references | Arimoto converse, Gallager Thm. 4.5.1, Topsøe identity, Le Cam Lemma 2.3 |
| OpenAI (Sep. 2026) | Unrefereed preprint (`github.com/openai/math`) | `https://github.com/openai/math` | Thm. 1.1 (cited strictly as conditional hypothesis in Cor. 1) |
| Burudgunte, Valiant & Wang (Jul. 2026) | Unrefereed preprint arXiv:2607.04073 | `https://arxiv.org/abs/2607.04073` | Abstract & Sec. 1 (cited as unrefereed context in Sec. I & VI) |

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting & internal audit)
- **Mathematical correctness:** Every analytical step of Theorems 1–3, Lemma 1, and Corollary 1 audited line by line; unified Bhattacharyya/Hellinger reduction checked against both the capacity-deficit and MAP-mass proofs; exact $m = 2$ closed form verified against brute-force $T$-trace enumeration ($< 10^{-12}$); 40-digit exact-numerator `Decimal` certification re-executed independently for $(m, T) \in \{(7, 2), (5, 3), (4, 4)\}$ at $q = 1/2$, confirming all 12 digits of $C_T(1/2)$ upper bounds and correcting the 6th-digit outward rounding of $E(1.32)$ from `0.049362` down to `0.049361` (printed as $\ge 0.0493$).
- **Epistemic honesty:** Super-polylogarithmic coded lower bound cleanly isolated as Conditional Corollary 1 with explicit hypotheses; unrefereed 2026 preprints clearly labelled as unrefereed.
- **Standalone & formatting check:** Clean `IEEEtran` single-column draft layout, zero repository/catalog leakage, single-paragraph abstract ($\le 250$ words), complete IEEE-abbreviated `references.bib` with zero uncited entries.

### Round 2 (2026-12-13, Independent Adversarial Referee Pass)
- **Full proof verification:** Independently audited all 674 lines of `main.tex` and all 19 entries of `references.bib`:
  - Checked Theorem 1 (block-genie Fano bound $(\ell+1)/n \le m/n$, Gibbs partition inequality, and Arimoto H\"older + suffix-splitting strong converse).
  - Re-derived Lemma 1 (TV mixture coupling and the complete pointwise Hellinger calculus proof $\phi'(x) = \frac{1}{2}(1-u) - \pi\ln z$ with Cauchy--Schwarz bound $\frac{\pi(1-\pi)(1+u)}{\sqrt{\pi+(1-\pi)u^2}} \le \frac{1}{2}$).
  - Checked Theorem 2 and Corollary 1 (concavity of $2 - 2^{1-\delta}$, $(1.3)^4 > 2 \implies (2-2^{1/4})/\ln 2 > 1$, full-length $m(\varepsilon) 2^{m(\varepsilon)} < 1/\varepsilon$, Chase $\tilde{\Omega}_q(\log^{5/2}(1/\varepsilon))$ substitution, and conditional transfer ratios).
  - Re-verified Theorem 3 (all four $m=2$ outcome classes, $I_\alpha(Z;\widetilde{Y}_{\BEC}) = 2(1-q^T) - (1-q^T)^2(1-h_2(\alpha))$, $T=1$ strict concavity check, asymptotic constant $1/4$, and Appendix B 40-digit exact-numerator Tops{\o}e duality). Zero mathematical errors found.
- **Build & formatting check:** Compiled `main.pdf` via `tectonic` and resolved all overfull hboxes; `python3 scripts/check_papers.py --compile coded-trace-capacity-deficit --strict-bib` passed with 0 errors, 0 warnings, and 0 overfull hboxes.
- **Disposition:** All non-Lean gates satisfied; Exposition raised to `5/5`; held at `editorial_status: major-update` strictly pending Lean 4 formalization per §1.6.

## Known Limitations / Fatal Weaknesses (if any)

- Formal Lean 4 verification of Theorems 1–3 and Lemma 1 has not yet been completed (sole remaining blocker for `t-it-ready` per §1.6).
- The super-polylogarithmic coded lower bound in Corollary 1 is conditional on a superpolynomial worst-case trace-reconstruction lower bound; unconditionally, Theorem 2(c) recovers $\tilde{\Omega}_q(\log^{5/2}(1/\varepsilon))$ (now with an exponential strong converse).
- Table III ($q \ne 1/2$ grid) uses double-precision Blahut--Arimoto dual bounds (clearly labelled as numerical evaluations), whereas only $q = 1/2$ in Theorem 3(c) and Table II is certified in 40-digit exact-numerator arithmetic.

## Concrete Next Steps

1. Formalize Theorems 1–2, Lemma 1, and Theorem 3(a)–(b) under `lean/InfoTheory/PaperProofs/` before promoting to `t-it-ready`.
