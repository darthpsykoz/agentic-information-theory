---
paper: two-way-lossy-computability-rounds
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: source-coding
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Round-2 fresh-context adversarial audit verified all proofs, constants, certified rational/interval bounds, citations, and formatting after closing two proof/complexity gaps (Theorem 2/3(a) A_0-dependence and Theorem 5 dual-grid rectangle/scale invariance); held at major-update strictly by the §1.6 Lean 4 formalization gate for the analytical theorems."
next_steps: "1) Formalize the analytical core (Propositions 1-2, Lemmas 1-2, Theorems 1-5, Corollary 1) in Lean 4 under InfoTheory/PaperProofs/ (and/or InfoTheory/Solutions/ for computability) passing lake build, leanchecker, and standard-axiom checks; 2) run final Lean-to-paper matching audit and coordinator replay before promoting to t-it-ready."
tags: [source-coding, rate-distortion, interactive-communication, two-way-source-coding, computability, convergence-rates, interval-arithmetic]
---

# Peer Review & Editorial Ledger: `two-way-lossy-computability-rounds`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — passed Round 2 fresh-context adversarial audit on mathematical rigor, certified numerics, literature integrity, and standalone formatting; held at `major-update` strictly by the §1.6 Lean 4 formal verification gate for the analytical theorems).
- **Preprint category:** `Full-Paper Preprint`. Contribution-depth justification: the manuscript unifies three substantive advances on a central 40-year-old network information theory problem (Kaspi 1985; El Gamal & Kim 2010/2011; Ma & Ishwar 2010/2013): (i) a general $L^1$-defect mollification stability theorem yielding the first explicit, distribution-free $q$-round convergence rates for Ma–Ishwar's alternating concave-envelope iteration and operational two-way lossy sum-rate, (ii) algorithmic computability and an explicit fixed-alphabet polynomial-time Bernstein LP algorithm covering zero-distortion faces and boundary zeros, and (iii) a rigorously outward-rounded certified $q = 3$ vs.\ $q = 2$ separation resolving Kaspi's / Ma–Ishwar's multi-message question for bounded single-letter lossy reproduction.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 2 independent fresh-context adversarial referee):**
  - **Correctness & Rigor:** `4/5` (Every theorem, proposition, lemma, corollary, constant, edge case, and line of `certify_three_vs_two.py` was audited independently from scratch. Two genuine analytical gaps caught in Round 2—non-monotonicity of $\mathcal{E}(Q; k, \ell, A_0)$ in $A_0$ for large $Q$ affecting Theorem 3(a), and exponential dual-grid blow-up / non-scale-invariant $1/D_+$ in Theorem 5—were fixed completely, along with edge cases, notation collisions, and BibTeX/citation precisions. Theorem 6's exact rational and outward-rounded IEEE-754 interval proof was independently re-run and verified sound. Held at `4/5`—below the `5/5` validation threshold—strictly because Propositions 1–2, Lemmas 1–2, Theorems 1–5, and Corollary 1 do not yet have kernel-verified Lean 4 proofs per §1.6.)
  - **Originality & Technical Novelty:** `5/5` (Genuine new $L^1$-defect mollification stability theorem for separately concave envelopes, first explicit distribution-free $q$-round convergence rates, explicit fixed-alphabet polynomial-time Bernstein LP for unrestricted-round sum-rate, and first certified $q = 3$ vs.\ $q = 2$ separation for bounded single-letter lossy reproduction.)
  - **Significance & Scope:** `4/5` (Substantively advances three longstanding open questions on Kaspi's two-way lossy source coding model across arbitrary finite alphabets, zero source masses, off-diagonal zero distortions, and zero-distortion faces; candidly documents remaining limitations in Section I-A and Section VI.)
  - **Clarity, Conciseness & Exposition:** `4/5` (Unified homogeneous likelihood-simplex presentation, clear quantitative positioning Table I, routine Bernstein derivative and interval-arithmetic details relegated to Appendices A–B, Round-2 notation cleanup eliminating `d_1, d_2` and `M_1, M_2, M_3` collisions, zero repository leakage, 0 compile errors/warnings/overfull hboxes.)
- **Standalone compliance:** `Zero codebase/catalog leakage verified` (`check_papers.py --compile two-way-lossy-computability-rounds --strict-bib`).
- **Build check:** `python3 scripts/check_papers.py --compile two-way-lossy-computability-rounds --strict-bib` and `python3 scripts/stamp_paper_dates.py --check` verified with 0 errors, 0 warnings, and 0 overfull hboxes for `two-way-lossy-computability-rounds`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could raise five serious objections against accepting this manuscript as a Full Paper:

1. **Missing Lean 4 verification for the analytical core (blocking under §1.6):** Theorem 6 is machine-certified (`NUMERIC` via exact rational and outward-rounded IEEE-754 interval arithmetic in `certify_three_vs_two.py`). The analytical results still lack complete Lean proofs. The ledger records the individual clauses already verified. Indeed, the fact that Round 2 caught two subtle analytical gaps (non-monotonicity of $\mathcal{E}$ in $A_0$ and the large-$D_1$ dual-grid blow-up in Theorem 5) underscores why the §1.6 Lean gate is essential before promoting the manuscript to `t-it-ready`.
2. **Potentially loose, dimension-dependent convergence exponent in Theorem 3:** The upper bound $\tilde{O}(q^{-1/(k+\ell+1)})$ ($\tilde{O}(q^{-1/5})$ for binary sources, $\tilde{O}(q^{-1/13})$ on the zero face) degrades rapidly with alphabet sizes $k + \ell$ and carries large factorial/geometric constants $\kappa(k, \ell)$, whereas zero-error Boolean AND decays as $\Theta(1/q^2)$ independently of alphabet size. Without a matching lower bound, a referee could argue that $q^{-1/(k+\ell+1)}$ is an artifact of Euclidean $L^1$ mollification rather than the true information-theoretic rate.
3. **No polynomial-time protocol extraction and restricted to sum-rate:** Theorem 5 computes only the scalar *value* $R_{\mathrm{sum}}^*(D)$ in polynomial time for fixed $(k, \ell)$, while extracting an explicit near-optimal protocol via Corollary 1 still takes time exponential in $Q(\varepsilon)$. Moreover, the entire likelihood-simplex telescoping framework covers only the symmetric sum-rate $R_1 + R_2$, not asymmetric weighted objectives $\mu_1 R_1 + \mu_2 R_2$ ($\mu_1 \neq \mu_2$) or the full rate region $(R_1, R_2)$.
4. **Restricted distortion-alphabet model:** The manuscript assumes $\hat{\mathcal{X}} = \mathcal{X}$, $\hat{\mathcal{Y}} = \mathcal{Y}$ with zero diagonals $d_1(x, x) = d_2(y, y) = 0$ (guaranteeing two-round full reveal achieves $(C_P, 0, 0)$), which is a standard but slightly narrower setting than completely arbitrary reconstruction alphabets $\hat{\mathcal{X}}, \hat{\mathcal{Y}}$ with possibly positive minimum distortions.
5. **Computer-assisted separation only at $q = 3$ vs.\ $q = 2$:** Theorem 6 proves strict improvement from $2$ to $3$ messages on one binary Hamming instance, leaving open whether $R_{\mathrm{sum}}^{(q)} > R_{\mathrm{sum}}^*$ can hold for *every* finite $q$ under bounded single-letter lossy reproduction.

**Assessment:** Objection 1 is **hard-blocking** under §1.6 and keeps `editorial_status: major-update`. Objections 2–5 are real scope limitations that are candidly framed in Sections I-A, II-A, and VI; once Lean 4 formalization closes Objection 1, the manuscript easily meets the Full-Paper bar because no convergence rate of *any* order, no computability or fixed-alphabet polynomial-time algorithm for general bounded-loss two-way coding, and no $q = 3$ vs.\ $q = 2$ separation for bounded single-letter lossy reproduction were previously known.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Lean entry module is `InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds`.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Kaspi fixed-$q$ characterization & Eq. (3) | Kaspi (1985); El Gamal & Kim (2010, Sec. 21.3; 2011); Ma & Ishwar (2013) | `CITED` |
| Proposition 1 (Exact convex duality) | The convex-geometric step is formalized. The operational identification and convexity of the stochastic protocol costs remain open in Lean. | `WEAKER` |
| Proposition 1, closed upward region and nonnegative-penalty duality | `rateSection_eq_protocol_dual` proves the separation formula at all nonnegative thresholds, including zero distortion, on the closed upward region of convex protocol costs containing a full-reveal point. `penaltyValue_protocolRegion` identifies the infimum before and after closure. | `MATCH` |
| Proposition 1, arbitrary time-sharing lower certificate | `timeSharing_rate_lower` proves the lower formula with the minimum of the two penalty infima, for the closed upward region of the convex hull of their union. | `MATCH` |
| Eq. (9) (Envelope representation of $\Phi_i^{(q)}, \Phi^*$) | The paper cites Ma & Ishwar (2013) for the envelope framework. The single-message likelihood-coordinate steps below are formalized. The full tree recursion, residual-entropy and Bayes-loss identifications, and limit remain open in Lean. | `WEAKER` |
| Eq. (9), likelihood-simplex split and joint-table update | `splitPosterior_barycenter`, `kernelOfSplit_weight`, `likelihoodTable_split` and `likelihoodTable_ofSplit` verify the stochastic kernel split and its converse for finite alphabets, including zero reference and true masses. | `MATCH` |
| Lemma 1 (Dimension-free continuity modulus $\omega_\lambda$) | The likelihood-table estimate is formalized. The entropy bound via the dummy-symbol comparison and its passage to the envelopes remain open in Lean. | `WEAKER` |
| Lemma 1, likelihood-table L¹ modulus | `likelihoodTable_l1_modulus` proves the bound $\min(1,2v)$ for the actual subprobability tables when each coordinate changes by at most $v$. | `MATCH` |
| Proposition 2 (Three-round exact-zero repair) | The three messages give the stated distortion guarantees. The rare-event probability and information-rate bound $\Psi(\tau)$ remain open in Lean. | `WEAKER` |
| Proposition 2, three appended messages and distortion guarantees | `threeRoundRepair_distortions` proves exact zero expected distortion on each selected hard coordinate, and no increase to either expected distortion, using the specified row and column deletion rules and the three sender-local deterministic messages. | `MATCH` |
| Theorem 1 ($L^1$-defect stability of separately concave envelopes) | — | `NONE` |
| Theorem 2 (Explicit convergence rate of Ma–Ishwar's iteration) | — | `NONE` |
| Theorem 3 (Explicit operational finite-round convergence rates) | — | `NONE` |
| Corollary 1 (Explicit a priori round-complexity bound $Q(\varepsilon)$) | — | `NONE` |
| Theorem 4 (Explicit Bernstein LP for $G_\lambda$) | — | `NONE` |
| Theorem 5 (Computability & fixed-alphabet polytime approximation) | — | `NONE` |
| Theorem 6 (Certified 3-message vs.\ 2-message separation) | `paper/two-way-lossy-computability-rounds/certify_three_vs_two.py` (exact rational + outward-rounded IEEE-754 interval arithmetic, independently re-run & audited in Round 2, exit 0) | `NUMERIC` |
| Remark 1 (Two-sided certified witnesses) | — | `REMARK` (not formally verified) |
| Remark 2 (Zero-distortion face structural obstruction) | — | `REMARK` (not formally verified) |
| Remark 3 (Empirical $q = 2,\dots,5$ grid values & verification scope) | — | `REMARK` (explicitly labelled uncertified / not formally verified) |
| Lemma 2 (Appendix A: Tensor Bernstein value & Hessian error) | — | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Kaspi (1985) | IEEE T-IT 31(6):735–740 bibliographic metadata and restatements in El Gamal & Kim (2010) and Ma & Ishwar (2013) | DOI `10.1109/TIT.1985.1057118` | Fixed-$q$ single-letter region and alternating Markov chains |
| El Gamal & Kim (2010, 2011) | arXiv:1001.3404v1 (Sec. 21.3 / Thm. 21.4); Cambridge Univ. Press (2011) metadata verified (removed unverified `[Ch. 20]` pinpoint citation in Round 2) | `https://arxiv.org/abs/1001.3404v1` | Sec. 21.3, Thm. 21.4, open unlimited-round two-way lossy problem |
| Ma & Ishwar (2010) | arXiv:1001.2781 & IEEE ISIT 2010 pp. 61–65 (Austin, TX, June 2010) verified | `https://arxiv.org/abs/1001.2781` | Strict 2-vs-1 improvement over Wyner–Ziv; open multi-message lossy reproduction question |
| Ma & Ishwar (2011) | IEEE T-IT 57(9):6180–6195 metadata and restatement | DOI `10.1109/TIT.2011.2162171` | Interactive function computation and zero-error AND |
| Ma & Ishwar (2013) | arXiv:0908.3512 & IEEE T-IT 59(7):4071–4094 metadata verified (removed unverified `[Sec. VII-D]` and `[Thm. 1]` pinpoint citations in Round 2 since arXiv:0908.3512 places the iterative algorithm in Sec. III-D and Thm. 1 is the infinite-message limit) | `https://arxiv.org/abs/0908.3512` | Convex-geometric characterization of infinite-message limit and alternating envelope iteration |
| Braverman, Garg, Pankratov, Weinstein (2013) | STOC 2013 pp. 151–160 metadata and abstract verified | DOI `10.1145/2488608.2488628` | Zero-error AND $C_\wedge$ and $\Theta(1/q^2)$ round convergence |
| Braverman & Schneider (2016) | ICALP 2016 LIPIcs vol. 55, art. 87, **pp. 87:1–87:10** verified directly from Dagstuhl LIPIcs (corrected from `87:1–87:13` in Round 2) | `https://doi.org/10.4230/LIPIcs.ICALP.2016.87` | Computability of zero-error Boolean information complexity |
| Matoušek & Plecháč (1998) | Discrete Comput. Geom. 19(1):105–130 metadata and abstract verified | Standard journal record | Separately convex hulls |
| Ishwar (2014) | arXiv:1408.0586v1 author (P. Ishwar), title, and abstract verified | `https://arxiv.org/abs/1408.0586` | Infinite-valued distortion functions |
| Khachiyan (1980), Slepian–Wolf (1973), Wyner–Ziv (1976), Cover–Thomas (2006) | Standard primary/textbook metadata verified | Standard references | Polynomial-time rational LP, lossless/one-way baselines, entropy |

## Round-by-Round Review Log

### Round 1 (2026-12-12, drafting and synthesis audit)
- **Mathematical audit & improvements over source attempts:**
  1. **Resolved Bernstein derivative-constant audit gap:** Proved Lemma 2 in Appendix A from scratch with $B_0(\frac{d}{2\sqrt{n}} + \frac{3}{n}) \le \frac{3 B_0 (d + 1)}{\sqrt{n}}$ and computed exact $L^1$ norms $\|\psi'\|_1 = 315/128$, $\|\psi''\|_1 < 9.38$, $\|\psi'''\|_1 = 5085/112 < 46$ for $\psi(t) = \frac{315}{256}(1 - t^2)^4 \mathbf{1}_{[-1, 1]}(t)$.
  2. **Sharpened Theorem 2's telescoping constant and round threshold:** Replaced two-step telescoping with exact single-step telescoping $\sum_{r=2}^{Q-1}(\mathcal{I}_{r+1} - \mathcal{I}_r) = \mathcal{I}_Q - \mathcal{I}_2 \le M$, lowering thresholds to $Q \ge 3$ ($q \ge 4$, zero-face $q \ge 7$).
  3. **Unified Slater duality into Theorem 5:** Eliminated unnecessary distortion relaxation when $D_1, D_2 > 0$.
  4. **Upgraded Theorem 6 to 100% rigorous outward-rounded certification:** Implemented `certify_three_vs_two.py` using exact `fractions.Fraction` rational arithmetic for Part (a) and outward-rounded IEEE-754 interval arithmetic (`nextafter` + bit-exact `frexp` + certified $10$-term `atanh` polynomial) for Part (b).
  5. **Cleaned notation & bibliography:** Unified $G_{\lambda, 1}^{(q)}, G_{\lambda, 2}^{(q)}, H_\lambda^{(q)}$ notation and verified 14/14 BibTeX entries cited.

### Round 2 (2026-12-12, independent fresh-context adversarial referee pass)
- **Complete line-by-line audit of `main.tex`, `references.bib`, `README.md`, and `certify_three_vs_two.py`:**
  1. **Closed Theorem 2 / Theorem 3(a) proof gap (non-monotonicity of $\mathcal{E}$ in $A_0$):** Adversarial testing revealed that $\mathcal{E}(Q; k, \ell, A_0)$ is *not* monotone increasing in $A_0$ for very large $Q$ and small $A_0$ (e.g., at $k = \ell = 2, Q = 10^{20}$, $\mathcal{E}(Q; 2, 2, 2.0) \approx 0.015868 > 0.015696 \approx \mathcal{E}(Q; 2, 2, 3.0)$), invalidating the direct substitution of $A_0(\lambda) \le A_0^{\max}$ into $\mathcal{E}$ in Theorem 3(a)'s proof. Fixed rigorously by stating and proving Theorem 2 for *any* upper bound $A_0 \ge A_0(\lambda)$ (applying $A_0(\lambda) \le A_0$ to $\omega_\lambda(\eta)$ *before* choosing $\eta = \eta_*(A_0)$), which Theorem 3(a) now invokes directly with $A_0 = A_0^{\max}$.
  2. **Closed Theorem 5 complexity & edge-case gaps:** (a) Replacing the dual square $[0, M_0 / D'_{\min}]^2$ by the rectangle $\mathcal{R} = [0, M_0 / D'_1] \times [0, M_0 / D'_2]$ eliminates an exponential dual-grid blow-up when one distortion threshold $D_i \gg D_{\max, i}$ (axis-$i$ variation becomes $M_0(1 + D_{\max, i}/D'_i)$, independent of large $D'_i$); (b) replacing $1/D_+$ with the scale-invariant ratio $D_{\max}/D_+$ in Theorem 5(b), Corollary 1, and Section I fixes a scale-invariance bug when $D_{\max} \gg D_+ \ge 1$; (c) explicitly handling $k = \ell = 1$ ($d = 0$) and $d_j \equiv 0$ for $j \in J$ closes edge-case gaps in the uniform halting algorithm.
  3. **Verified all constants & edge cases independently:** Re-verified exact $L^1$ norms of $\psi', \psi'', \psi'''$, exact $C^2$ mollifier norms and $\kappa(k, \ell)$, Lemma 1's dummy-symbol TV coupling (added explicit supremum/extension wording), Proposition 1's strong duality on $D_i = 0$ faces, Proposition 2's Cauchy–Schwarz and 3-round rate bounds, Lemma 2's tensor Bernstein value/Hessian constants, and Theorem 4's Bernstein coefficient and bit-length polynomiality. Refined Theorem 3(b) to require "finite $t \in (0, D_+]$" when $D_+ = +\infty$.
  4. **Independently audited and re-executed `certify_three_vs_two.py` (Theorem 6):** Verified exit code 0, all exact rational fractions in Table II and Theorem 6(a), every outward-rounded `nextafter` / `frexp` / `atanh` operation in Part (b), and all outward-rounded bounds ($R^{(3)} \le 0.939706 < 0.947624 \le R^{(2)}$, gap $\ge 0.007918$ bits at $D^\star$). Corrected Appendix B's minimum box side length at depth $16$ from $2^{-27}$ to the exact value $2^{-14}$.
  5. **Eliminated notation collisions & draft artifacts:** Renamed simplex dimensions in Section III from `d_1, d_2` (which collided with distortion measures `d_1, d_2`) to `d_a, d_b`; renamed the three repair messages in Proposition 2 from `M_1, M_2, M_3` to `V_1, V_2, V_3`; removed the draft-holdover adjective "tightened" from the 3-round repair title/prose; added `Lemma~\ref{lem:bernstein}` to Remark 3's formal-verification scope disclosure.
  6. **Primary-source & BibTeX corrections (§1.3):** Corrected `BravermanSchneider2016` page range from `87:1--87:13` to `87:1--87:10` (verified via Dagstuhl LIPIcs); removed unverified pinpoint internal section/theorem numbers `[Sec. VII-D]` and `[Thm. 1]` on `MaIshwar2013` and `[Ch. 20]` on `ElGamalKim2011`, replacing the latter with verified `[Sec. 21.3]` on `ElGamalKim2010` plus unnumbered citations to `ElGamalKim2011,MaIshwar2013`.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking (§1.6):** The ledger records verified components of Propositions 1–2 and Lemma 1. Their remaining steps, Lemma 2, Theorems 1–5, and Corollary 1 still require kernel verification.
- **Mathematical scope:** Convergence exponent gap ($q^{-1/(k+\ell+1)}$ upper bound vs.\ no matching lower bound), infinite-round strictness for lossy reproduction ($q \ge 4$), polynomial-time protocol extraction, and asymmetric rate pairs $(R_1, R_2)$ remain open and are transparently documented in Section VI.

## Concrete Next Steps

1. Complete the analytical results listed in the verification ledger in Lean 4 under `lean/InfoTheory/PaperProofs/` (and optionally the computability statement in `Solutions/`), verifying `lake build`, `lake env leanchecker`, and standard axioms.
2. Perform a Lean-to-paper definition unfolding and matching audit on all newly formalized statements, followed by coordinator replay, date stamping, catalog registration in `build.py`, and site rebuild.
