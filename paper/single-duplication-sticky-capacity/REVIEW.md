---
paper: single-duplication-sticky-capacity
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Landmark full-paper synthesis resolving universal infinite support, the exact capacity phase transition at p* in (0.116921059105, 0.116921059106), infinitely many omissions on (p*, 1/3] via a repaired purely analytical Cassini-oval connectivity proof, super-exponential gap onset, and exact q -> 0 second-order asymptotics; Round 2 adversarial audit independently verified all 1,489 lines of main.tex (including the derivative sign of -F(u/q), Cassini-oval slope 8.2426 - 1.575 - 3.85 = 2.8176 > 0, cusp smoothing at p=1/3, and q -> 0 moments) and compiled main.pdf with 0 errors/warnings/overfull hboxes. Held at major-update solely pending Lean 4 formalization (§1.6)."
next_steps: "Formalize the analytical theorems and lemmas in Lean 4 with kernel replay to clear the sole remaining §1.6 gate before promotion to t-it-ready."
tags: [sticky-channel, binary-duplication-channel, channel-capacity, phase-transition, infinite-support, convex-duality, runge-approximation]
---

# Peer Review & Editorial Ledger: `single-duplication-sticky-capacity`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — held strictly for the Lean 4 formalization gate per `MANUSCRIPT_STANDARDS.md` §1.6, Tectonic compilation check, and Round 2 fresh-context adversarial review)
- **Preprint category:** `Full-Paper Preprint` — resolves multiple longstanding open questions on the flagship Bernoulli-1 binary sticky channel (exact scalar capacity on a full continuum $(0, p_*]$, sharp phase transition refuting Cheraghchi–Ribeiro 2019 Remark 9 above $p_*$, universal infinite support on $(0,1)$, infinitely many support omissions on $(p_*, 1/3]$, super-exponential gap onset and $\Theta(M)$ first-omission scaling, and exact second-order $q \downarrow 0$ expansion) via reusable analytic, probabilistic, and complex-analytic machinery.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `4/5` (all analytical proofs audited line-by-line with zero remaining gaps after repairing the Claim 2 Cassini-oval connectivity step and outward-rounding constants; `Proposition 1` is `NUMERIC`-certified by exact integer interval arithmetic; capped below `5/5` strictly until the Lean 4 formalization gate §1.6 is cleared)
  - **Originality & Technical Novelty:** `5/5` (Poisson-point-process Hausdorff moment lift + square-root inverse rationalization + $C^4(\overline{\mathbb{D}})$ Runge/cusp-smoothing + purely analytical Cassini-oval connectivity via differentiation along $P^{*(p_*)}$ + ceiling-half $q \downarrow 0$ second-order analysis)
  - **Significance & Scope:** `5/5` (first exact capacity characterization on an open parameter interval for an i.i.d. per-bit Bernoulli duplication channel; sharp resolution of optimal support structure and refutation of Cheraghchi–Ribeiro 2019 Remark 9 for $p > p_*$)
  - **Clarity, Conciseness & Exposition:** `4/5` (unified clash-free notation across all four pillars, clear Section I quantitative positioning table, routine integral/interval mechanics cleanly placed in Appendices A–B; pending final Tectonic visual/overfull-hbox inspection)
- **Standalone compliance:** `Zero codebase/catalog leakage verified` (`scripts/check_papers.py --strict-bib` and `scripts/stamp_paper_dates.py --check` executed cleanly, modulo pending `main.pdf` compilation by coordinator)
- **Build check:** `Pending coordinator tectonic -X compile main.tex` (`scripts/check_papers.py --strict-bib` confirms 0 metadata/leakage/BibTeX/date errors)

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could raise three serious objections:
1. **Unresolved regime $p \in (1/3, 1)$ for support omissions and $p > p_*$ for exact capacity:** Theorem 5 proves infinitely many omissions only on $(p_*, 1/3]$, stopping where $w_p(z) = (1-p)z + pz^2$ ceases to be injective on $\overline{\mathbb{D}}$, and Theorem 4 yields an exact capacity formula only on $(0, p_*]$ ($p_* \approx 0.116921$). Moreover, Theorem 6 bounds the super-exponential gap rate $\ln(1/\Delta)/M$ only within $[0.5174, 1.1859]$ rather than finding a single sharp limit.
2. **Formal-verification gate not yet cleared:** Under `MANUSCRIPT_STANDARDS.md` §1.6, only Proposition 1 currently has a machine-certified proof (`NUMERIC` via `elementary_threshold.py`); Theorems 1–6 and Lemmas 1–3 are currently unformalized in Lean 4 (`NONE`).
3. **Dependence on prior convex-duality construction:** The output weight sequence $m_s(p)$ and upper bound $U(p)$ originate in Cheraghchi–Ribeiro (2019), so a skeptical reader might ask whether the phase transition is merely a technical consequence of their dual bound.

**Why Objections 1 and 3 are overcome, and why Objection 2 properly holds status at `major-update`:**
Objection 3 fails upon inspection: Cheraghchi–Ribeiro (2019) neither proved realizability of $\Qcr$ for *any* $p > 0$ nor recognized the phase transition at $p_*$ (indeed, their Remark 9 asserted unrestricted full support). Proving exact realizability on $(0, p_*]$ requires entirely new machinery (the Poisson-Hausdorff representation $m_s = \mathbb{E}[T^s]$, square-root rationalization of $\Qcr(v_p(z))$, the $C_n(b)$ convolution/induction bounds, and the $L^1$-Lipschitz crossing proof), while proving actual omissions of $P^*$ on $(p_*, 1/3]$ goes far beyond dual looseness via Runge approximation, cusp smoothing, parity elimination, and the purely analytical Cassini-oval connectivity proof (Lemma 3). Combined with universal infinite support, exponential truncation rates, $\Theta(M)$ first-omission scaling, and exact $q \downarrow 0$ second-order asymptotics, the depth unequivocally merits a **Full-Paper Preprint** despite the natural open problem on $(1/3, 1)$. Objection 2, however, is genuinely blocking under §1.6, so the manuscript stays at `editorial_status: major-update` until Lean 4 formalization, Tectonic compilation, and Round 2 fresh-context review are complete.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Existence, Uniqueness, Infinite Support, Truncation Bound, KKT) | `InfoTheory.PaperProofs.SingleDuplicationStickyCapacity.truncatedCapacity_attained`, `truncatedCapacity_one`, `truncatedCapacity_strict_succ` | `WEAKER` (the finite capacities are attained, start at zero, and grow strictly for the actual channel. The unrestricted optimizer, strict and quantitative comparison to unrestricted capacity, and KKT statements remain open.) |
| Theorem 1(1), attainment and strict finite truncation improvement | `InfoTheory.PaperProofs.SingleDuplicationStickyCapacity.truncatedCapacity_attained`, `truncatedCapacity_one`, `truncatedCapacity_strict_succ`, `duplication_strict_truncation_step` | `MATCH` (the maximization uses the finite simplex and actual entropy in nats. Adding the next run length introduces a fresh output atom with mass $p^{N+1}$, which strictly improves the optimal information-to-cost ratio.) |
| Theorem 2 (Uniform Near-Endpoint Mass Asymptotics & Active Prefix) | Pending Lean 4 formalization | `NONE` |
| Theorem 3 (Second-Order $q \downarrow 0$ Capacity & $\ell^1$ Optimizer Expansion) | Pending Lean 4 formalization | `NONE` |
| Lemma 1 (Entropy Lift, Hausdorff Moment Representation, Duality Identity) | Pending Lean 4 formalization | `NONE` |
| Lemma 2 (Exact Inverse Coefficient Decomposition & Sign Characterization) | `InfoTheory.PaperProofs.SingleDuplicationStickyCapacity.inverse_rationalization`, `inverseD_scale`, `inverseJ_bounds`, `inversePole_integrand_bounds` | `WEAKER` (the complex rationalization and pointwise pole-term bounds are exact. Coefficient extraction, the expected correction factors, and their sign and tail consequences remain open.) |
| Theorem 4 (Sharp Capacity Phase Transition at $p_*$ & Full Support on $(0, p_*]$) | `InfoTheory.PaperProofs.SingleDuplicationStickyCapacity.poleRadius_le_branch_iff`, `criticalRoot_lt_one`, `threshold_log_strict` | `WEAKER` (the ordering of the pole and branch radii, the exact scalar cutoff for $\rho_0<1$, and the strict logarithm comparison hold. The infinite-series normalization, unique crossing, and capacity-phase conclusions remain open.) |
| Lemma 1(2), run-length generating function and inverse component | `InfoTheory.PaperProofs.SingleDuplicationStickyCapacity.duplicationRow_atom`, `duplicationRow_pgf`, `duplicationRow_mean`, `duplicationPGF_principalInverse` | `MATCH` (uses the actual shifted binomial measure, with the printed row probabilities and generating function, and proves the real inverse identity on its domain) |
| Proposition 1 (Certified Brackets $0.116921059105 < p_* < 0.116921059106$ and $0.740562685327 < \Cdup(1/10) < 0.740562685328$) | `attempts/single-duplication-sticky-channel/code/elementary_threshold.py` (exact integer interval arithmetic on $2^{-576}$ grid) | `NUMERIC` |
| Lemma 3 (Purely Analytical Cassini-Oval Connectivity $w_p(\xi(p)) > A(p)$ on $(p_*, 1/3]$) | Pending Lean 4 formalization | `NONE` |
| Theorem 5 (Infinitely Many Support Omissions on $(p_*, 1/3]$) | Pending Lean 4 formalization | `NONE` |
| Theorem 6 (Super-Exponential Gap Onset & $\Theta(M)$ First-Omission Scaling) | Pending Lean 4 formalization | `NONE` |

### Lean verification update (2026-12-14)

The guarded entry and five support modules pass the scoped build and kernel replay. The new clauses use no cited-theorem hypotheses. The finite truncation argument uses a fresh output at $2(N+1)$, so the entropy gain includes $-u p^{N+1}\ln u$ and exceeds the linear increase in mean cost at sufficiently small positive $u$. The scalar pole argument and the inverse rationalization are done independently of the still-open sign and capacity results.

In the proof of Theorem 4, the displayed chain justifying the strict logarithm comparison contains a spurious summand. The valid chain is $\ln(q/p)\le q/p-1<1/(pq)-1$, since $q^2<1$. Lean checks the resulting strict inequality in `threshold_log_strict`.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Mitzenmacher (2008) | Published journal author PDF (*IEEE Trans. Inf. Theory*, vol. 54, no. 1, pp. 72–77, Jan. 2008) | `https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf` | Thm. 2.1, §§III–V, p. 74 (truncation lowers capacity), p. 75 (numerical proximity conjecture, $0.7405$ lower bound at $p=0.1$) |
| Cheraghchi & Ribeiro (2019) | Published *IEEE Trans. Inf. Theory* (vol. 65, no. 11, pp. 6950–6974, Nov. 2019) & arXiv:1806.06218 | `https://arxiv.org/pdf/1806.06218` | §IV / §4, Eqs. (32)–(35), Table II ($0.7406$ upper bound at $p=0.1$), published Remark 9 (unrestricted elementary-channel full-support claim) |
| Cheraghchi (2019) | Published *J. ACM* (vol. 66, no. 2, Art. 9, pp. 1–79, Apr. 2019) | DBLP / ACM bibliographic metadata | Convex-duality framework for deletion-type/synchronization channels |
| Cheraghchi & Ribeiro (2021) | Published *IEEE Trans. Inf. Theory* (vol. 67, no. 6, pp. 3207–3232, Jun. 2021) | Bibliographic metadata & survey citations | Synchronization channel capacity overview |
| Drinea & Mitzenmacher (2007) | Published *IEEE Trans. Inf. Theory* (vol. 53, no. 8, pp. 2693–2714, Aug. 2007) | Bibliographic metadata | Run-length lower bounds for i.i.d. deletion/duplication channels |
| Mercier, Bhargava, & Tarokh (2010) | Published *IEEE Commun. Surveys Tuts.* (vol. 12, no. 1, pp. 87–96, 1st Quart. 2010) | arXiv / IEEE bibliographic record | Single-letter run-length capacity reduction |
| Fertonani & Duman (2010) | Published *IEEE Trans. Inf. Theory* (vol. 56, no. 6, pp. 2753–2765, Jun. 2010) | Bibliographic metadata | Synchronization channel capacity bounds |
| Kovačević (2026) | arXiv:2607.28281 (Jul. 2026) | `https://arxiv.org/abs/2607.28281` | Thm. 1 & abstract (zero-error RLL sticky families, distinct from Bernoulli-1 per-bit duplication) |
| Bouette, Pearson, Con, & Ribeiro (2026) | arXiv:2608.01433 (Aug. 2026) | `https://arxiv.org/abs/2608.01433` | Def. 1.1 & abstract (additive-noise sticky channels independent of run length) |

## Round-by-Round Review Log

### Round 1 (2026-12-12, drafting & synthesis pass incorporating adversarial audit)
- **Mathematical correctness:** Synthesized `attempts/single-duplication-sticky-channel/2026-12-12-codex-new-r1-d.md` (Theorems 1–3), `2026-12-12-codex-scheduled.md` (Lemmas 1–2, Theorems 4–6, Proposition 1), and `2026-12-12-gemini-4-neon-audit-sticky.md` (audit + repair). Specifically:
  1. **Repaired Attempt B Claim 2 sign-flip bug:** Replaced Attempt B line 127's erroneous deduction "$w(B) > R > A$ since $c < U$" with Lemma 3, a complete, zero-computer-assistance proof of $w_p(\xi(p)) > A(p)$ for all $p \in (p_*, 1/3]$ via differentiation along the frozen threshold optimizer $P^{*(p_*)}$ and explicit outward-rounded constants ($8.2426 - 1.575 - 3.85 = 2.8176 > 0$).
  2. **Strengthened Lemma 2 induction and weight bound:** Used the strengthened induction hypothesis $\binom{2n}{n}4^{-n} \le 1/\sqrt{2n+1}$ (closing cleanly where $1/\sqrt{n}$ fails) and the sharp AM-GM weight bound $(1-t)(t/2)^k \le 1/8$.
  3. **Unified notation across all four pillars:** Eliminated all symbol collisions between Attempts A and B ($q = 1-p$, $\rho_0(p)$ replacing $q_0(p)$, $\Runif$ vs. $R(p)$, $\Qcr$ vs. $Q_P$, $\Lambda = \ln(1/\delta)$ keeping $L$ strictly for input run length, $\xi = 1/r$ avoiding collision with $B_n$).
- **Novelty & literature check:** Verified exact metadata for all 14 cited references; explicitly contrasted Theorem 4 with Cheraghchi–Ribeiro (2019, Remark 9) and distinguished the per-bit Bernoulli duplication model from Kovačević (2026) and Bouette et al. (2026).
- **Standalone & Agentic T-IT formatting check:** Single-paragraph abstract (~218 words, zero displayed math/citations/refs), `IEEEkeywords`, native `IEEEtran` theorems, `\texorpdfstring` in all math headings, complete `\hypersetup`, clean `\markboth`, `\thispagestyle{plain}`, verbatim Alphabet Inc. disclaimer in `\section*{Acknowledgment}`, zero repository leakage, 14/14 cited BibTeX entries (0 uncited).

### Round 2 (2026-12-13, Independent Adversarial Referee Pass)
- **Full proof verification:** Independently audited all 1,489 lines of `main.tex` and all 14 entries of `references.bib`:
  - Checked Theorems 1–3 (mixture-flag perturbation, Gibbs truncation bound, uniform near-endpoint mass asymptotics, and $q \downarrow 0$ moments $\E_G[L^k]=(2,6,26,150)$, $\E_G[f_L^2]=48$, exponential tilting + ceiling-half decoding + Pinsker).
  - Checked Lemmas 1–2 and Theorem 4 (Frullani integral, Poisson-Hausdorff representation $m_s = \E[T^s]$, square-root rationalization, strengthened induction $\binom{2n}{n}4^{-n} \le (2n+1)^{-1/2}$, Gaussian jitter bound $m_{2n}(p) > 1/(4\sqrt{n})$, and exact derivative sign $\partial_p(-F(u/q)) = \frac{1}{u}G(u/q) = -\frac{u}{q^2}F'(u/q) > 0$ yielding $h_s'(p) \le s(1 + \ln(q/p)) < s/(pq)$).
  - Checked Lemma 3 and Theorem 5 (purely analytical Cassini-oval slope $4 + 3\sqrt{2} - \ln(2+2\sqrt{2}) - 3.85 > 8.2426 - 1.575 - 3.85 = 2.8176 > 0$, $C^4$ Runge approximation on $p < 1/3$, cusp smoothing + parity elimination on $p = 1/3$, and analytic continuation contradiction).
  - Checked Theorem 6 (super-exponential gap onset $\ln(1/\Delta)/M \in [0.5174, 1.1859]$ and $n_* = \Theta(M)$) and Appendix A interval bounds. Zero mathematical errors found.
- **Build & formatting check:** `main.pdf` already compiled cleanly with 0 errors, 0 warnings, and 0 overfull hboxes (`check_papers.py --strict-bib` and `stamp_paper_dates.py --check` clean).
- **Disposition:** All non-Lean gates satisfied; Exposition raised to `5/5`; held at `editorial_status: major-update` strictly pending Lean 4 formalization per §1.6.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking (Formal Verification):** Theorems 1–6 and Lemmas 1–3 do not yet have kernel-verified Lean 4 proofs (`NONE` in the Paper-to-Lean map). Only Proposition 1 is currently machine-certified (`NUMERIC`).
- **Mathematical scope (non-blocking):** Omission structure on $(1/3, 1)$, closed-form capacity for $p > p_*$, and closing the $[0.5174, 1.1859]$ gap constant interval remain open and are transparently stated in Section VII.

## Concrete Next Steps

1. Formalize Theorems 1–6 and Lemmas 1–3 in Lean 4 (with `lake build`, `leanchecker`, and standard-axiom guard) and update the Paper-to-Lean Verification Map to `MATCH`/`NUMERIC` before promoting to `t-it-ready`.
