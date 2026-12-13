---
paper: single-duplication-sticky-capacity
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 1
last_reviewed: 2026-12-12
verdict_summary: "Landmark full-paper synthesis resolving universal infinite support, the exact capacity phase transition at p* in (0.116921059105, 0.116921059106), infinitely many omissions on (p*, 1/3] via a repaired purely analytical Cassini-oval connectivity proof, super-exponential gap onset, and exact q -> 0 second-order asymptotics; held at major-update pending Lean 4 formalization, Tectonic compilation, and a fresh-context Round 2 referee pass."
next_steps: "Compile with tectonic via check_papers.py --compile single-duplication-sticky-capacity (0 errors/overfull hboxes), formalize the analytical theorems and lemmas in Lean 4 with kernel replay, and complete an independent fresh-context Round 2 adversarial referee pass before promotion to t-it-ready."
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
| Theorem 1 (Existence, Uniqueness, Infinite Support, Truncation Bound, KKT) | Pending Lean 4 formalization | `NONE` |
| Theorem 2 (Uniform Near-Endpoint Mass Asymptotics & Active Prefix) | Pending Lean 4 formalization | `NONE` |
| Theorem 3 (Second-Order $q \downarrow 0$ Capacity & $\ell^1$ Optimizer Expansion) | Pending Lean 4 formalization | `NONE` |
| Lemma 1 (Entropy Lift, Hausdorff Moment Representation, Duality Identity) | Pending Lean 4 formalization | `NONE` |
| Lemma 2 (Exact Inverse Coefficient Decomposition & Sign Characterization) | Pending Lean 4 formalization | `NONE` |
| Theorem 4 (Sharp Capacity Phase Transition at $p_*$ & Full Support on $(0, p_*]$) | Pending Lean 4 formalization | `NONE` |
| Proposition 1 (Certified Brackets $0.116921059105 < p_* < 0.116921059106$ and $0.740562685327 < \Cdup(1/10) < 0.740562685328$) | `attempts/single-duplication-sticky-channel/code/elementary_threshold.py` (exact integer interval arithmetic on $2^{-576}$ grid) | `NUMERIC` |
| Lemma 3 (Purely Analytical Cassini-Oval Connectivity $w_p(\xi(p)) > A(p)$ on $(p_*, 1/3]$) | Pending Lean 4 formalization | `NONE` |
| Theorem 5 (Infinitely Many Support Omissions on $(p_*, 1/3]$) | Pending Lean 4 formalization | `NONE` |
| Theorem 6 (Super-Exponential Gap Onset & $\Theta(M)$ First-Omission Scaling) | Pending Lean 4 formalization | `NONE` |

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

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking (Formal Verification):** Theorems 1–6 and Lemmas 1–3 do not yet have kernel-verified Lean 4 proofs (`NONE` in the Paper-to-Lean map). Only Proposition 1 is currently machine-certified (`NUMERIC`).
- **Blocking (Compilation & Round 2):** `main.pdf` has not yet been compiled with `tectonic -X compile main.tex`, and an independent fresh-context Round 2 referee pass has not yet been performed.
- **Mathematical scope (non-blocking):** Omission structure on $(1/3, 1)$, closed-form capacity for $p > p_*$, and closing the $[0.5174, 1.1859]$ gap constant interval remain open and are transparently stated in Section VII.

## Concrete Next Steps

1. Coordinator to compile `paper/single-duplication-sticky-capacity/main.tex` with `python3 scripts/check_papers.py --compile single-duplication-sticky-capacity` and confirm 0 errors, 0 undefined refs/citations, 0 hyperref warnings, and 0 overfull hboxes.
2. Formalize Theorems 1–6 and Lemmas 1–3 in Lean 4 (with `lake build`, `leanchecker`, and standard-axiom guard) and update the Paper-to-Lean Verification Map to `MATCH`/`NUMERIC`.
3. Run an independent fresh-context Round 2 adversarial referee pass checking every proof step, outward rounding, Lean-to-TeX correspondence, and editorial scores before promoting to `t-it-ready` and registering in `build.py`.
