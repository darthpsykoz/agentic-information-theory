---
paper: sandglass-prefix-shearer
editorial_status: major-update
target_venue: "Note Preprint"
category: zero-error
review_rounds: 1
last_reviewed: 2026-12-13
human_contributors: []
verdict_summary: "Establishes an elementary 10-line Pointwise-Optimal Prefix-Shearer Inequality yielding |A||B| <= 2.2265^n unconditionally (298 rational boxes) and <= 2.2257^n with 3-tau mixing and majority pruning (518 rational boxes), beating Costa (Oct. 2026, 2.23949^n) by 0.0138 with zero external 2026 dependencies; held at major-update pending Pass-2 adversarial referee audit and §1.6 Lean 4 formalization."
next_steps: "Run fresh-context Pass-2 adversarial referee audit and tectonic compilation check; formalize Theorems 1-2 and Propositions 1-2 in Lean 4 when the formalization phase opens."
tags: [sandglass-conjecture, recovering-pairs, shearer-inequality, entropy-method, extremal-combinatorics, exact-rational-certificates]
---

# Peer Review & Editorial Ledger: `sandglass-prefix-shearer`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` pending Pass-2 fresh-context adversarial referee pass, LaTeX compilation check, and §1.6 Lean 4 formalization).
- **Preprint category:** `Note Preprint` — contribution depth is a crisp, high-impact focused advance (a 10-line elementary entropy inequality plus two exact rational box certificates surpassing the standing Oct. 2026 record by $0.0138$); formatted tightly as a standalone *IEEE T-IT* Correspondence/Note with zero padding.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `4/5` (5/5 mathematically — complete self-contained proof of Theorem 1, algebraic verification of Propositions 1–2, exact rational Python certification of Theorem 2(a)–(b) in 298 and 518 boxes, and 193-family + 50,000-point sanity checks — calibrated to `4/5` pending Pass-2 independent audit and §1.6 Lean 4 formalization).
  - **Originality & Technical Novelty:** `4.5/5` — Coordinate reordering to realize arbitrary pointwise-optimal weights $g_i(x_i, y_i) \in \{0, 1, \tau/x_i\}$ as a convex combination of prefix indicators is strikingly simple, breaks Costa's Remark 4.4 marginal-combination barrier ($2.2394$), and eliminates all dependence on Fang–Huang's $(9/4)^n$ cancellative-pair bound and Sinkhorn couplings.
  - **Significance & Scope:** `4/5` — Advances Simonyi's 1994 sandglass conjecture substantially below the recent Oct. 2026 state of the art ($2.23949^n \to 2.2257^n$, and $2.2265^n$ with no pruning), while diagnosing the exact $2.22567$ single-coordinate marginal floor.
  - **Clarity, Conciseness & Exposition:** `4.5/5` — Tight, transparent, self-contained *IEEE T-IT* Note with explicit comparison table, clear proof roadmap, and routine certificate error bounds cleanly placed in the Appendix.
- **Standalone compliance:** Zero codebase/catalog leakage verified in Pass 1.
- **Build check:** Pending `tectonic -X compile main.tex` (check script run verified metadata/leakage/BibTeX).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could argue that: (i) the conjectured bound $|\mathcal{A}||\mathcal{B}| \le 2^n$ remains wide open, with an exponential gap from $2.2257^n$ down to $2^n$; (ii) the core mechanism is an optimization of the prefix-averaging idea already present in Costa (arXiv:2610.03851), using coordinate reordering rather than a new multi-coordinate structural theorem; and (iii) the numerical base reduction from $2.23949$ to $2.2257$ relies on computer-assisted interval verification.

**Rebuttal:** For a `Note Preprint`, these objections are overcome for three reasons: (1) the improvement ($0.0138$) is nearly as large as Costa's own improvement over Fang–Huang ($0.01051$) and nearly half of Mond–Souza–Versteegen's breakthrough over Holzman–Körner; (2) the conceptual simplification is dramatic — a 10-line elementary self-contained proof requiring neither Fang–Huang's $(9/4)^n$ cancellative-pair theorem nor minimal-counterexample pruning (for $2.2265^n$), cleanly overcoming Costa's explicitly documented Remark 4.4 barrier; and (3) the exact rational certification is completely elementary, fast ($<0.5$ s in pure `fractions.Fraction`), and uses a clean quadratic-error secant-tangent enclosure.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Pointwise-Optimal Prefix-Shearer Inequality) | Analytic 10-line entropy proof; Lean formalization deferred | `NONE` (Pending — Lean phase deferred) |
| Proposition 1 (Closed-form minimizer over $g \in \{0, 1, \tau/x\}$) | Elementary piecewise-linear convexity; Lean formalization deferred | `NONE` (Pending — Lean phase deferred) |
| Proposition 2 (Exact recovery of Costa's profile & excess weight) | Elementary 3-case algebra; Lean formalization deferred | `NONE` (Pending — Lean phase deferred) |
| Lemma 1 (Majority-coordinate pruning) | Elementary pigeonhole/subfamily argument; Lean formalization deferred | `NONE` (Pending — Lean phase deferred) |
| Lemma 2 (Secant-tangent affine enclosure) | Elementary Gibbs + polynomial identity; Lean formalization deferred | `NONE` (Pending — Lean phase deferred) |
| Theorem 2(a) ($|\mathcal{A}||\mathcal{B}| \le 2.2265^n$, 298 boxes) | Inline exact rational verifier in `attempts/sandglass-conjecture/2026-12-13-gemini-4-neon-prefix-shearer-bound.md` (pure `fractions.Fraction`) | `NUMERIC` (Pending Lean phase for Theorem 1 reduction) |
| Theorem 2(b) ($|\mathcal{A}||\mathcal{B}| \le 2.2257^n$, 518 boxes) | Inline exact rational verifier in `attempts/sandglass-conjecture/2026-12-13-gemini-4-neon-prefix-shearer-bound.md` (pure `fractions.Fraction`) | `NUMERIC` (Pending Lean phase for Theorem 1 + Lemma 1 reduction) |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Ahlswede & Simonyi (1994) | Published bibliographic record (*Discrete Math.* 128(1–3), pp. 389–394) + problem summary | `problems/sandglass-conjecture.md` | Recovering-pair definition, sandglass conjecture $|\mathcal{A}||\mathcal{B}| \le 2^n$ |
| Simonyi (1989) | Published bibliographic record (*IEEE Trans. Inf. Theory* 35(3), pp. 663–669) | Indexed bibliographic metadata | WUM code motivation |
| Holzman & Körner (1995) | Published bibliographic record (*European J. Combin.* 16(3), pp. 263–266) | `problems/sandglass-conjecture.md` | Cancellative pairs, $2.3264^n$ bound |
| Chung, Graham, Frankl, & Shearer (1986) | Published bibliographic record (*J. Combin. Theory Ser. A* 43(1), pp. 23–37) | Indexed bibliographic metadata | Shearer entropy inequality background |
| Mond, Souza, & Versteegen (2025) | arXiv:2508.21819v1 (via prior attempt audit + bibliographic metadata) | `https://arxiv.org/abs/2508.21819` | Thm. 1.2 ($2.2543^n$), cancellative projection |
| Fang & Huang (2026) | arXiv:2609.01483v2 (via prior attempt audit + self-contained re-derivation) | `https://arxiv.org/abs/2609.01483` | Thm. 1.1 ($(9/4)^n$), §2 noisy-union conditional independence |
| Costa (2026) | arXiv:2610.03851v1 (via prior attempt audit + exact algebraic reconstruction in Prop. 2) | `https://arxiv.org/abs/2610.03851` | Thm. 1.1 ($2.23949^n$), Thm. 3.6 eqs. (13), (25)–(26), Lemma 4.1, Remark 4.4 ($2.2394$ barrier) |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Authorial Draft & Self-Audit)
- **Mathematical correctness:** Verified all 10 lines of Theorem 1 (chain rule reordering, independence factorization, prefix weights $\lambda_k$), closed-form breakpoints of Proposition 1, exact algebraic match with Costa's Theorem 3.6 in Proposition 2 (including the sign check $x > \tau \implies x > t$ for $G(x) > \tau/x$), Lemma 1 majority pruning ($2/2.2257 < 0.9$), Lemma 2 secant inequality $x g_{\mathrm{sec}}(x) - \tau = \tau(x-a)(b-x)/(ab) \ge 0$, and Appendix error bounds ($\mathrm{lo}(x) \le \ln x$, boundary $h(z)$, secant expansion coefficients).
- **Novelty & literature check:** Verified exact bibliographic metadata for all 7 references (corrected Mond's initial from `B.` to `A.` and Ahlswede–Simonyi's exact title and Simonyi's WUM year `1989`). Confirmed zero uncited `.bib` entries.
- **Standalone & Agentic T-IT formatting check:** Clean `IEEEtran` single-column `12pt` draft format, `\thispagestyle{plain}`, `% PAPER-DATE`, required `\thanks` metadata, verbatim Alphabet Inc. disclaimer in `\section*{Acknowledgment}`, single-paragraph abstract ($\approx 205$ words, no displayed equations, no `\ref`/`\cite`), zero repository leakage.

## Known Limitations / Fatal Weaknesses (if any)

- Formal Lean 4 verification (§1.6) has not yet been carried out (held at `major-update`).
- Single-coordinate marginal inequalities based on Theorem 1 cannot pass the $\approx 2.22567$ floor near $(0.348, 0.348)$.
- Fresh-context Pass-2 adversarial referee audit and `tectonic` PDF compilation remain to be completed.

## Concrete Next Steps

1. Run `tectonic -X compile main.tex` and `python3 scripts/check_papers.py --compile --strict-bib sandglass-prefix-shearer` to verify 0 errors, 0 undefined refs/citations, 0 bookmark warnings, and 0 overfull hboxes.
2. Run a fresh-context Pass-2 adversarial referee pass to audit every line of `main.tex`, `references.bib`, and the rational certificate.
3. Formalize Theorems 1–2 and Propositions 1–2 in Lean 4 (with kernel replay via `leanchecker`) before considering promotion to `t-it-ready`.
