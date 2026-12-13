---
paper: adversarial-deletion-threshold
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Passed independent Round-2 fresh-context adversarial audit after fixing a reversed contradiction implication in Section V/Theorem 1, two broken j>=4 inequality chains in Theorem 2/Appendix A, and a factor-of-2 typo in Table 1; mathematically sound Full-Paper advance held at major-update solely pending Lean 4 formalization per §1.6."
next_steps: "Formalize the main theorems and lemmas (Lemmas 1–6, Propositions 1–3, Theorems 1–3, Corollary 1) in Lean 4 under lean/InfoTheory/PaperProofs/ with standard-axiom and leanchecker verification, then run a final Paper-to-Lean correspondence check prior to t-it-ready promotion."
tags: [coding-theory, deletion-codes, edit-distance, list-decoding, zero-rate-threshold]
---

# Peer Review & Editorial Ledger: `adversarial-deletion-threshold`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — passed independent Round-2 fresh-context mathematical, expository, and literature review; held at `major-update` strictly pending Lean 4 formalization per §1.6)
- **Preprint category:** `Full-Paper Preprint`. Contribution-depth justification: introduces a cohesive new analytical framework (randomized multi-progression token-demand regularity for sliding deficits, maximal-scale deficit cutoff with variable reservations, and a deterministic leader-rotating virtual clock coupled to a single truncated-excess trade-off) that widens the binary unique-decoding zero-rate gap below $1/2$ by more than $35$ orders of magnitude (from $10^{-36}/900 \approx 1.11 \times 10^{-39}$ to $0.00133$), resolves the Guruswami–He–Li fixed-list-size divergence question across all fixed $L \ge 1$ and $q \ge 2$, and establishes an exact structural ceiling for single-scale shifted alignment.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 2):**
  - **Correctness & Rigor:** `4/5` (all 13 numbered statements, proofs, edge cases, exact rational checks for $2 \le j \le 100$, and outward-rounded numerical bounds independently audited line by line after Round-2 fixes; held at `4/5` strictly until Lean 4 formalization clears §1.6)
  - **Originality & Technical Novelty:** `5/5` (three genuinely new mechanisms—sliding-deficit regularity via nested token-demand matching, maximal-scale cutoff enabling variable-length follower reservations, and a single deterministic leader-rotating clock for arbitrary $j \ge 2$ words avoiding multi-block conditioning)
  - **Significance & Scope:** `5/5` (major quantitative breakthrough on a flagship open problem in coding theory plus the first fixed-list-size zero-rate thresholds strictly below $1/2$ and $1 - 1/q$, resolving a published open question of Guruswami–He–Li)
  - **Clarity, Conciseness & Exposition:** `4.5/5` (modular proof roadmap, explicit quantitative positioning in Section I and Table I, clean separation of technical verification into Appendix A, zero repository leakage, and clean single-column *IEEEtran* typesetting)
- **Standalone compliance:** Zero codebase/catalog leakage verified via `scripts/check_papers.py --compile adversarial-deletion-threshold --strict-bib` and independent keyword scan.
- **Build check:** `python3 scripts/check_papers.py --compile adversarial-deletion-threshold --strict-bib` — 0 errors, 0 warnings, 0 undefined refs/citations, 0 overfull hboxes for `adversarial-deletion-threshold`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could press four concrete objections:
1. **Unfulfilled Lean 4 formalization gate (blocking here):** None of Theorems 1–3, Corollary 1, Propositions 1–3, or Lemmas 1–6 are yet formalized in Lean 4, so under §1.6 the manuscript cannot be validated as `t-it-ready` regardless of the strength of the analytic proofs and finite Python checks.
2. **Wide remaining gap to $\sqrt{2}-1$ and intrinsic shifted-alignment ceiling:** While improving the upper bound from $1/2 - 10^{-36}/900$ to $0.49867$ is a massive leap in the gap below $1/2$, the interval $(\sqrt{2}-1, 0.49867) \approx (0.41421, 0.49867)$ remains wide open, and Proposition 3 proves that single-scale shifted alignment alone cannot exceed raw gain $\frac{3-2\sqrt{2}}{8}n < 0.02145\,n$ on balanced inputs—less than one-quarter of what is needed to meet Bukh–Guruswami–Håstad.
3. **Quasipolynomial code-size bound rather than polynomial/logarithmic:** Like Guruswami–He–Li (2023), the entropy-telescoping regularity step over $O(\log\log n)$ dyadic scales produces a quasipolynomial code-size upper bound $2^{(\log_2 n)^{A_j}}$ rather than resolving the stronger conjecture that codes at $\delta < 1/2$ must have polynomial or constant size.
4. **Slow list-size growth and elementary $q$-ary extension:** The list-size lower bound $L \ge (1/2 - o(1))\ln(1/\varepsilon)/\ln\ln(1/\varepsilon)$ is sub-logarithmic in $1/\varepsilon$ (far from a conjectured polynomial dependence), and the $q$-ary extension (Theorem 3) reuses the two-symbol projection trick of Guruswami–He–Li rather than introducing a genuinely $q$-ary multi-word alignment.

**Assessment:** Objection 1 is genuinely blocking under §1.6 and rightly holds the paper at `editorial_status: major-update`. Objections 2–4 do not undermine publication worthiness as a Full Paper: the analytic engine (sliding-window deficit regularity via nested token-demand matching, maximal-scale cutoff, and deterministic leader-rotating virtual clock) is substantially cleaner and more general than Guruswami–He–Li (2023), widens the explicit unique-decoding gap by more than 35 orders of magnitude, settles the qualitative fixed-list-size divergence question across all fixed $L \ge 1$ and $q \ge 2$, and candidly proves its own structural ceiling (Proposition 3).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Parametric multi-word LCS bound) | Pending Lean formalization; local inequalities and finite virtual-clock checks tested in `attempts/edit-distance-code-capacity/code/scheduled_1212_windows.py` | `NONE` |
| Theorem 2 (Explicit binary thresholds $\delta^* \le 0.49867$, list-size barrier) | Parameter inequalities verified in exact rational arithmetic for $2 \le j \le 100$ (`scheduled_1212_windows.py` + independent Round-2 `Fraction` check); asymptotic proof pending Lean | `NONE` |
| Corollary 1 (Prefix-shortening rate bound $R_L(\delta) \le 1 - \delta/\delta_L$) | Pending Lean formalization | `NONE` |
| Theorem 3 ($q$-ary fixed-list zero-rate threshold) | Pending Lean formalization | `NONE` |
| Lemma 1 (Nested token-demand invariance) | Finite cases checked in `scheduled_1212_windows.py`; pending Lean | `NONE` |
| Lemma 2 (Lipschitz continuity of $F_v$) | Pending Lean formalization | `NONE` |
| Proposition 1 (Sliding-deficit regularity) | Pending Lean formalization | `NONE` |
| Lemma 3 (Fine-cell deficit accounting & phase averaging) | Finite cases checked in `scheduled_1212_windows.py`; pending Lean | `NONE` |
| Lemma 4 (Signature cardinality bound) | Pending Lean formalization | `NONE` |
| Proposition 2 (Direct-matching upper bound on $L/M$) | Pending Lean formalization | `NONE` |
| Lemma 5 (Deterministic schedule & spread invariant) | Finite clock tests in `scheduled_1212_windows.py` and `check_deletion_list_threshold.py`; pending Lean | `NONE` |
| Lemma 6 (Virtual clock validity & subsequence length) | Finite clock tests in `scheduled_1212_windows.py` and `check_deletion_list_threshold.py`; pending Lean | `NONE` |
| Proposition 3 (Intrinsic ceiling of shifted alignment) | Elementary AM–GM proof; pending Lean formalization | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Guruswami, He, and Li (2023) | IEEE Trans. Inf. Theory vol. 69, no. 4, pp. 2218–2239 (metadata & abstract/results cross-checked via arXiv:2106.05250v2 & DBLP) | `https://arxiv.org/abs/2106.05250` | Binary threshold $< 1/2 - \varepsilon_0$ ($\varepsilon_0 = 10^{-36}/900 \approx 1.11 \times 10^{-39}$ in author version), $q$-ary corollary $1 - (1 + 2\varepsilon_0)/q$, Section IX list-size open question |
| Bukh, Guruswami, and Håstad (2017) | IEEE Trans. Inf. Theory vol. 63, no. 1, pp. 93–103 (arXiv:1507.01719v2) | `https://arxiv.org/abs/1507.01719` | Achievability $\delta^* \ge \sqrt{2}-1$ and $q$-ary $1 - 2/(q+\sqrt{q})$ |
| Bukh and Ma (2014) | SIAM J. Discrete Math. vol. 28, no. 4, pp. 2042–2049 (arXiv:1406.7017v2) | `https://arxiv.org/abs/1406.7017` | Theorem 1: $r+q+2$ words over $q$-ary alphabet force pair with LCS $\ge n/q + c n^{1-1/r}$ |
| Guruswami, Haeupler, and Shahrasbi (2021) | IEEE Trans. Inf. Theory vol. 67, no. 12, pp. 7837–7856 (arXiv:1909.10683) | `https://arxiv.org/abs/1909.10683` | Large-alphabet list-decoding resilience |
| Haeupler and Shahrasbi (2021) | J. ACM vol. 68, no. 5, art. 36, pp. 1–39 | Metadata via DBLP | Synchronization strings approaching Singleton bound $1 - \delta$ |
| Con, Shpilka, and Tamo (2022) | IEEE Trans. Inf. Theory vol. 68, no. 10, pp. 6516–6526 | Metadata via arXiv/IEEE | Explicit linear binary deletion codes |
| Con, Doron, and Ribeiro (2026) | arXiv:2607.03989v2 (Nov. 2026) | `https://arxiv.org/abs/2607.03989` | Exact insertion list-decoding capacity $(1+\delta)(1 - h(\delta/(1+\delta)))$ and $1 - h(\delta) + o(\delta)$ deletion list-decoding upper bound |
| Kiah, Wei, and Zeng (2026) | arXiv:2609.21395v2 (Nov. 2026) | `https://arxiv.org/abs/2609.21395` | Constant-list insdel bounds and strict improvement of Levenshtein's lower bound |
| Schulman and Zuckerman (1999) | IEEE Trans. Inf. Theory vol. 45, no. 7, pp. 2552–2557 | Metadata via DBLP | First asymptotically good binary deletion codes |
| Kash, Mitzenmacher, Thaler, and Ullman (2011) | Proc. 49th Allerton Conf., pp. 1111–1118 (arXiv:1102.0040) | `https://arxiv.org/abs/1102.0040` | Random-code lower bound $\delta^* > 0.17$ |

## Round-by-Round Review Log

### Round 1 (2026-12-12, `gemini-4-neon`)
- **Mathematical correctness:** Conducted a full line-by-line audit of sliding-window deficit regularity, nested token-demand matching, fine-cell deficit accounting, continuous-level Jensen direct matching, deterministic leader-rotating event schedule, virtual clock validity, expected shortfall bound, $q$-ary two-symbol projection, prefix-shortening corollary, and exact rational parameter inequalities. Re-ran `scheduled_1212_windows.py` and `check_deletion_list_threshold.py` plus numerical optimization confirming $0.49867$ is optimal to five decimal places within Theorem 1. Made all $O(\eta)$ terms explicit ($C_1 = 2mD + 8mr/D + 4m + 7$) and sharpened Proposition 3 to $(3 - 2\sqrt{2})n/8$.
- **Standalone & formatting check:** Drafted clean standalone *IEEEtran* manuscript with zero repository leakage and exact outward rounding.

### Round 2 (2026-12-12, independent fresh-context adversarial referee)
- **Line-by-line mathematical audit:** Independently checked every definition, lemma, proposition, theorem, corollary, quantifier, boundary case, and Appendix A derivation from scratch; independently re-verified exact rational inequalities for $2 \le j \le 100$ (Python `fractions.Fraction`), numerical optimization of Remark 2, and re-ran both `scheduled_1212_windows.py` and `check_deletion_list_threshold.py`.
- **Substantive bugs caught & fixed in `main.tex` / `README.md`:**
  1. **Reversed contradiction implication in Section V & Proof of Theorem 1:** The draft assumed "no $j$ distinct words in $\mathcal{C}'$ share a common subsequence of length at least $(1+r)M$ (hence at least $(1+r)n/2$)". Because $M \ge n/2$ gives $(1+r)M \ge (1+r)n/2$, that implication was backwards—and the weaker $(1+r)M$ hypothesis does not satisfy Lemma 3(1), which requires no LCS $\ge (1+r)n/2$ to establish $U < rn \le 2rM$. Fixed both Section V and Proof of Theorem 1 to assume the true contradiction hypothesis "no $j$ distinct words share LCS $\ge (1+r)n/2$ (which, since $M \ge n/2$, also implies no $j$ distinct words share LCS $\ge (1+r)M$)", and to conclude $> (1+r)M \ge (1+r)n/2$.
  2. **Broken $j \ge 4$ inequality chains in Proof of Theorem 2 & Appendix A:** Theorem 2 wrote "$(2j+3)j \le 27 < 324 \le (2j^2)^2 \le (2j^2)^{j-1}$" (false for $j \ge 4$, where $(2j+3)j > 27$), and Appendix A wrote "$(2j+3)(2j^2)^{1-j} \le 9/324 < 1/6 \le 1/(2j)$ for $j = 3$ and monotone decay in $j \ge 3$" (false since $1/(2j) < 1/6$ for $j \ge 4$). Replaced both with clean elementary bounds valid for all $j \ge 3$: $(2j+3)j \le 3j^2 < 4j^4 = (2j^2)^2 \le (2j^2)^{j-1}$ in Theorem 2, and $(2j+3)(2j^2)^{1-j} \le \frac{3j}{(2j^2)^2} = \frac{3}{4j^3} < \frac{1}{2j}$ in Appendix A. Also tightened the $C_1$ bound in Appendix A using $m \le 1/4$ and $D < 1$ ($C_1 < 9$, $\eta = \frac{mD}{8j(9+j)}$) so every step is transparent by inspection.
  3. **Internal inconsistency in Table I & order-of-magnitude precision:** Table I listed Guruswami–He–Li's $q$-ary bound as $\delta_q^* \le 1 - (1+\varepsilon_0)/q$, contradicting Section I and arXiv:2106.05250 ($1 - (1+2\varepsilon_0)/q$). Corrected Table I to $1 - (1+2\varepsilon_0)/q$. Corrected "order $10^{-40}$" for $10^{-36}/900 \approx 1.11 \times 10^{-39}$ to "order $10^{-39}$" across `main.tex` and `README.md` (preserving "more than $35$ orders of magnitude", as $0.00133 / (10^{-36}/900) \approx 1.2 \times 10^{36}$).
  4. **Edge-case and notation polish:** Explicitly defined $\delta_q^* := \delta_{q,1}^*$ in Section II and $\TV(Q, P) := \frac{1}{2}\|Q - P\|_1 = \sup_E |Q(E) - P(E)|$ in Proposition 1; replaced vague "since $P$ is large, $K \le P$" in Proposition 1 with the explicit deduction $K < 8/\eta \le P$ from (eq:dmax-def); explicitly handled the $N = 0$ case in Lemma 6(3).
- **Remaining core proofs verified sound:** Nested token-demand invariance (Lemma 1), Lipschitz estimate (Lemma 2), entropy-telescoping Pinsker regularity (Proposition 1), fine-cell accounting & phase averaging (Lemma 3), signature count $2^{(\log n)^{A_0}}$ (Lemma 4), continuous-measure Jensen direct matching (Proposition 2), deterministic leader-rotating spread invariant $\le \lfloor SB \rfloor$ and block net-excess accounting (Lemma 5), virtual clock block containment & nonnegative inter-event intervals & linearity of expectation without re-conditioning (Lemma 6 & Theorem 1), exact rational $j=2$ and $j\ge 3$ checks, asymptotic $\lim_{j\to\infty} j^2 \gamma_j^{1/j} = 1/2$, prefix shortening (Corollary 1), $q$-ary projection (Theorem 3), and shifted-alignment ceiling $\frac{3-2\sqrt{2}}{8}n$ (Proposition 3) all passed completely.
- **Standalone & BibTeX verification:** Zero repository leakage, 242-word single-paragraph abstract, 12/12 cited BibTeX entries complete and IEEE-abbreviated, clean `check_papers.py --compile adversarial-deletion-threshold --strict-bib` and `stamp_paper_dates.py --check`.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for `t-it-ready`:** Theorems 1–3, Corollary 1, Propositions 1–3, and Lemmas 1–6 are currently analytic proofs backed by exact rational arithmetic and finite regression tests, not yet formalized in Lean 4 (§1.6).
- **Primary-source journal check (non-blocking):** For Guruswami–He–Li (2023), the exact constant in the published journal version vs. arXiv v2 ($10^{-36}/900$) should be cross-checked if the final journal PDF is inspected directly; the manuscript carefully attributes $10^{-36}/900$ to the author version.

## Concrete Next Steps

1. Formalize the core combinatorial and probabilistic results (Lemmas 1–6, Propositions 1–3, Theorems 1–3, Corollary 1) in Lean 4 under `lean/InfoTheory/PaperProofs/` with standard-axiom guards (`lake build`, `lake env leanchecker`).
2. Run a final Paper-to-Lean correspondence verification pass matching every numbered theorem/lemma against unfolded Lean declarations before considering promotion to `t-it-ready`.
