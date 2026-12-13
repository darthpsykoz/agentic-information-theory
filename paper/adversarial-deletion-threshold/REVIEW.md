---
paper: adversarial-deletion-threshold
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 3
last_reviewed: 2026-12-13
verdict_summary: "Round 3 folded in a two-ended matching for pairs that improves the binary unique-decoding bound to delta* <= (165+4sqrt5)/356 < 0.488608 (gap > 0.01139, 8.57x the previous 0.00133) and the q-ary bound to 1-(1+r)/q with r=(13-4sqrt5)/178; an independent second check of the new all-subinterval regularity step and of the order of limits found no gap; mathematically sound Full-Paper advance held at major-update pending Lean 4 formalization (no numbered result is Lean-backed) and a fresh-context referee pass on the new Section VI."
next_steps: "(1) Fresh-context adversarial referee pass on the Round-3 manuscript, focused on Section VI (Lemma 7, Proposition 3, Lemmas 8-11, Proposition 4, proof of Theorem 2) and the revised Theorems 3-4/Corollary 1. (2) Formalize in Lean 4 under lean/InfoTheory/PaperProofs/ with standard-axiom and leanchecker verification, starting with the finite/combinatorial lemmas (Lemmas 1, 2, 7, the identities in Lemmas 9-11, Lemma 12) and then the asymptotic statements; final paper-to-Lean correspondence pass before any t-it-ready promotion."
tags: [coding-theory, deletion-codes, edit-distance, list-decoding, zero-rate-threshold, two-ended-matching]
---

# Peer Review & Editorial Ledger: `adversarial-deletion-threshold`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`). Round 3 (2026-12-13) folded in the two-ended pair bound after an independent second check of its regularity step and order of limits; held at `major-update` pending (i) a fresh-context adversarial referee pass on the Round-3 manuscript and (ii) Lean 4 formalization per §1.6.
- **Preprint category:** `Full-Paper Preprint`. Contribution-depth justification: a cohesive analytic framework (multi-progression token-demand regularity for sliding deficits — now in a middle-interval form and an all-subinterval multi-threshold form with a $\sqrt{\rho}$ density potential; maximal-scale deficit cutoff with variable reservations; a deterministic leader-rotating clock for $j \ge 3$ words; and a two-ended matching for pairs) that widens the binary unique-decoding gap below $1/2$ from $10^{-36}/900 \approx 1.11 \times 10^{-39}$ to $(13-4\sqrt5)/356 > 0.01139$ (more than 36 orders of magnitude), gives explicit fixed-list thresholds below $1/2$ and $1-1/q$ for every fixed $L$, and answers the Guruswami–He–Li list-size divergence question.
- **4-Axis Scores (`1–5`, Round 3, revision agent; to be re-scored by the next fresh-context referee):**
  - **Correctness & Rigor:** `4/5` (no gap found in the new Section VI after an independent re-derivation with explicit error terms; held below 5 because no numbered result is Lean-backed and Section VI has had one referee pass on its source argument plus this check, not yet a fresh-context pass on the manuscript text)
  - **Originality & Technical Novelty:** `5/5` (two-ended both-words-lead matching with all-subinterval multi-threshold regularity, in addition to the Round-2 mechanisms)
  - **Significance & Scope:** `5/5` (binary gap enlarged by a further factor 8.57 to $>0.0114$; $q$-ary unique-decoding thresholds $0.659072$ ($q=3$) and $0.744304$ ($q=4$); fixed-list thresholds for all $L$)
  - **Clarity, Conciseness & Exposition:** `4/5` (roadmap paragraph and explicit order-of-limits statement for Section VI; routine constants in Appendix B; but the manuscript is now 42 single-column pages and Section VI is dense)
- **Standalone compliance:** zero repository leakage (keyword scan of `main.tex` in Round 3: only the standard `\thanks`/Acknowledgment agent disclosure and "supplementary script" wording).
- **Build check (Round 3):** `python3 scripts/check_papers.py --compile adversarial-deletion-threshold` (and with `--strict-bib`) — 0 errors for this paper (0 undefined refs/citations, 0 overfull hboxes); `python3 scripts/stamp_paper_dates.py --check` — exit 0.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could press five concrete objections:
1. **Unfulfilled Lean 4 formalization gate (blocking here):** none of the 4 theorems, 1 corollary, 5 propositions, or 12 lemmas is formalized in Lean 4; under §1.6 the manuscript cannot be validated as `t-it-ready`.
2. **Unrefereed new core argument (blocking until the next pass):** Theorem 2 rests on Section VI (all-subinterval regularity, two-ended matching, block lemma). Its source argument had one fresh-context referee pass and the Round-3 independent check recorded below, but the manuscript text of Section VI has not yet been refereed in fresh context.
3. **Wide remaining gap to $\sqrt{2}-1$:** the open interval is now $(\sqrt2-1, 0.488608)$. Both alignments use one deficit scale per block, and a float scan (Remark 2, not a proof) suggests that the two-ended argument cannot go much beyond $r \approx 0.0228$ by retuning the cutoff alone.
4. **Quasipolynomial code-size bounds:** like Guruswami–He–Li, the entropy telescoping produces $2^{(\log n)^{A}}$ bounds, and for $L=1$ the exponent $A(\delta)$ blows up as $\delta \downarrow \delta_1$ (the bound is stated for $\delta > \delta_1$ only).
5. **Slow list-size growth and borrowed $q$-ary reduction:** the list-size lower bound is sub-logarithmic in $1/\varepsilon$, the two-ended trick does not extend to $j \ge 3$ (open problem 2), and the $q$-ary extension reuses the GHL two-symbol projection.

**Assessment:** Objections 1–2 are blocking and keep the paper at `major-update`. Objections 3–5 are candidly stated in the manuscript (Section VIII, Remark 2) and do not undermine a Full Paper: the two-ended matching is a new, reusable mechanism that removes the follower-drift barrier quantified by Proposition 5, and it improves the best explicit unique-decoding bound by a further factor of about 8.5.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` (Round-3 numbering) | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Parametric multi-word LCS bound, single-ended clock) | Pending Lean formalization; local inequalities and finite virtual-clock checks in `attempts/edit-distance-code-capacity/code/scheduled_1212_windows.py` | `NONE` |
| Theorem 2 (Two-ended pair bound, $r_2 = (13-4\sqrt5)/178$) — **new in Round 3** | Pending Lean formalization; constants and finite mechanics in `code/two_ended_constants.py` | `NONE` |
| Theorem 3 (Binary thresholds: $\delta^* \le (165+4\sqrt5)/356 < 0.488608$; $j \ge 3$ margins; list-size divergence) — revised | Parameter inequalities for $3 \le j \le 100$ in exact arithmetic (`scheduled_1212_windows.py`); $L=1$ constants in `code/two_ended_constants.py`; asymptotic proof pending Lean | `NONE` |
| Corollary 1 (Prefix shortening $R_L(\delta) \le 1 - \delta/\delta_L$) — proof revised (limit $\delta' \downarrow \delta_L$) | Pending Lean formalization | `NONE` |
| Theorem 4 ($q$-ary thresholds, $\delta_q^* \le 1-(1+r_2)/q$) — revised | Pending Lean formalization; decimals for $q=3,4$ in `code/two_ended_constants.py` | `NONE` |
| Lemma 1 (Nested token-demand invariance) | Finite cases in `scheduled_1212_windows.py`; pending Lean | `NONE` |
| Lemma 2 (Lipschitz estimate, now for every threshold $c>0$ and all $w \le v$) — generalized | Exhaustive small-array check (913,240 cases) in `code/two_ended_constants.py`; pending Lean | `NONE` |
| Proposition 1 (Middle-interval sliding-deficit regularity) | Pending Lean formalization | `NONE` |
| Lemma 3 (Fine-cell accounting) | Finite cases in `scheduled_1212_windows.py`; pending Lean | `NONE` |
| Lemma 4 (Signature cardinality) | Pending Lean formalization | `NONE` |
| Proposition 2 (Direct-matching bound, clock) | Pending Lean formalization | `NONE` |
| Lemma 5 (Schedule spread invariant) | Finite clock tests; pending Lean | `NONE` |
| Lemma 6 (Virtual clock validity) | Finite clock tests; pending Lean | `NONE` |
| Lemma 7 (Threshold token-demand invariance) — **new** | Small-array check (216,300 full cells) in `code/two_ended_constants.py`; pending Lean | `NONE` |
| Proposition 3 (All-subinterval multi-threshold regularity) — **new** | Pending Lean formalization | `NONE` |
| Lemma 8 (Pair signature count) — **new** | Pending Lean formalization | `NONE` |
| Lemma 9 (Phase-averaged excess) — **new** | Pending Lean formalization | `NONE` |
| Lemma 10 (Direct matching within a block) — **new** | Pending Lean formalization | `NONE` |
| Lemma 11 (Two-ended matching) — **new** | Traversal mechanics and exact shortfall identity tested in `code/two_ended_constants.py`; pending Lean | `NONE` |
| Proposition 4 (Block lemma) — **new** | Pending Lean formalization | `NONE` |
| Proposition 5 (Ceiling of the single-ended clock for pairs; formerly Proposition 3) | Elementary AM–GM proof; pending Lean formalization | `NONE` |
| Lemma 12 (Scalar constants) — **new** | Exact $\mathbb{Q}(\sqrt5)$ identities and rational-bracket inequalities in `code/two_ended_constants.py` (Parts 1–3) | `NUMERIC` (items 2 and 4); `NONE` (items 1 and 3, analytic) |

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

### Round 3 (2026-12-13, revision agent `claude-opus-5-5`) — revision (two-ended pair bound)

**Source of the change.** An argument recorded in the internal attempt log (qary-adversarial-deletion-threshold, 2026-12-12, Claim 1; building on the edit-distance-code-capacity attempts of 2026-12-11 and 2026-12-12) strengthens the binary pair constant to $r = z_*^2/(1+2z_*^2) = (13-4\sqrt5)/178$, $z_* = (\sqrt5-1)/8$. A fresh-context referee report (2026-12-13, with `attempts/qary-adversarial-deletion-threshold/code/referee_r1e_check.py`) confirmed it and asked for a second independent pass on the all-subinterval regularity step and the order of limits. Per §1.2 the manuscript presents the argument as its own and credits no repository agent.

**Independent second check (done before any edit; not anchored on the referee report).** I re-derived the argument from the attempt text with explicit error terms, and I report the result as **no gap found**. Details:
1. *All-subinterval regularity (now Proposition 3).* Labels: for each threshold $c = p/q$ in a set $\Gamma$ of at most $l$ rationals and each progression $a \le 2l$, run the nested greedy pairing with $p$ demands per position and $q$ tokens per zero (integer version of "demand $c$ per unit"), and label a uniform (position, demand-copy) pair by its first pairing level. The invariance (unpaired demands in a width-$w$ cell $= q(cw-z)_+$) and the sandwich $F_{c,w}(U) \le c|U|\,\Pr(Y>\ell) \le F_{c,w}(U)+2cw$ hold exactly (Lemma 7). Two potentials telescope in steps of $l$ levels: the label entropy $H(X \mid D_d) \le 2l^2\log(2+\log P)$ (Pinsker: each TV-distant child costs $2\eta^2 2^{-l}$) and $\Psi_d = \sum_I (B/P)\sqrt{\rho_I} \in [0,1]$ (strict-concavity gap $\chi_l>0$ by compactness of $\{x \in [0,2^{l+1}]^{2^l}: \bar x \le 2, \max|x_i-\bar x| \ge \eta\}$; children of a block with $\rho \le 2$ have density $\le 2^{l+1}$). Hence a depth with exceptional width $\le P/l$ exists within $l(R(P)+1)$, $R(P)=O_l(\log\log P)$, so blocks number $(\log n)^{O_l(1)}$ and $B \to \infty$. On a non-exceptional block with $\rho\le2$ and any subinterval $J$: the union $U$ of whole children inside $J$ has a label law that is a mixture of child laws (TV $\le \eta$), and $|J\setminus U| < 2B/l$; this gives $|z(J)-\rho|J|| \le 7B/l$ and, at progression widths, $|F_{c,w}(J)-(|J|/B)F_{c,w}(I)| \le c(5B/l+2w)$; rounding $h$ down to a progression width with mantissa in $[l,2l)$ and the threshold-$c$ Lipschitz bound $c(h-w)+2(h-w)z/h$ (I checked it also holds when $h > |U|$) give $(5c+8)B/l + 3ch$, uniformly in $J \subseteq I$ and $1 \le h \le B$. I re-checked each constant.
2. *Points I tightened relative to the attempt.* (a) The block statement is proved with explicit class-common finite quantities $\mathcal H_\beta = \rho-1-\beta+F_{1+\beta,v}(I)/B$ (no subsequence extraction): $|X_\beta(w;Q) - |Q|\mathcal H_\beta| \le (34+5\beta)B/l + (8+4\beta)v$ for every $Q \subseteq I$, and $v < 110B/l$ whenever $x > -0.181$. (b) Concentration is needed only for the marked excess (Chebyshev over $\nu$ pieces), and on the failure event we output nothing; independence of the left/right randomness gives $\mathbb E[\mathrm{Len}_1 1_{G_1\cap G_2}] \ge \mathbb E[\mathrm{Len}_1 1_{G_1}] - B\Pr(G_2^c)$. (c) Reservations lie in $I$ for every skip on $G_1$, so the exact identity $\mathbb E[\Delta_C\mid\text{marks}] = h_C F_{1,h_C}(J_C)/(T+1)$ and the cutoff $F_{1,h}(I) < B/4$ ($h>v$) give shortfall $\le (1/4 + 1361/(\tau l))h_C$; $h_C < 337B/l$. (d) The closing step uses a finite grid of $k$ values (spacing $\xi=\theta/4$), $\beta=\theta/4$, $\tau=\theta/40$, $\nu \ge 1536/(\theta\tau^2)$, the reference point $y_2 = y-\theta/2$ with $k_2 = 1/(1-2y_2)$, and the tangent inequality at $y_2$; the margins are $1.73\theta$ available versus $0.84\theta$ needed. (e) The summation uses the remainder block explicitly and the exceptional loss $r$ per unit (not $1+r$).
3. *Order of limits (verified).* $\theta$ (target slack) $\to$ finite parameter set $(\xi,\beta,\tau,\nu,\mathcal K)$ $\to$ stage $l \ge \max(l_0(\theta), 8/\varepsilon)$, which fixes $\Gamma_l$, $\eta=1/l$, $2^l$ children, the class-count exponent $A_l^\circ = 2l^6 2^l+2$ and hence $A = A_l^\circ+1$ $\to$ $n$ (large enough for $P \ge P_0(l,\Gamma_l)$, $B \ge l$, and class size $\ge l$). The skip fraction $\tau$ is fixed before $l\to\infty$, which is what makes the $O(B/(\tau l))$ shortfall error vanish. Every $o(1)$ in the attempt corresponds to an explicit $O_{k,\beta,\tau,\nu}(1/l)$ or $O(1/(\nu\tau^2))$ term.
4. *Scope.* The two-ended trick is valid for pairs only; the clock (Theorem 1) is retained for $j \ge 3$. The $L=1$ size bound holds for $\delta > \delta_1$ with $A(\delta)$; I adjusted Theorems 3–4 and Corollary 1 accordingly (the corollary now passes to the limit $\delta' \downarrow \delta_L$, which also covers the endpoint).

**Changes to `main.tex`.**
- New Theorem 2 (two-ended pair bound) and definition $r_2 = (13-4\sqrt5)/178$ in Section II; new Section VI (Lemma 7, Proposition 3, Lemmas 8–11, Proposition 4, proof of Theorem 2) with a roadmap paragraph and an explicit order-of-limits sentence; new Appendix B (Lemma 12, scalar constants, analytic proof plus script).
- $F_{c,v}$ defined in Section II; Lemma 2 generalized to every threshold $c>0$ and all $w \le v$.
- Theorem 3 (formerly 2): $j \ge 3$ from Theorem 1; $L=1$ from Theorem 2, giving $\delta^* \le (165+4\sqrt5)/356 < 0.488608$, $\gamma_2 > 0.01139$; Table II row $L=1$ updated. Corollary 1 and Theorem 4 (formerly 3) revised; Theorem 4 now gives $\delta_q^* \le 1-(191-4\sqrt5)/(178q)$, $\delta_3^* < 0.659072$, $\delta_4^* < 0.744304$.
- The old $j=2$ instantiation of Theorem 1 ($r=133/50000$, $\delta^* \le 0.49867$) moved to Remark 2; the "optimal to five decimal places" remark was replaced by Remark 2 (single-ended vs two-ended; the cutoff scan is labelled as non-proof). Proposition 5 (formerly 3) retitled "Ceiling of the Single-Ended Clock for Pairs" and reframed as the barrier the two-ended matching removes; open problems rewritten (gap now $[\sqrt2-1, 0.488608]$; new open problem on two-ended matching for $j\ge3$).
- Abstract (235 words), Section I barriers (new barrier 3: follower drift), ingredients (new item 4), contributions, Table I, organization, Remark 1 updated; appendices switched to `\appendices` (A: exponents, now labelled for the single-ended pair parameters and $j\ge3$; B: scalars). Date line set to December 13, 2026.
- `README.md` plain-language summary updated; new `code/two_ended_constants.py` (exact $\mathbb Q(\sqrt5)$ identities, outward rounding with a $10^{-30}$ bracket of $\sqrt5$, scalar side conditions, exhaustive threshold-Lipschitz check (913,240 cases), threshold token-demand check (216,300 cells), two-ended traversal mechanics on 400 random blocks, exact shortfall identity, informational cutoff scan). Runs in about 15 s; all checks pass.

**Ledger.** The Paper-to-Lean map above is renumbered for Round 3. New results (Theorem 2, Lemmas 7–11, Propositions 3–4) are `NONE`; Lemma 12 items 2 and 4 are `NUMERIC` via `code/two_ended_constants.py`. No numbered result is `MATCH`.

**Literature.** No citation added or removed. The projection reduction is the one already logged for Guruswami–He–Li (arXiv:2106.05250v2, §1.1, Theorem 1.2); the Round-3 constants $0.659072$ and $0.744304$ are new consequences of it, not literature claims. Novelty relative to prior work rests on the Round-2 literature log and the referee's search; I did not run new literature searches in this round.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for `t-it-ready`:** all numbered results (Theorems 1–4, Corollary 1, Propositions 1–5, Lemmas 1–12) are analytic proofs backed by exact arithmetic and finite regression tests; none is formalized in Lean 4 (§1.6).
- **Blocking until the next pass:** Section VI and the revised Theorems 3–4/Corollary 1 need a fresh-context adversarial referee pass on the manuscript text.
- **Primary-source journal check (non-blocking):** for Guruswami–He–Li (2023), the constant $10^{-36}/900$ is attributed to the author version; cross-check the journal PDF if it becomes accessible.

## Concrete Next Steps

1. Fresh-context adversarial referee pass on the Round-3 manuscript (Section VI line by line, including the constants $110$, $337$, $1361$, $384$, the grid choice in Proposition 4, and the revised endpoint handling in Theorems 3–4 and Corollary 1).
2. Formalize in Lean 4 under `lean/InfoTheory/PaperProofs/` with standard-axiom guards (`lake build`, `lake env leanchecker`), starting with the finite statements (Lemmas 1, 2, 7, the identities inside Lemmas 9–11, Lemma 12), then Propositions 1–4 and Theorems 1–4.
3. Final Paper-to-Lean correspondence pass before considering promotion to `t-it-ready`.
