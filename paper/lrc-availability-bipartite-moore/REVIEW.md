---
paper: lrc-availability-bipartite-moore
editorial_status: major-update
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 1
last_reviewed: 2026-12-13
human_contributors: []
verdict_summary: "Breaks the t <= r barrier at k = r + 1 for arbitrary t >= 2 via an explicit cyclic-subgroup determinant curve matching D = d_TBF, sharpens the odd-j girth converse to the exact bipartite Moore bound (proved tight to the single coordinate at t = 2, j = 3 via K_{r+1, r+1}), shrinks finite-length switching thresholds by 50x to >10^6x, and characterizes exact k_max(n, 2, 2) for all n >= 1; held at major-update pending Pass-2 fresh-context referee audit, journal-version check of Kruglik–Nazirkhanova–Frolov (2019), and §1.6 Lean 4 formalization."
next_steps: "Run fresh-context Pass-2 adversarial referee audit; verify journal text of Kruglik–Nazirkhanova–Frolov (2019) and Cai–Miao–Schwartz–Tang (2020) against Theorems 1 and 4; formalize Theorems 1-4 in Lean 4 when the formalization phase opens."
tags: [locally-recoverable-codes, availability, minimum-distance, bipartite-moore-bound, cyclic-subgroup, high-girth-switching]
---

# Peer Review & Editorial Ledger: `lrc-availability-bipartite-moore`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`)
- **Preprint category:** `Full-Paper Preprint` — synthesizes four cohesive finite-length advances on LRCs with availability: breaking the $t \le r$ barrier at $k = r + 1$ for arbitrary $t \ge 2$ via a cyclic-subgroup determinant curve, sharpening the odd-$j$ girth converse to the exact bipartite Moore bound $B^*(r, t, j)$ with single-coordinate tightness at $t = 2, j = 3$ via $K_{r+1, r+1}$, exponentially sharpening finite-length achievability for $2 \le t \le r$ via biregular switching and odd/even violator trees, and determining exact $k_{\max}(n, 2, 2)$ for all $n \ge 1$.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `4/5` (mathematically `5/5` — all four main theorems, edge cases including $j = 1$, zero coordinates, and determinant sign verified line-by-line, and `verify_lrc_bounds.py` passed all 4 verification suites; calibrated to `4/5` pending Pass-2 fresh-context referee audit, full journal-version priority check, and §1.6 Lean 4 formalization).
  - **Originality & Technical Novelty:** `4.5/5` — the cyclic-subgroup determinant curve breaking $t \le r$ at $k = r + 1$ for arbitrary $t \ge 2$, the check-rooted odd-$j$ bipartite Moore bound with exact $K_{r+1, r+1}$ tightness, and the biregular switching + odd/even violator tree improvements are genuinely original finite-length constructions and converses.
  - **Significance & Scope:** `4.5/5` — resolves exact large-field distance in major open finite-length regimes (including arbitrary $t > r$ at $k = r + 1$ and exact Moore tightness at $t = 2, j = 3$) with concrete threshold reductions up to $>10^6\times$.
  - **Clarity, Conciseness & Exposition:** `4.5/5` — clean standalone *IEEE T-IT* exposition with reusable common converse (Prop. 1), factored Hall-deficiency completion (Lemma 1), quantitative overview and threshold comparison tables, and zero repository leakage; awaits Pass-2 polish.
- **Standalone compliance:** Zero codebase/catalog leakage verified (`scripts/check_papers.py`).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could argue that: (i) the arbitrary-$t$ ($t > r$) construction in Theorem 1 only covers dimension $k = r + 1$ (leaving $k > r + 1$ with $t > r$ open); (ii) the $r = t = 2$ rate ceiling $R \le 1/2$ and $K_4$ block codes are already familiar in the graphic/availability LRC literature (Tamo–Barg–Frolov 2016, Balaji–Kumar 2017, Kruglik–Nazirkhanova–Frolov 2019), so Theorem 4 alone is incremental; and (iii) the large-field switching thresholds in Theorem 3 remain exponential in $h$ and still leave a quadratic exponent gap to $B^*(r, t, j)$. Rebuttal: Theorem 4 is explicitly framed as a concise finite-length integer refinement ($6 \nmid n$ drop to $\lfloor(n-1)/2\rfloor$ plus $K_4$ uniqueness) of known asymptotic $R \le 1/2$ bounds derived as an immediate dividend of Lemma 2; the paper's core weight rests on Theorems 1–3 together—breaking the $t \le r$ barrier via an explicit zero-sum cyclic-subgroup determinant curve, proving the sharp odd-$j$ bipartite Moore converse is exact to the single coordinate at $n = (r+1)^2$ for all $r \ge 2$, and cutting finite-length switching thresholds by up to six orders of magnitude.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Proposition 1 (Local-check component bound & common converse) | Analytic proof (Sec. II); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Lemma 1 (Hall-deficiency generic parity-check completion) | Analytic proof (Sec. II); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Proposition 2 (MDS regime $2 \le k \le r$) | Analytic proof (Sec. III); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Theorem 1 (Cyclic-subgroup curve at $k = r+1$, arbitrary $t \ge 2$) | Analytic proof (Sec. III) + finite-field tests in `attempts/lrc-availability-distance/code/verify_lrc_bounds.py` | `NONE` (pending Lean phase) |
| Lemma 2 ($K_4$-block classification of $(r=2, v=2m)$ components) | Analytic proof (Sec. IV); Pending (Lean phase deferred) | `NONE` (pending Lean phase) |
| Theorem 2 (Odd-$j$ bipartite Moore converse & $K_{r+1, r+1}$ tightness) | Analytic proof (Sec. IV) + exhaustive $\F_2$/$\F_{1009}$ checks in `attempts/lrc-availability-distance/code/verify_lrc_bounds.py` | `NONE` (pending Lean phase) |
| Theorem 3 (Biregular switching & odd/even violator-tree achievability) | Analytic proof (Sec. V) + 252-tuple check in `attempts/lrc-availability-distance/code/verify_lrc_bounds.py` | `NONE` (pending Lean phase) |
| Theorem 4 (Exact $k_{\max}(n, 2, 2)$ for all $n \ge 1$) | Analytic proof (Sec. VI) + block check in `attempts/lrc-availability-distance/code/verify_lrc_bounds.py` | `NONE` (pending Lean phase) |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Tamo, Barg, & Frolov (2016) | arXiv preprint `arXiv:1506.07196` + published *IEEE T-IT* 62(6):3070--3083 metadata | `https://arxiv.org/pdf/1506.07196` | §II Eq. (10) ($d_{\mathrm{TBF}}$), Theorem A (14), asymptotic rate bound |
| Kruglik, Nazirkhanova, & Frolov (2019) | arXiv preprint `arXiv:1702.01314` + published *IEEE T-IT* 65(7):4156--4166 metadata (paywalled journal body not directly accessed) | `https://arxiv.org/pdf/1702.01314` | Theorem 2, Corollary 1 ($d \le D$), Theorem 3, §IV |
| Balaji & Kumar (2017) | arXiv preprint `arXiv:1611.00159` + IEEE ISIT 2017 pp. 3155--3159 metadata | `https://arxiv.org/pdf/1611.00159` | Eqs. (43)--(50) (dual generalized weights, availability rate/distance bounds) |
| Prakash, Lalitha, & Kumar (2014) | arXiv preprint `arXiv:1401.2422` + IEEE ISIT 2014 pp. 1962--1966 metadata | `https://arxiv.org/pdf/1401.2422` | §VI Eqs. (18)--(19) (Turán-graph constructions) |
| Gopalan et al. (2012), Tamo & Barg (2014), Wang & Zhang (2014), Cadambe & Mazumdar (2015), Wang–Zhang–Liu (2015), Rawat et al. (2016), Cai et al. (2020) | Published IEEE T-IT / ISIT bibliographic records verified | Standard bibliographic records | Foundational LRC and availability definitions and context |

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting & self-audit)
- **Mathematical correctness:** Verified all proofs line-by-line, explicitly including the 3-line Vandermonde determinant factorization sign $(-1)^k \cdot (-1)^{k-1} = -1$ in Theorem 1, the universal 2-line proof of $U_{\min}(r, h) \le 2\sum_{i=0}^{h-1} q^i$ in Theorem 3, and the factored Hall-deficiency completion lemma (Lemma 1). Re-ran `verify_lrc_bounds.py` (`ALL LRC-AVAILABILITY VERIFICATIONS PASSED`).
- **Literature & attribution:** Caught and corrected the full published citation of Kruglik, Nazirkhanova, and Frolov (*IEEE Trans. Inf. Theory*, vol. 65, no. 7, pp. 4156–4166, Jul. 2019), and carefully positioned Theorem 4 relative to prior asymptotic $r = t = 2$ rate bounds ($R \le 1/2$).
- **Standalone & Agentic T-IT formatting check:** Verified single-column `IEEEtran`, `\thispagestyle{plain}`, `PAPER-DATE`, `\thanks` metadata, verbatim Alphabet Inc. disclaimer, abstract $\le 250$ words with zero forbidden tokens, and zero uncited BibTeX entries.

## Concrete Next Steps

1. Run a fresh-context Pass-2 adversarial referee audit.
2. Verify the published journal version of Kruglik–Nazirkhanova–Frolov (2019) and Cai–Miao–Schwartz–Tang (2020) if accessible via open institutional copies (optional non-blocking note per §1.3).
3. Formalize Propositions 1–2, Lemmas 1–2, and Theorems 1–4 in Lean 4 when the formalization phase opens.
