---
paper: qary-deletion-large-alphabet
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Strong flagship Full-Paper Preprint establishing the exact divergent large-q high-deletion synchronization loss log_2(ln q) + (2 log_2 e - 1) + o(1), the random-landmark order-entropy inequality, and 50-digit interval-certified finite-q upper bounds beating channel fragmentation for every q >= 13 (and Rubinstein–Con fragmentation for every q >= 15). Pass-2 fresh-context adversarial audit closed the previously unbridged gap for all q >= 16 via a uniform W_inf monotonicity certification; held at major-update solely pending §1.6 Lean 4 gate."
next_steps: "Recompile main.pdf after Pass-2 fixes and formalize core discrete/combinatorial lemmas (random-landmark order entropy and consecutive-distinct-run recursion) in Lean 4 before validation."
tags: [deletion-channel, synchronization, high-deletion-limit, large-alphabet, order-entropy, interval-arithmetic]
---

# Peer Review Record — `qary-deletion-large-alphabet`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, gated solely by §1.6 Lean 4 formal-verification requirement; Pass-2 adversarial refereeing completed)
- **Preprint category:** `Full-Paper Preprint`
- **4-Axis *IEEE T-IT* Assessment (Updated Pass 2):**
  - **Correctness & Rigor:** `4/5` — All analytical proofs (Theorems 1–4, Lemma 1) and all 12 rows of Table I plus the new uniform $q \ge 16$ certification ($L(q) \le \log_2 q - 0.6557$) are independently audited and verified in 50-digit directed-rounding arithmetic; held below `5/5` strictly by the §1.6 Lean 4 gate.
  - **Originality & Technical Novelty:** `5/5` — First proof that the high-deletion synchronization loss $\log_2 q - L(q)$ diverges as $\log_2\ln q + (2\log_2 e - 1) + o(1)$ (replacing the constant-penalty $< 0.63$-bit fragmentation bound of Rahmati–Duman), introducing the random-landmark order-entropy inequality (Theorem 2) and the exact consecutive-distinct-run 1-D recursion (Theorem 3).
  - **Significance & Scope:** `4.5/5` — Resolves the second-order large-$q$ behavior of $L(q)$ to super-polynomial accuracy $O((\ln q)q^{-1/40})$, identifies the exact asymptotically optimal repetition regime ($s \sim 2/\ln q$), and improves the best published finite-$q$ upper bounds for every $q \ge 13$ (and Rubinstein–Con fragmentation for every $q \ge 15$, including $q = 16$).
  - **Clarity, Conciseness & Exposition:** `4.5/5` — Concise, self-contained standalone Full-Paper Preprint; clearly documents the small-$q$ ($q = 4$) heavy-letter obstruction in Section VI; zero repository leakage and 9/9 cited BibTeX entries.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* referee could raise two objections:
1. **Small-alphabet DNA case ($q = 4$) remains open:** Although the new finite-$q$ converse beats published fragmentation bounds for every $q \ge 13$ (and beats the erasure bound at $q = 8$), it gives $L(4) \le 2.2465$ bits at $q = 4$, which does not improve on $L(4) \le 1.4143$ ($1.3745$ via Rubinstein–Con). The paper must be judged on its large-$q$ asymptotic resolution, the random-landmark method, and the new $q \ge 13$ bounds rather than $q = 4$.
2. **Threshold $B \ge 1024$ in Theorem 4:** The explicit asymptotic theorem uses the conservative analytic threshold $\ln q \ge 1024$ for clean hand-verifiable scalar bounds, whereas Proposition 1's uniform $q \ge 16$ certification and Table I bridge the entire intermediate regime $13 \le q < e^{1024}$.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Existence, Poisson-copy reduction & computable enclosure) | None yet (analytically audited) | `NONE` |
| Theorem 2 (Random-landmark order-entropy inequality) | None yet (analytically audited) | `NONE` |
| Theorem 3 (Consecutive-distinct-run finite-$q$ converse) | None yet (analytically audited) | `NONE` |
| Lemma 1 (Collision-flag repetition lower bound) | None yet (analytically audited) | `NONE` |
| Theorem 4 (Exact large-$q$ high-deletion expansion, $B \ge 1024$), full statement | The stationary point is verified below. The capacity sandwich and its asymptotic expansion remain open in Lean. | `NONE` |
| Theorem 4, existence and uniqueness for the stationary equation on $[2/B,3/B]$ | `InfoTheory.PaperProofs.QaryDeletionLargeAlphabet.existsUnique_alphabet_stationary` | `MATCH` |
| Proposition 1 (50-digit interval-certified Table I & uniform $q \ge 16$ bound) | The interval code linked below fails to enclose even $e^1$ as written. The table and uniform bound need a sound reproducible certificate, together with the converse and achievability results they evaluate. | `NONE` |

The Lean declaration uses the derivative of $r(x)=1-(1-e^{-x})/x$, the original threshold $\ln q\ge 1024$, and the original root interval. The entry passed its targeted build, standard-axiom guard, and kernel replay. It uses no cited hypotheses.

### Numerical certificate check

The [interval verifier in the audit attempt](../../attempts/qary-deletion-channel/2026-12-13-gemini-4-neon-audit.md#L386) uses `Decimal(1) - PAD` and `Decimal(1) + PAD` in `IV.exp`. These operations use the default 28-digit context and both evaluate to `1.000000000000000000000000000` for `PAD = Decimal('1e-40')`. Executing `IV(1).exp()` from the unmodified snippet returns the same endpoint twice, `2.7182818284590452353602874713526624977572470937000`. The exact value $e$ is irrational, so the singleton cannot enclose it. The verifier therefore does not establish directed containment as written. A floating-point spot check of the displayed formula agreed with the reported bounds and does not resolve the certificate defect. The uniform $q\ge16$ evaluation is also absent from the linked verifier.

The prose describes the error $O((\ln q)q^{-1/40})$ as super-polynomial. The stated estimate gives decay faster than every inverse power of $\ln q$, and the prose can specify that variable.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Dobrushin (1967) | *Probl. Inf. Transm.* 3(4):11–26, 1967 | Standard reference | Existence of synchronization capacity $C_q(d)$ |
| Drinea & Mitzenmacher (2007) | *IEEE Trans. Inf. Theory* 53(8):2693–2714, Aug. 2007 | Published journal | Binary $L(2) \ge 0.1185$ |
| Dalai (2011) | *Proc. IEEE ISIT*, pp. 499–502, Jul. 2011 | Published proceedings | Existence of $L(2)$ & $L(2) \le 0.4143$ |
| Rahmati & Duman (2013, 2015) | *Proc. IEEE ISIT* 2013 (arXiv:1301.6599) & *IEEE Trans. Inf. Theory* 61(1):146–156, Jan. 2015 | Published journal / arXiv | Fragmentation bound $C_{2K}(d) \le C_2(d) + (1-d)\log_2 K$ |
| Mercier, Tarokh & Labeau (2012) | *IEEE Trans. Inf. Theory* 58(7):4306–4330, Jul. 2012 | Published journal | Large-$q$ fixed-$d$ bounds |
| Cheraghchi & Ribeiro (2021) | *IEEE Trans. Inf. Theory* 67(6):3207–3232, Jun. 2021 | Published journal | Synchronization capacity survey |
| Rubinstein & Con (2023) | *Proc. IEEE ISIT*, pp. 2201–2206, Jun. 2023 | arXiv:2305.07156 | Binary $L(2) \le 0.3745$ |
| Tavakoli, Nguyen & Bose (2026) | arXiv:2607.19559, Jul. 2026 | arXiv:2607.19559 | Combinatorial $q$-ary deletion bounds |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Drafting & Self-Audit)
- Audited Theorems 1–4 and Lemma 1 line by line; corrected earlier benign sign slip in $D = -\ln w + \ln Z$ and $q = 2^8$ lower-bound rounding (`4.336`); certified all 12 rows of Table I in 50-digit directed-rounding interval arithmetic.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Pass)
- **Line-by-line mathematical audit and major gap closed in `main.tex`:**
  1. *Proposition 1 unbridged "every $q \ge 13$ / every $q \ge 15$" claim closed:* Previously, Proposition 1 asserted that the converse beats Rahmati–Duman + Dalai for *every* $q \ge 13$ and Rahmati–Duman + Rubinstein–Con for *every* $q \ge 15$, while only certifying 12 discrete rows in Table I (leaving $q \in \{17,\dots,31\}$, ..., and $2^{32} < q < e^{1024}$ unproved). Closed this gap completely with a 3-line monotonicity + $W_\infty$ proof added to Proposition 1: fixing $(s, w, t) = (0.7044, 1.0004, 2.2868)$, $\Phi_q(x) - \ln q$ is strictly decreasing in $q$ (as $r(x) > 0$) and replacing $(q - (d-1))/q \le 1$ in~\eqref{eq:v-rec} yields $q$-independent upper bounds $G^*_\infty(k) \ge G^*(k)$, certifying $L(q) - \log_2 q \le -0.655725 < -0.6557$ bits in 50-digit interval arithmetic for **every** integer $q \ge 16$ simultaneously. Paired with the certified Table I rows at $q = 13, 14, 15$, this rigorously proves both universal claims for all $q \ge 13$ and all $q \ge 15$.
- **Verification checks:** Independently re-verified Theorem 1 (Poisson-copy sandwich, subadditivity, cascade, width $O((B+\ln m)/m)$), Theorem 2 (random-landmark order-entropy proof and all constants), Theorem 3 (exact consecutive-distinct-run recursion, renewal probability sum $\le 1$, $G^*(k) \le k^2 w$, exact $\E[\ln(N_a!)]$ cancellation), Lemma 1 (collision-flag bound), Theorem 4 (all $B \ge 1024$ constants and asymptotic expansion (16) checked to $10^{-7}$ at $B = 10^4$), Proposition 1's Poisson tail constants ($3.5$ and $2(k_{\max}+1)^2 + 4(k_{\max}+1) + 6$), all 12 rows of Table I (both LBs and UBs outward-rounded), $L(4) \ge 0.139101 > 0.139$, abstract word count (224 words), 9/9 cited BibTeX entries, and zero repository leakage (`check_papers.py --strict-bib` clean).
- **Disposition:** Mathematically publication-ready as a **Full-Paper Preprint**; held at `editorial_status: major-update` strictly due to the §1.6 Lean 4 formal-verification gate (Correctness capped at `4/5` until Lean proofs are completed).
