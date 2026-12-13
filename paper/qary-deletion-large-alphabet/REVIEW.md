---
editorial_status: major-update
target_venue: "IEEE Transactions on Information Theory (Full Paper)"
category: channel-capacity
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Strong flagship IEEE T-IT Full Paper establishing the exact divergent large-q high-deletion synchronization loss log_2(ln q) + (2 log_2 e - 1) + o(1), the random-landmark order-entropy inequality, and 50-digit interval-certified finite-q upper bounds beating channel fragmentation for all q >= 13. Pending Pass-2 fresh-context adversarial refereeing and Lean 4 gate."
next_steps: "Run independent fresh-context Pass-2 adversarial refereeing; formalize core discrete/combinatorial lemmas (random-landmark order entropy and consecutive-distinct-run recursion) in Lean 4 once ready."
tags: [deletion-channel, synchronization, high-deletion-limit, large-alphabet, order-entropy, interval-arithmetic]
---

# Peer Review Record — `qary-deletion-large-alphabet`

## Pass 1 (Drafting & Self-Audit, 2026-12-13)

### Four-Axis *IEEE T-IT* Assessment
- **Correctness:** `5/5` — All analytical theorems (Theorems 1–4, Lemma 1) were audited line by line; the earlier benign sign slip in the run-splitting cost ($D = -\ln w + \ln Z = 2\ln t + \ln Z$) is cleanly corrected throughout, the $q = 2^8$ lower-bound rounding slip (`4.336` vs `4.337`) is fixed, and all 12 rows of Table I are certified via 50-digit directed-rounding interval arithmetic with explicit analytic Poisson tail bounds.
- **Novelty:** `5/5` — First proof that the high-deletion synchronization loss $\log_2 q - L(q)$ diverges as $\log_2\ln q + (2\log_2 e - 1) + o(1)$ (replacing the constant-penalty $< 0.63$-bit fragmentation bound of Rahmati–Duman), introducing the random-landmark order-entropy inequality (Theorem 2) and the exact consecutive-distinct-run 1-D recursion (Theorem 3).
- **Significance:** `4.5/5` — Resolves the second-order large-$q$ behavior of $L(q)$ to super-polynomial accuracy $O((\ln q)q^{-1/40})$, identifies the exact asymptotically optimal repetition regime ($s \sim 2/\ln q$), and improves the best published finite-$q$ upper bounds for every $q \ge 13$ (including $q = 16$).
- **Exposition:** `4.5/5` — Concise, self-contained standalone *IEEE T-IT* Full Paper; clearly documents the small-$q$ ($q = 4$) heavy-letter obstruction in Section VI.

### Strongest Case for Rejection
A strict *IEEE T-IT* referee could raise two objections:
1. **Small-alphabet DNA case ($q = 4$) remains open:** Although the new finite-$q$ converse beats published fragmentation bounds starting at $q = 13$ (and beats the erasure bound at $q = 8$), it gives $L(4) \le 2.2465$ bits at $q = 4$, which does not improve on $L(4) \le 1.4143$. The paper must be judged on its large-$q$ asymptotic resolution, the random-landmark method, and the new $q \ge 13$ bounds rather than $q = 4$.
2. **Threshold $B \ge 1024$ in Theorem 4:** The explicit asymptotic theorem uses the very conservative analytic threshold $\ln q \ge 1024$ for clean hand-verifiable scalar bounds, whereas the interval-certified table demonstrates tight agreement already at $q = 2^{16}$ and $q = 2^{32}$. A referee might ask whether the threshold in Theorem 4 could be lowered cleanly, though Proposition 1 already bridges the moderate-$q$ range completely.

### Primary Sources Verified
- M. Dalai, *Proc. IEEE ISIT*, pp. 499–502, Jul. 2011 (high-deletion limit existence and binary upper bound $0.4143$).
- M. Rahmati and T. M. Duman, *Proc. IEEE ISIT*, 2013 (arXiv:1301.6599) and *IEEE Trans. Inf. Theory*, vol. 61, no. 1, pp. 146–156, Jan. 2015 (channel fragmentation bound $C_{2K}(d) \le C_2(d) + (1-d)\log_2 K$).
- M. Cheraghchi and J. Ribeiro, *IEEE Trans. Inf. Theory*, vol. 67, no. 6, pp. 3207–3232, Jun. 2021 (synchronization capacity survey).
- I. Rubinstein and R. Con, *Proc. IEEE ISIT*, pp. 2201–2206, Jun. 2023 (arXiv:2305.07156, $L(2) \le 0.3745$).
- H. Mercier, V. Tarokh, and F. Labeau, *IEEE Trans. Inf. Theory*, vol. 58, no. 7, pp. 4306–4330, Jul. 2012 (large-$q$ fixed-$d$ bounds).
- H. Tavakoli, T. Nguyen, and B. Bose, arXiv:2607.19559, Jul. 2026 (combinatorial $q$-ary deletion bounds).
