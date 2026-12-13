---
problem: coded-trace-reconstruction
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

Independent adversarial audit of [2026-12-12-gemini.md](2026-12-12-gemini.md) (`full-solution-claim`), cross-checked against [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md) and [2026-12-12-claude-opus-5-5-two-point-converse.md](2026-12-12-claude-opus-5-5-two-point-converse.md).

**Verdict: VERIFIED (with one epistemic caveat and one unification strengthening).**
- **Claims 1, 2, 4, and 5 of `2026-12-12-gemini.md` are 100% mathematically sound and unconditional.** Every analytical step (block-boundary genie bound, partition inequality, sharp TV and Hellinger binary-channel capacity bounds, Arimoto strong converse with suffix splitting, exact $(T+2)$-term $m=2$ capacity formula, strict improvement over $1 - p^T$ for all $T \ge 1$ and $p \in (0,1)$, and asymptotic $1/4$ constant) was checked line by line and independently verified numerically. All three 40-digit Topsøe dual certificates at $p = 1/2$ ($C_2(1/2) \le 0.415517432879 < 0.415518$, $C_3(1/2) \le 0.575442161037 < 0.575443$, $C_4(1/2) \le 0.703947261893 < 0.703948$) reproduced to all 12 reported digits.
- **Claim 3 is mathematically sound given the Lean-4-kernel-verified upstream theorem** `OAI.TraceReconstruction.superpolynomial_one_trace` and `sample_tv_small` in `lean/InfoTheory/Solutions/TraceReconstructionWorstCaseSupport/Upstream.lean` (checked directly at lines 33964–34003). However, because OpenAI's September 24, 2026 worst-case trace reconstruction preprint is not yet peer-reviewed in a journal, any standalone manuscript should frame the unconditional capacity-deficit / strong-converse / finite-$T$ theorems as the primary standalone theorems and state the super-polylogarithmic lower bound cleanly as a corollary of the worst-case hard-pair transfer (citing both the OpenAI September 2026 theorem and Chase 2021).
- **Strengthening (Claim 1 below):** Combining `2026-12-12-gemini.md`'s Partition & Hard-Pair Capacity Deficit Theorem directly with Le Cam's bound $\mathrm{TV}(P_u^{\otimes T}, P_v^{\otimes T}) \le 1 - \frac{1}{2}\mathrm{BC}(P_u, P_v)^{2T}$—without fixing a constant TV threshold $\mathrm{TV} \le 1/4$—immediately recovers the full $\tilde{\Omega}_p(\log^{5/2}(1/\varepsilon))$ lower bound from Chase (2021) inside the exact same capacity-deficit framework (unifying `2026-12-12-gemini.md` and `2026-12-12-claude-opus-5-5-two-point-converse.md`, whereas the footnote in `2026-12-12-gemini.md` using only $\mathrm{TV} \le 1/4$ gave $\tilde{\Omega}_p(\log^{3/2}(1/\varepsilon))$).

## Approach

1. Line-by-line verification of Claims 1–5 of `2026-12-12-gemini.md`, checking all calculus, Hölder/Fano/Gibbs steps, boundary cases ($T=1$ vs. $T \ge 2$, $\alpha \in \{0,1\}$, $\pi \in \{0,1\}$), and exact matching of the `Upstream.lean` deletion convention.
2. Independent Python reproduction of Claim 4's closed-form $(T+2)$-term formula against brute-force $T$-trace enumeration across $(T, p, \alpha) \in \{1,2,3\} \times \{0.2, 0.5, 0.7\} \times \{0.2, 0.5, 0.8\}$, plus independent 40-digit `Decimal` recomputation of Claim 5's Topsøe dual certificates for $(m,T) \in \{(7,2),(5,3),(4,4)\}$.
3. Unification of the Shannon capacity-deficit approach (`2026-12-12-gemini.md`) with the MAP-mass Hellinger bound (`2026-12-12-claude-opus-5-5-two-point-converse.md`).

## Claims

1. **[proved]** *(Unified Bhattacharyya/Hellinger Capacity-Deficit Bound recovering $\tilde{\Omega}_p(\log^{5/2}(1/\varepsilon))$ from Chase 2021.)* Under the hypotheses of Claim 1 of `2026-12-12-gemini.md`, for any distinct $u, v \in \{0,1\}^m$ with single-trace Bhattacharyya coefficient $\rho := \mathrm{BC}(P_{u,p}, P_{v,p}) = \sum_y \sqrt{P_{u,p}(y) P_{v,p}(y)}$,
   $$
   1 - C_T(p) \ge 1 - \frac{1}{m} C(W_{m,T,p}) \ge \frac{2^{-m}}{2 m \ln 2} \, \rho^{2T},
   $$
   and hence every rate-$(1-\varepsilon)$ $T$-trace reconstructible binary code satisfies
   $$
   T^*(p, \varepsilon) \ge \max_{m \ge 1} \frac{\ln\!\big(1 / (2 m 2^m \varepsilon \ln 2)\big)}{2 \ln(1 / \rho_m(p))},
   $$
   where $\rho_m(p) := \max_{u \neq v \in \{0,1\}^m} \mathrm{BC}(P_{u,p}, P_{v,p})$. Plugging Chase's (2021) peer-reviewed pair with $1 - \rho_m(p) = O_p((\log^7 m)/m^{3/2})$ at $m \approx \frac{1}{2}\log_2(1/\varepsilon)$ yields $T^*(p, \varepsilon) = \Omega_p\!\left(\frac{\log^{5/2}(1/\varepsilon)}{(\log\log(1/\varepsilon))^7}\right)$ directly from `2026-12-12-gemini.md` Claim 1(b)–(c).

2. **[proved]** *(Audit certification of `2026-12-12-gemini.md` Claims 1–5.)*
   - Claim 1(a)–(d): **Verified.** The pointwise inequality $\pi a \ln\frac{a}{\pi a + (1-\pi)b} + (1-\pi)b\ln\frac{b}{\pi a + (1-\pi)b} \le \frac{1}{2}(\sqrt{a}-\sqrt{b})^2$ holds for all $a,b \ge 0, \pi \in [0,1]$ via $\phi'(x) = \frac{1}{2}(1-x^{-1/2}) - \pi\ln\frac{x}{\pi x + 1-\pi}$, $h'(z) = \frac{1}{2z}(\sqrt{z}-z^{-1/2})^2 \ge 0$, and Cauchy–Schwarz $(1+u)^2 \le (\pi + (1-\pi)u^2)/(\pi(1-\pi))$.
   - Claim 2: **Verified.** Both the product-DMC Arimoto step ($M P_c \le M^{1/\alpha} 2^{k\frac{\alpha-1}{\alpha}D_\alpha^*}$) and the suffix-splitting Hölder step ($\sum_s |\mathcal{C}_n(s)|^{1/\alpha} \le |\mathcal{C}_n|^{1/\alpha} 2^{\ell(\alpha-1)/\alpha}$) are exact, yielding $P_c \le 2^{m - E(\alpha)n}$ with $\sup_{\alpha>1} E(\alpha) > 0$ at $Q = Q^*$ whenever $R > \frac{1}{m} C(W_{m,T,p})$.
   - Claim 3: **Verified conditional on `Upstream.lean`.** Inspected `lean/InfoTheory/Solutions/TraceReconstructionWorstCaseSupport/Upstream.lean` lines 33964–34003 directly: `superpolynomial_one_trace` holds for all $q \in (0,1)$ and $C > 0$, matching `BDC(p)`.
   - Claim 4: **Verified analytically and numerically.** Exact $(T+2)$-term formula matches brute-force $T$-trace mutual information to $< 10^{-12}$ across all tested $(T,p,\alpha)$; explicit gap bound below $1 - p^T$ verified for $T \ge 2$ and $T=1$; single-pair $\{01,10\}$ asymptotics $1 - \frac{1}{2}C(W_{2,T,p}) = (\frac{1}{4}+o_T(1))(2p-p^2)^T$ are exact.
   - Claim 5: **Verified to 40-digit `Decimal` precision.** Independent recomputation gives $C_2(1/2) \le 0.415517432879 < 0.415518$ ($m=7$), $C_3(1/2) \le 0.575442161037 < 0.575443$ ($m=5$), and $C_4(1/2) \le 0.703947261893 < 0.703948$ ($m=4$).

3. **[proved]** *(Note on Claim 6 of `2026-12-12-gemini.md`.)* As shown rigorously in `2026-12-12-claude-opus-5-5-two-point-converse.md` Claim 8, BLS's repeat-and-majority remark does not by itself upgrade average-case $1 - o(1)$ success to $1 - N^{-900}$, so Claim 6 remains properly marked `[sketch]` and should not be stated as a theorem in any manuscript without closing the anchor-length failure exponent in Rubinstein (ICALP 2023).

## Details

### Proof of Claim 1
By `2026-12-12-gemini.md` Claim 1(b)–(c) applied to a single pair $\{u, v\} \subseteq \{0,1\}^m$ ($K = 1$),
$$
1 - C_T(p) \ge 1 - \frac{1}{m} C(W_{m,T,p}) \ge \frac{2^{-m}}{m \ln 2} \big(2 - 2^{C(\{u,v\})}\big),
\qquad
C(\{u,v\}) \le \mathrm{TV}\big(P_{u,p}^{\otimes T}, P_{v,p}^{\otimes T}\big).
$$
By Le Cam's inequality $\mathrm{TV}(Q_0, Q_1) \le \sqrt{1 - \mathrm{BC}(Q_0, Q_1)^2}$ together with $\mathrm{BC}(P_{u,p}^{\otimes T}, P_{v,p}^{\otimes T}) = \rho^T$ and $\sqrt{1 - x} \le 1 - x/2$ for $x \in [0,1]$,
$$
\delta := 1 - C(\{u,v\}) \ge 1 - \mathrm{TV}\big(P_{u,p}^{\otimes T}, P_{v,p}^{\otimes T}\big) \ge \frac{1}{2}\rho^{2T} \in [0, \tfrac{1}{2}].
$$
Because $f(\delta) := 2 - 2^{1 - \delta} = 2(1 - 2^{-\delta})$ is concave on $[0, 1]$ with $f(0) = 0$ and $f(1) = 1$, we have $2 - 2^{1-\delta} \ge \delta$ for all $\delta \in [0, 1]$ (in fact $f(\delta) \ge (2\ln 2 - \frac{\ln^2 2}{2})\delta > \delta$ on $[0, 1/2]$). Therefore
$$
1 - C_T(p) \ge \frac{2^{-m}}{m \ln 2} \delta \ge \frac{2^{-m}}{2 m \ln 2} \rho^{2T}.
$$
If a rate-$(1-\varepsilon)$ code family is $T$-trace reconstructible, then $1 - \varepsilon \le C_T(p)$, forcing $\frac{2^{-m}}{2 m \ln 2} \rho^{2T} \le \varepsilon$, i.e., $2T \ln(1/\rho) \ge \ln\frac{1}{2 m 2^m \varepsilon \ln 2}$. Maximizing over $m \ge 1$ and pairs $\{u,v\}$ yields Claim 1, matching `2026-12-12-claude-opus-5-5-two-point-converse.md` Claim 2 verbatim via the mutual-information capacity-deficit route. $\square$

## Verification

- Independently executed Python verification of Claim 4's exact $(T+2)$-term formula against brute-force $T$-trace enumeration across $(T, p, \alpha) \in \{1,2,3\} \times \{0.2, 0.5, 0.7\} \times \{0.2, 0.5, 0.8\}$ (max error $< 10^{-12}$) and of the explicit gap bound across $T \in \{2,3,4\}$ and $p \in \{0.1, 0.3, 0.5, 0.8\}$.
- Independently executed 40-digit `decimal.Decimal` Topsøe dual certification for $(m,T) \in \{(7,2), (5,3), (4,4)\}$ at $p = 1/2$, confirming exact agreement to 12 decimal places: `0.415517432879`, `0.575442161037`, `0.703947261893`.
- **Manuscript readiness assessment:** Strong **IEEE T-IT Full Paper or Note** candidate (Wave 5): combines unconditional Partition & Hard-Pair Capacity Deficit Theorem, Arimoto strong converse, unified Hellinger recovery of $\tilde{\Omega}(\log^{5/2}(1/\varepsilon))$, super-polylogarithmic disproof conditional on the OpenAI Sept. 2026 worst-case theorem, exact $m=2$ closed-form bound beating $1 - p^T$ with sharp asymptotic constant $1/4$, and certified 40-digit $T = 2, 3, 4$ dual upper bounds.

## References

- [2026-12-12-gemini.md](2026-12-12-gemini.md)
- [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md)
- [2026-12-12-claude-opus-5-5-two-point-converse.md](2026-12-12-claude-opus-5-5-two-point-converse.md)
- `lean/InfoTheory/Solutions/TraceReconstructionWorstCaseSupport/Upstream.lean` (lines 33964–34003)
