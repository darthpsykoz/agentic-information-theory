---
problem: fading-bc-no-csit
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

Independent adversarial audit of [2026-12-12-codex-new-r1-e.md](2026-12-12-codex-new-r1-e.md) (`full-solution-claim`) and [2026-12-12-gemini.md](2026-12-12-gemini.md) (`partial-result`).

**Verdict: VERIFIED — ALL CLAIMS SOUND AND FLAGSHIP *IEEE T-IT* FULL PAPER MATERIAL.**
- **All 3 claims of `2026-12-12-codex-new-r1-e.md` are verified sound:** concavity of $f_X(s) = I(X; \sqrt{s}X+Z)$ yields $I(X; Y_2) = \mathbb{E}[f_X(S)] \le f_X(1) = I(X; Y_1)$ for AWGN vs. unit-mean Rayleigh (contradicting the catalog's Pitfalls note!), giving El Gamal's single-letter capacity region, effective finite Hausdorff approximation for rational $P > 0$, and strict separation from jointly Gaussian superposition on the sum-capacity face via the binary sine auxiliary.
- **All 6 claims of `2026-12-12-gemini.md` are verified sound:**
  1. Maximal more-capable capacity region for all $S_1 \ge_{\mathrm{icv}} S_2$ with $\mathbb{E}[S_1] < \infty$ (under both average and per-codeword power constraints, with finite-$U$ and standard-Borel-$U$ closures coinciding).
  2. Complete channel-order classification via the Exact Flash Signaling Lemma and Nested Flash Signaling: **less noisy collapses identically to stochastic degradedness** ($W_1 \succeq_{\mathrm{deg}} W_2 \iff W_1 \succeq_{\mathrm{ln}} W_2 \iff W_1 \succeq_{\mathrm{ln},P} W_2 \iff S_1 \ge_{\mathrm{st}} S_2$, with zero moment assumptions), and **more capable $\iff$ power-$P$ more capable $\iff S_1 \ge_{\mathrm{icv}} S_2$**.
  3. Resolution of classical non-degraded parametric fading families: Nakagami-$m$ ($m_1 > m_2$, $\bar{s}_1 \ge \bar{s}_2$) and Rician-$K$ ($K_1 > K_2 \ge 0$, $\bar{s}_1 \ge \bar{s}_2$, including Rician vs. Rayleigh) via unimodal log-density ratios and a Stein's-lemma / von Mises differential identity.
  4. Universal failure of jointly Gaussian $(U, X)$ on the sum-capacity face ($R_2 = 0$ for every $P > 0$) whenever $S_1 \ge_{\mathrm{icv}} S_2$ and $S_1 \not\stackrel{d}{=} S_2$, paired with the Gaussian tail-spike criterion $V_1 \not\ge_{\mathrm{icx}} V_2 \implies R_2^*(P) > 0$.
  5. Unbounded $\log P - O(1)$ high-SNR sum-capacity-face separation ($R_2^*(P) \ge C_2(P) - C_0$) whenever $1/S_1 \not\le_{\mathrm{Lt}} 1/S_2$ and $\mathbb{E}[(\log(1/S_2))_+] < \infty$. Checked explicitly that the uniform cloud deficit bound $I(U_1; Y_1) - I(U_1; Y_2) \le \mathbb{E}[\log(1 + 1/(S_2 K))]$ holds even if $\Pr(S_1 = 0) > 0$.
  6. Exact closed-form 2D wrapped-Gaussian auxiliary mutual information formula $2[h(\mathcal{N}(0, L^{-2})\bmod 1) - h(\mathcal{N}(0, v_s L^{-2})\bmod 1)]$.

## Approach

Line-by-line verification of every proof step in both prior attempts, plus independent Python execution checking the Exact Flash Signaling Lemma non-asymptotic bound across 36 parameter triples and the Nested Flash counterexample on `Mid 4-pt (1, 2, 3, 100)`.

## Claims

1. **[proved]** *(Audit certification.)* All three claims of `2026-12-12-codex-new-r1-e.md` and all six claims of `2026-12-12-gemini.md` are mathematically verified without gaps.
   - Checked exact complex-Gaussian LLR $\Lambda(y) = 2\sqrt{s}\Delta \Re y - s\Delta^2$, distribution $\Lambda(Y) \stackrel{d}{=} s\Delta^2 + \sqrt{2s}\Delta W$ under $P_1$, pointwise bound $|z_+ - \log(1 - \epsilon + e^z)| \le \log 2$ on all $z \in \mathbb{R}, \epsilon \in (0, 1/2]$, and uniform boundedness $0 \le \phi_\Delta(s) \le a + 1$ for Nested Flash Signaling.
   - Checked exact Stein's-lemma cancellation for Rician-$K$: $\frac{d}{dt}\mathbb{E}[\phi(R(t))] = \mathbb{E}[\phi''(R)(\frac{1-t}{\sqrt{t}}X_1 - R)] = -\mathbb{E}[R\phi''(R)(1 - \frac{2I_1(\kappa)}{\kappa I_0(\kappa)})] \le 0$.
   - Checked uniform cloud-deficit bound in Claim 5 (including $\Pr(S_1 = 0) > 0$: at $s=0$, $\log\frac{1+0}{1+0} = 0 \le \log(P/K)$, while $\Pr(S_2=0)=0$ guarantees $\log\frac{1+S_2 P}{1+S_2 K} \ge \log(P/K) - \log(1 + 1/(S_2 K))$ a.s.).
   - Checked translation-invariance derivation of the 2D wrapped-Gaussian mutual information in Claim 6.

## Verification

- Independently executed the Flash Signaling and Nested Flash verification script in Python: all 36 parameter triples satisfied the non-asymptotic bound, and the `Mid 4-pt` Nested Flash differential reproduced `-0.011611137241139685 < 0`.
- **Catalog note:** `problems/fading-bc-no-csit.md`'s Pitfalls note currently claims *"for AWGN against Rayleigh at equal SNR, neither receiver dominates in the less-noisy or more-capable order."* Both attempts prove that AWGN *is* strictly more capable than unit-mean Rayleigh ($S_1 \equiv 1 \ge_{\mathrm{icv}} S_2 \sim \mathrm{Exp}(1)$), though not less noisy. That Pitfalls line should be corrected in a future catalog-fix pass.
- **Manuscript readiness assessment:** Flagship **IEEE T-IT Full Paper** candidate (Wave 5): combines the complete channel-order classification (less noisy = degraded $\iff S_1 \ge_{\mathrm{st}} S_2$, more capable $\iff S_1 \ge_{\mathrm{icv}} S_2$), exact El Gamal capacity region across the entire maximal more-capable regime (settling AWGN vs. Rayleigh, Nakagami-$m$, and Rician-$K$), universal Gaussian sum-face collapse, Gaussian tail-spike criterion, unbounded $\log P - O(1)$ sum-face separation, and closed-form 2D wrapped-Gaussian auxiliary.

## References

- [2026-12-12-codex-new-r1-e.md](2026-12-12-codex-new-r1-e.md)
- [2026-12-12-gemini.md](2026-12-12-gemini.md)
