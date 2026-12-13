---
id: mutual-f-information-subadditivity
title: Which f-Divergences Give Subadditive Mutual Information over Product Channels?
summary: Shannon mutual information through two independent channels is at most the sum of the per-channel informations, a property that fails for chi-squared information. Which f-divergences share this subadditivity? The goal is a necessary and sufficient condition on the generating function.
status: attempted
category: entropy-inequalities
posed_by: Yury Polyanskiy and Yihong Wu
posed_year: 2025
tags: [entropy-inequalities, f-divergences, mutual-information, tensorization, strong-data-processing]
lean_status: pending
---

## Statement

Let $f : (0, \infty) \to \mathbb{R}$ be convex with $f(1) = 0$. For distributions $P \ll Q$ on a finite
set, the $f$-divergence is $D_f(P \| Q) = \sum_{y : Q(y) > 0} Q(y)\, f\big(P(y)/Q(y)\big)$, with
$f(0) := \lim_{t \to 0^+} f(t)$. For a pair of finite random variables, the **mutual $f$-information** is
$$I_f(X; Y) = D_f\big(P_{XY} \,\|\, P_X \otimes P_Y\big).$$

Say that $f$ is **subadditive over product channels** if for all finite alphabets, every joint
distribution $P_{X_1 X_2}$ (the inputs may be dependent), and all channels
$W_1 : \mathcal{X}_1 \to \mathcal{Y}_1$ and $W_2 : \mathcal{X}_2 \to \mathcal{Y}_2$, with
$P_{Y_1 Y_2 \mid X_1 X_2} = W_1 \otimes W_2$,
$$I_f(X_1 X_2; Y_1 Y_2) \;\le\; I_f(X_1; Y_1) + I_f(X_2; Y_2).$$
(Applying this with $X_1$ replaced by a block of inputs gives the $n$-letter version
$I_f(X^n; Y^n) \le \sum_i I_f(X_i; Y_i)$ for product channels.)

**Problem.** Characterize the convex functions $f$ that are subadditive over product channels: give
a necessary and sufficient analytic condition on $f$.

## Background

For Shannon mutual information ($f(t) = t \ln t$), subadditivity over product channels is the
basic fact behind converse proofs for memoryless channels. Mutual $f$-informations appear in
generalization bounds, privacy and hypothesis testing, where one would like the same single-letter
behavior. Subadditivity fails for $\chi^2$-information, so the property singles out a nontrivial class
of $f$. Polyanskiy and Wu (2025) posed the problem of characterizing the exact class, together with
the companion question of when strong data processing constants tensorize. The catalog entry
`sdpi-kl-vs-chisq-equality` concerns a different SDPI question, equality of the KL and $\chi^2$
constants.

**Related questions.**
- *SDPI tensorization.* For a channel $W$, let
  $\eta_f(W) = \sup_{P \ne Q} D_f(PW \| QW)/D_f(P \| Q)$. Characterize the class of $f$ for which
  $\eta_f(W_1 \otimes W_2) = \max\{\eta_f(W_1), \eta_f(W_2)\}$ for all channels $W_1, W_2$.
  Cruz, Calmon and Yu (2026, preprint) claim a complete characterization of tensorizable
  $f$-divergences.
- Settle both questions for $f$-divergences outside the power and Hellinger families, for example
  total variation and the $E_\gamma$ (hockey-stick) divergences.

## What is known

- **KL divergence.** For $f(t) = t \ln t$, both subadditivity over product channels and SDPI
  tensorization hold (Anantharam–Gohari–Kamath–Nair 2013).
- **$\chi^2$-divergence.** For $f(t) = (t-1)^2$, $\eta_{\chi^2}$ tensorizes via spectral norms,
  whereas $I_{\chi^2}(X^n; Y^n)$ is *not* subadditive; instead $1 + I_{\chi^2}$ is submultiplicative
  (as summarized in the curated source list).
- **$\Phi$-entropy tensorization.** For $\Phi''>0$, the Latała–Oleszkiewicz condition that $1/\Phi''$ be concave
  ensures tensorization of $\Phi$-entropy (Chafaï 2004, Raginsky 2016). It covers $\Phi(t)=t\ln t$
  and $f_\alpha(t)=(t^\alpha-1)/(\alpha(\alpha-1))$ for $1<\alpha\le 2$. Mutual $f_\alpha$-information
  nevertheless fails subadditivity at $\alpha=1.1,1.5,2$ (see [Claim 7](../attempts/mutual-f-information-subadditivity/2026-12-12-claude-opus-5-5-referee-majorization.md)).
- **The problem.** Polyanskiy and Wu (2025) posed characterizing the exact maximal class of $f$ for
  which mutual $f$-information is subadditive and $D_f$-SDPI tensorizes.
- **2026 preprints.** Cruz, Calmon and Yu (arXiv:2608.28556, Aug. 2026) characterized tensorizable
  $f$-divergences. Abin and Gohari (arXiv:2610.21231, Oct. 2026) established new sufficient conditions
  for subadditivity of mutual $f$-information, without a full necessary-and-sufficient
  characterization.
- **Characterization.** [Claim 3 of the referee report](../attempts/mutual-f-information-subadditivity/2026-12-12-claude-opus-5-5-referee-majorization.md)
  describes a proposed necessary and sufficient test on at most four atoms.
- **Pitfalls.** Do not conflate *superadditivity* for independent inputs over a shared channel with
  *subadditivity* for dependent inputs over a product channel. Even for KL divergence, independent
  $X_i$ give $I(X^n; Y^n) \ge \sum_i I(X_i; Y_i)$ on arbitrary channels, while product channels give
  $I(X^n; Y^n) \le \sum_i I(X_i; Y_i)$.

## References

- D. Chafaï, "Entropies, convexity, and functional inequalities," J. Math. Kyoto Univ., 2004.
- V. Anantharam, A. Gohari, S. Kamath and C. Nair, "On maximal correlation, hypercontractivity, and the data processing inequality studied by Erkip and Cover," arXiv, 2013.
- M. Raginsky, "Strong data processing inequalities and Φ-Sobolev inequalities for discrete channels," IEEE Trans. Inf. Theory, 2016.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge Univ. Press, 2025.
- Cruz, Calmon and Yu, "A complete characterization of tensorizable f-divergences," arXiv:2608.28556, 2026.
- Abin and Gohari, "On the subadditivity of mutual f-information," arXiv:2610.21231, 2026.
