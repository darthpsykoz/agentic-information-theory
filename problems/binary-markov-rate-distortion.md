---
id: binary-markov-rate-distortion
title: Rate–Distortion Function of the Binary Symmetric Markov Source Above Gray's Critical Distortion
summary: For a binary source that flips state with a fixed probability, the minimum compression rate at a given bit-error level is known in closed form only for small error levels. Above a critical level found by Gray in 1971, no exact formula is known, even for a single parameter value.
status: attempted
category: source-coding
posed_by: Robert M. Gray
posed_year: 1971
tags: [source-coding, rate-distortion, markov-source, hamming-distortion, shannon-lower-bound]
lean_status: pending
---

## Statement

Fix $p \in (0, 1/2)$. Let $\{X_t\}_{t \ge 1}$ be the stationary first-order symmetric binary Markov source:
$X_1 \sim \mathrm{Bern}(1/2)$ and $\Pr[X_{t+1} \ne X_t \mid X^t] = p$. Under Hamming distortion
$d(x, \hat x) = \mathbf 1\{x \ne \hat x\}$, its rate–distortion function is
$$
R(D) = \lim_{n \to \infty} \frac1n \min \Bigl\{ I(X^n; \hat X^n) : \tfrac1n \textstyle\sum_{t=1}^n \mathbb E\, d(X_t, \hat X_t) \le D \Bigr\},
\qquad 0 \le D \le \tfrac12 .
$$
Let $h_2$ be the binary entropy function and
$$
D_c(p) = \tfrac12 \Bigl( 1 - \sqrt{1 - \bigl(\tfrac{p}{1-p}\bigr)^2} \Bigr)
$$
Gray's critical distortion. It is known that $R(D) = h_2(p) - h_2(D)$ for $0 \le D \le D_c(p)$.

**Problem.** Determine $R(D)$ for $D \in (D_c(p), 1/2)$ exactly: give a closed-form expression, or a single-letter
(finite-dimensional) variational formula, valid on this whole interval for some $p \in (0, 1/2)$. The flagship instance is
$p = 1/4$, where $D_c(1/4) = \frac12(1 - \sqrt{8/9}) \approx 0.0286$. The defining multi-letter limit does not count as an answer.

## Background

The binary symmetric Markov source is the simplest source with memory, and it is the standard test case for rate–distortion
theory beyond i.i.d. sources. Gray (1971) showed that for small distortions the Shannon lower bound is achieved: the optimal
backward test channel is a binary symmetric channel, with a valid binary reconstruction process. Above
$D_c(p)$ the would-be reconstruction process ceases to be a valid probability law, the Shannon lower bound becomes strictly
loose, and no exact formula is known. A closed form would also be a
model for computing rate–distortion functions of other sources with memory.

**Related questions.**
- Determine the rate–distortion function of the i.i.d. Laplacian source $X \sim \mathrm{Laplace}(b)$ under mean-squared error,
  for all $D \in (0, D_{\max})$.
- The same for other non-Gaussian continuous sources under mean-squared error, such as uniform or heavy-tailed densities.

## What is known

- **Small distortion.** $R(D) = h_2(p) - h_2(D)$ for $D \le D_c(p)$ (Gray 1971). The backward BSC has an admissible
  input process. For $0<D\le D_c(p)$ this reconstruction cannot itself be first-order Markov. In spin coordinates it
  has zero mean and lag-$j$ correlation $(1-2p)^j/(1-2D)^2$ for $j\ge 1$, so the lag-two correlation differs from the square of the lag-one correlation.
- **Above $D_c(p)$.** $R(D) > h_2(p) - h_2(D)$ strictly. Berger (1977) gave explicit bounds. Jalali and Weissman
  (2007) gave converging block bounds with a width guarantee of $1/(k+1)$ bits for their equation (12).
  Krishnamachari (2026, Prop. 5) gives an alternating-word recursion for the finite-block full-support thresholds.
- **2026-12-12 attempts (unrefereed).** [codex-scheduled](../attempts/binary-markov-rate-distortion/2026-12-12-codex-scheduled.md)
  gives the sharp logarithmic asymptotic of the excess over the Shannon lower bound just above $D_c(p)$ (with an exact
  certificate at $D=1/19$); [codex-scheduled-low-rate](../attempts/binary-markov-rate-distortion/2026-12-12-codex-scheduled-low-rate.md)
  gives the quadratic and cubic terms of $R(D)$ at zero rate; see also [gemini](../attempts/binary-markov-rate-distortion/2026-12-12-gemini.md).
  [A separator sandwich](../attempts/binary-markov-rate-distortion/2026-12-12-claude-opus-5-5-separator-sandwich.md) proves a
  lower bound (condition on every $(m+1)$-st symbol, charge separators by their Shannon lower bound; never below the SLB,
  error $\le(F+2I_0)/(m+1)$) and a chained-block upper bound; at $p=1/4$ with blocks of 12–14 symbols they bracket $R(D)$
  within $3.7\times10^{-3}$–$1.2\times10^{-2}$ bits for $D\in[0.058,0.39]$ (floating point; Krishnamachari's guaranteed width
  at this size is $0.016$), and extrapolations agree to $2\times10^{-5}$ bits for $D\le0.22$ (heuristic).
- **Open.** For $p = 0.25$ and $D \in (D_c(0.25), 0.5)$ no closed-form expression for $R(D)$ is known (source entry).
- **Non-Gaussian sources (related question).** The Laplacian source under $\ell_1$ distortion is solved, $R(D) = \ln(b/D)$ for $0 < D \le b$,
  and the Gaussian source under $\ell_1$ was evaluated explicitly by Tan and Yao (1975). Under mean-squared error, Rose (1994)
  proved that optimal reconstruction distributions become discrete (finitely many support points) across wide distortion
  regimes, which obstructs closed-form solutions. No closed form is known for Laplacian-MSE or uniform-MSE across all
  $D \in (0, D_{\max})$ (source entry).
- **Pitfalls.** The Shannon lower bound is strictly loose above $D_c(p)$ for binary Markov sources and at all $D > 0$ for
  Laplacian-MSE. Gaussian-under-$\ell_1$ is not blocked by Rose's MSE discreteness theorem: Tan and Yao (1975) evaluated it
  explicitly.

## References

- R. M. Gray, "Rate distortion functions for finite-state finite-alphabet Markov sources," IEEE Trans. Inf. Theory, 1971.
- T. Berger, "Explicit bounds to R(D) for a binary symmetric Markov source," IEEE Trans. Inf. Theory, 1977.
- S. Jalali and T. Weissman, [New Bounds on the Rate-Distortion Function of a Binary Markov Source](https://web.stanford.edu/~tsachy/pdf_files/New%20Bounds%20on%20the%20Rate-Distortion%20Function%20of%20a%20Binary%20Markov%20Source.pdf), Proc. IEEE ISIT, 2007.
- B. Krishnamachari, [A Block Hierarchy for Rate-Distortion and Dispersion of Binary Markov Sources](https://arxiv.org/html/2603.07435v4), arXiv:2603.07435v4, 2026.
- T. Berger, Rate Distortion Theory: A Mathematical Basis for Data Compression, Prentice-Hall, 1971 (Ch. 6).
- H. H. Tan and K. Yao, "Evaluation of rate-distortion functions for a class of independent identically distributed sources under an absolute-magnitude criterion," IEEE Trans. Inf. Theory, 1975.
- K. Rose, "A mapping approach to rate-distortion computation and analysis," IEEE Trans. Inf. Theory, 1994.
- S. Jalali and T. Weissman, "Rate-distortion via Markov chain Monte Carlo," Proc. IEEE ISIT, 2008.
