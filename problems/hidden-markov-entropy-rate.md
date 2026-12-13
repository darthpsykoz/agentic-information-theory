---
id: hidden-markov-entropy-rate
title: Closed Form for Blackwell's Hidden Markov Entropy Rate
summary: A two-state Markov chain observed through a noisy binary channel produces a hidden Markov process. Its entropy rate, the best compression rate for the observations, has been an integral against a fractal-like measure since 1957. No closed formula is known, even for the simplest symmetric binary case.
status: attempted
category: source-coding
posed_by: David Blackwell
posed_year: 1957
tags: [source-coding, entropy-rate, hidden-markov-process, blackwell-measure, lyapunov-exponent]
lean_status: pending
---

## Statement

Let $\{X_t\}_{t \ge 1}$ be the stationary binary symmetric Markov chain with flip probability
$\alpha \in (0, 1/2)$: $X_1$ is uniform on $\{0,1\}$ and $\Pr[X_{t+1} \ne X_t \mid X_1^t] = \alpha$.
Let $\{Z_t\}_{t \ge 1}$ be i.i.d. $\mathrm{Bernoulli}(p)$ with $p \in (0, 1/2)$, independent of
$\{X_t\}$, and let $Y_t = X_t \oplus Z_t$ (the chain observed through a binary symmetric channel
$\mathrm{BSC}(p)$). The **entropy rate** of the hidden Markov process (HMP) $\{Y_t\}$ is
$$\bar H(\alpha, p) = \lim_{n \to \infty} \frac1n H(Y_1, \dots, Y_n) \quad \text{(bits per symbol)}.$$

**Problem.** Determine $\bar H(\alpha, p)$ exactly as a function of $(\alpha, p)$. An answer is a
closed-form expression (elementary, algebraic, or in terms of standard special functions) valid
on an open set of parameters, or at any single nontrivial pair such as $\alpha = p = 0.1$; or a
proof that no expression of a precisely stated class exists.

## Background

Hidden Markov processes are the simplest sources with memory that are not themselves Markov, and
they model a Markov source seen through a noisy channel. Their entropy rate is the optimal
lossless compression rate of the observations and, for finite-state channels driven by Markov
inputs, the quantity whose computation underlies mutual-information-rate and capacity estimates.
Blackwell (1957) showed that the entropy rate is an integral of the one-step prediction entropy
against the invariant measure of the belief-state dynamics. That measure is the difficulty: for
non-unifilar processes the filter's belief state wanders over a set that is typically singular
and Cantor-like, so the integral has no evident closed form.

The question is also a dynamical-systems problem: the entropy rate is a top Lyapunov exponent of a
product of random nonnegative matrices. See also the catalog entry
`finite-state-channel-capacity`, whose block bounds and Markov-input rates reduce to entropy rates
of hidden Markov processes.

**Related questions.** (i) Is $\bar H(\alpha, p)$ transcendental for rational $(\alpha, p)$?
(ii) What is the exact computational complexity of computing $\bar H(\alpha, p)$ to $k$ bits of
precision, and is it polynomial in $k$? (iii) The same questions for general stationary
irreducible finite-state chains with transition matrix $P$ observed through a memoryless channel
$W(y \mid x)$.

## What is known

- **Blackwell's integral formula (Blackwell 1957).** $\bar H(Y) = \int_{\Delta} h(w)\, d\mu(w)$,
  where $h(w)$ is the entropy of the next output given belief state $w$ and $\mu$ is the
  invariant **Blackwell measure** of the belief-state iterated function system on the
  probability simplex $\Delta$.
- **Convergent bounds (Birch 1962).**
  $H(Y_n \mid Y_1^{n-1}, X_1) \le \bar H(Y) \le H(Y_n \mid Y_1^{n-1})$, and both sides converge
  exponentially fast in $n$ when the transition matrix $P$ and channel $W$ are strictly
  positive.
- **Unifilar case.** For unifilar hidden Markov models the entropy rate is elementary (a finite
  sum over states). The difficulty is confined to non-unifilar processes such as the one in the
  Statement.
- **Lyapunov-exponent form.** For general non-unifilar HMPs, $\bar H(Y)$ equals the negative top
  Lyapunov exponent of the products of random nonnegative matrices $M(Y_t)$ along the observed
  sequence (Jacquet–Seroussi–Szpankowski 2008).
- **Analyticity and expansions.** $\bar H$ is real-analytic in the parameters on the region where
  they are positive, with Taylor expansions around $p = 0$ (Han–Marcus 2006). High- and low-noise
  asymptotics were derived by Jacquet–Seroussi–Szpankowski (2008) and Ordentlich–Weissman (2006).
- **No algebraic PDE (2026-12-12, unrefereed; independently checked).** [codex-new-r1-b](../attempts/hidden-markov-entropy-rate/2026-12-12-codex-new-r1-b.md)
  claims that on any nonempty open subset of the parameter square $\bar H$ satisfies no nonzero algebraic
  PDE over $\mathbb C(\alpha,p)$, which excludes closed forms built by algebraic operations from arbitrary
  one-variable analytic functions; the key input is that the high-noise coefficient $c_{2n}$ acquires a new
  simple pole at the primitive $n$-th roots of unity. [An independent check](../attempts/hidden-markov-entropy-rate/2026-12-12-claude-opus-5-5-check-differential-obstruction.md)
  found no error, verified the pole claim in exact arithmetic for $n\le12$, gave closed forms for
  $c_2,c_3,c_4$, and extended the excluded class to allow two-variable differentially algebraic functions
  (e.g. Appell/Horn) via Kolchin's dimension polynomial (the argument fails for three-variable functions);
  path-reversal identity in `InfoTheory.PaperProofs.HiddenMarkovHighNoiseReversal`. Awaits human review.
- **Open gap.** If the claim above holds, the "closed form" question is settled negatively for the whole
  function, but no closed form is known for single values, e.g. for the two-state symmetric binary HMP at
  $\alpha = p = 0.1$; the Blackwell measure $\mu$ is generically singular, with fractal
  (Cantor-like) support.
- **Pitfalls.** Approximating $\mu$ by an absolutely continuous density fails when the
  contraction maps of the iterated function system have disjoint images (singular support).
  Finite-order Markov truncations converge exponentially only when Birkhoff contraction holds,
  that is, under strict positivity of the transition matrices.

## References

- D. Blackwell, "The entropy of functions of finite-state Markov chains," Trans. First Prague
  Conf. Inf. Theory, Statistical Decision Functions, Random Processes, 1957.
- J. J. Birch, "Approximations for the entropy for functions of Markov chains," Ann. Math.
  Statist., 1962.
- G. Han and B. Marcus, "Analyticity of entropy rate of hidden Markov chains," IEEE Trans. Inf.
  Theory, 2006.
- E. Ordentlich and T. Weissman, "On the optimality of symbol-by-symbol filtering and denoising,"
  IEEE Trans. Inf. Theory, 2006.
- P. Jacquet, G. Seroussi, and W. Szpankowski, "On the entropy of a hidden Markov process,"
  Theoret. Comput. Sci., 2008.
