---
id: rll-constrained-noisy-capacity
title: Capacity of the No-Consecutive-Ones (1,∞)-RLL Constrained BSC and BEC Without Feedback
summary: Binary inputs may never contain two ones in a row, and are then sent over a channel that flips or erases bits. What is the capacity? Without noise it is the log of the golden ratio, and with feedback the erasure case is solved, but without feedback no formula is known.
status: attempted
category: channel-capacity
posed_by: Ephraim Zehavi and Jack K. Wolf
posed_year: 1988
tags: [channel-capacity, constrained-coding, run-length-limited, finite-state-channel, markov-inputs]
lean_status: pending
---

## Statement

Let $\mathcal{S}_n \subseteq \{0,1\}^n$ be the binary strings with no two consecutive $1$s
($x_i x_{i+1} = 0$ for all $i$): the $(1, \infty)$ run-length-limited (RLL) constraint. Inputs
$X^n$ supported on $\mathcal{S}_n$ are sent, without feedback, over a memoryless channel $W$. The
constrained capacity is
$$C_{(1,\infty)}(W) = \lim_{n \to \infty} \frac{1}{n} \max_{P_{X^n}:\ \mathrm{supp}\, P_{X^n} \subseteq \mathcal{S}_n} I(X^n; Y^n).$$
Consider (a) $W = \mathrm{BSC}(p)$, $0 < p < 1/2$, giving $C^{\mathrm{BSC}}_{(1,\infty)}(p)$, and
(b) $W = \mathrm{BEC}(\varepsilon)$, $0 < \varepsilon < 1$, giving $C^{\mathrm{BEC}}_{(1,\infty)}(\varepsilon)$.

**Problem.** Determine $C^{\mathrm{BEC}}_{(1,\infty)}(\varepsilon)$ and $C^{\mathrm{BSC}}_{(1,\infty)}(p)$:
give a closed form, or an exactly computable finite-state characterization. An exact value for
either channel at a single nontrivial parameter counts as progress. A sharp structural answer
also counts: decide whether some finite-order stationary Markov input on $\mathcal{S}_n$ attains
the capacity for some $p > 0$ (or $\varepsilon > 0$).

## Background

Run-length-limited constraints arise in magnetic and optical recording, where transitions must be
separated. The $(1,\infty)$ constraint, no two adjacent ones, is the simplest; without noise its
capacity is $\log_2 \phi \approx 0.69424$ bits, $\phi$ the golden ratio. Once the constrained input
passes through a noisy channel the problem becomes a finite-state channel capacity problem whose
mutual information rate involves the entropy rate of a hidden Markov process, so even the
simplest noise models resist exact solution (see the catalog entries `hidden-markov-entropy-rate`
and `finite-state-channel-capacity`; the two-dimensional noiseless analogue is
`hard-square-entropy-constant`).

Feedback makes the erasure case solvable: Sabag, Permuter and Kashyap (2016) computed the
feedback capacity of the $(1,\infty)$-constrained BEC in closed form and showed it strictly
exceeds the non-feedback capacity. The non-feedback capacity, the operationally standard one for
storage, remains open for both channels.

## What is known

- **Noiseless case.** At $p = 0$ or $\varepsilon = 0$ the capacity is the noiseless constrained
  capacity $\log_2 \phi \approx 0.69424$ bits (standard; see Zehavi–Wolf 1988).
- **Feedback (BEC), solved.** With noiseless feedback, Sabag, Permuter and Kashyap (2016) found the
  capacity of the $(1,\infty)$-RLL BEC in closed form via Q-graph dynamic programming, and showed
  that feedback strictly increases capacity for every $\varepsilon \in (0,1)$.
- **Lower bounds without feedback.** Zehavi and Wolf (1988) and Shamai and Kofman (1990) gave
  first-order Markov lower bounds, e.g.
  $C^{\mathrm{BSC}}_{(1,\infty)}(p) \ge \max_a \frac{h_2(ap + (1-a)(1-p)) - h_2(p)}{a + 1}$.
- **Upper bounds without feedback.** Output-entropy and auxiliary-channel upper bounds
  (Vontobel–Kavčić–Arnold–Loeliger 2008; Han–Marcus 2009; Li–Han 2018).
- **Open gap.** For every $p \in (0, 1/2)$ and every $\varepsilon \in (0, 1)$ no closed form is
  known without feedback. Finite-order Markov lower bounds remain strictly separated from
  dual, feedback, and non-causal upper bounds, and whether any finite-order Markov input is
  optimal for some $p > 0$ or $\varepsilon > 0$ is open.
- **Pitfalls.** The solved *feedback* capacity of the $(1,\infty)$ BEC (Sabag–Permuter–Kashyap 2016)
  is not the non-feedback capacity. First-order Markov inputs (Zehavi–Wolf 1988) are strictly
  suboptimal for $p > 0$ and $\varepsilon > 0$: higher-order Markov inputs strictly improve the
  rate.

## References

- E. Zehavi and J. K. Wolf, "On runlength codes," IEEE Trans. Inf. Theory, 1988.
- S. Shamai and Y. Kofman, "On the capacity of binary and Gaussian channels with run-length-limited
  inputs," IEEE Trans. Commun., 1990.
- P. O. Vontobel, A. Kavčić, D. M. Arnold, and H.-A. Loeliger, "A generalization of the
  Blahut–Arimoto algorithm to finite-state channels," IEEE Trans. Inf. Theory, 2008.
- O. Sabag, H. H. Permuter, and N. Kashyap, "The feedback capacity of the binary erasure channel
  with a no-consecutive-ones input constraint," IEEE Trans. Inf. Theory, 2016.
