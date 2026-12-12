---
id: gilbert-elliott-channel-capacity
title: Closed-Form Capacity of the Gilbert–Elliott Burst-Noise Channel
summary: A binary channel alternates at random between a good and a bad state with different bit-flip rates, producing bursts of errors. Its capacity is one minus the entropy rate of the noise, but no formula is known when both states flip bits with probability strictly between zero and one half.
status: attempted
category: channel-capacity
posed_by: Edgar N. Gilbert; E. O. Elliott; Mordechai Mushkin and Israel Bar-David
posed_year: 1960
tags: [channel-capacity, channels-with-memory, burst-noise, hidden-markov-process, entropy-rate, finite-state-channel]
lean_status: pending
---

## Statement

Let $\{S_t\}_{t \ge 1}$ be a stationary two-state Markov chain on $\{G, B\}$ with
$\Pr[S_{t+1} = B \mid S_t = G] = b$ and $\Pr[S_{t+1} = G \mid S_t = B] = g$, $b, g \in (0,1)$.
Given the states, the noise bits $E_t$ are independent with $E_t \sim \mathrm{Bernoulli}(p_G)$ if
$S_t = G$ and $E_t \sim \mathrm{Bernoulli}(p_B)$ if $S_t = B$, where $0 \le p_G < p_B \le 1/2$. The
**Gilbert–Elliott channel** is $Y_t = X_t \oplus E_t$ on $\{0,1\}$, with the states known to
neither encoder nor decoder. Since the channel is additive and symmetric, i.i.d. uniform inputs
achieve capacity and
$$C_{\mathrm{GE}}(b, g, p_G, p_B) = 1 - \bar H(E), \qquad \bar H(E) = \lim_{n \to \infty} \frac1n H(E_1, \dots, E_n)$$
(Mushkin–Bar-David 1989).

**Problem.** For $0 < p_G < p_B < 1/2$, determine $C_{\mathrm{GE}}(b, g, p_G, p_B)$, equivalently the
entropy rate $\bar H(E)$ of the Gilbert–Elliott noise process, in closed form (elementary,
algebraic, or in standard special functions) on an open set of parameters, or at a single
nontrivial parameter point; or prove that no expression of a precisely stated class exists.

## Background

Gilbert (1960) introduced the two-state burst-noise model, with an error-free good state, to
describe telephone-line errors, and Elliott allowed errors in both states. The Gilbert–Elliott
channel is the standard model of bursty errors and the simplest channel with hidden memory, and
it is used to evaluate interleaving and burst-correcting codes. Mushkin and Bar-David (1989)
showed that its capacity is one minus the entropy rate of the noise process and gave
exponentially convergent sandwich bounds, so the capacity is computable to any accuracy. What is
missing is an exact expression.

The noise process $\{E_t\}$ is a binary hidden Markov process, so the problem is a case of
Blackwell's entropy-rate problem. The catalog entry `hidden-markov-entropy-rate` asks for the
entropy rate of a symmetric Markov chain observed through a BSC; viewed as Gilbert–Elliott noise
that process has $p_B = 1 - p_G > 1/2$, outside the range $p_B \le 1/2$ of the present problem,
whose parameter family (two states with different crossover probabilities both below $1/2$ and
general transition probabilities) is the one that arises in burst-noise channels. When $p_G = 0$,
an observed error reveals the bad state and a renewal structure gives a closed-form series; when
$p_G > 0$ the filter's belief state never resynchronizes.

**Related questions.** (i) Asymmetric or input-dependent Gilbert–Elliott channels (e.g. a
Markov-modulated Z-channel), where i.i.d. inputs are suboptimal and even the optimal input
process is unknown. (ii) Tight analytic bounds for general Markov-modulated channels.

## What is known

- **Capacity formula and bounds.** Mushkin and Bar-David (1989) proved $C_{\mathrm{GE}} = 1 - \bar H(E)$
  and the sandwich bounds
  $1 - H(E_n \mid E^{n-1}) \le C_{\mathrm{GE}} \le 1 - H(E_n \mid E^{n-1}, S_1)$, which converge
  exponentially fast.
- **Markov channels in general.** Goldsmith and Varaiya (1996) extended the capacity analysis to
  general finite-state Markov channels, with and without channel-state information.
- **Gilbert case, solved.** For $p_G = 0$, $p_B = 1/2$ the chain becomes unifilar upon observing
  $E_t = 1$ (it resets to state $B$), which yields a renewal structure and a closed-form series
  expansion (Mushkin–Bar-David 1989; Yee–Weldon 1995).
- **Analyticity.** The entropy rate of a hidden Markov chain is analytic in the parameters where
  they are positive (Han–Marcus 2006).
- **Open gap.** Whenever $0 < p_G < p_B < 1/2$, no closed form for $C_{\mathrm{GE}} = 1 - \bar H(E)$ is
  known; this is directly linked to Blackwell's hidden-Markov entropy-rate problem
  (Mushkin–Bar-David 1989; Han–Marcus 2006).
- **Pitfalls.** The renewal closed form holds only when $p_G = 0$ (or $p_B = 1$), which allows exact
  state synchronization upon seeing an error. For $0 < p_G < p_B < 1/2$ the belief distribution has
  no atoms and is a singular Blackwell measure.

## References

- E. N. Gilbert, "Capacity of a burst-noise channel," Bell Syst. Tech. J., 1960.
- M. Mushkin and I. Bar-David, "Capacity and coding for the Gilbert–Elliott channels," IEEE Trans.
  Inf. Theory, 1989.
- A. J. Goldsmith and P. P. Varaiya, "Capacity, mutual information, and coding for finite-state
  Markov channels," IEEE Trans. Inf. Theory, 1996.
- G. Han and B. Marcus, "Analyticity of entropy rate of hidden Markov chains," IEEE Trans. Inf.
  Theory, 2006.
