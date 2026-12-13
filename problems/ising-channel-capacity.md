---
id: ising-channel-capacity
title: Capacity of the Binary Ising Channel Without Feedback
summary: In the Ising channel, a binary input bit gets through unchanged if it equals the previous bit and is replaced by a coin flip otherwise, a toy model of magnetic recording. Its capacity with feedback is known exactly, but the capacity without feedback is not.
status: attempted
category: channel-capacity
posed_by: Toby Berger and Flavio Bonomi
posed_year: 1990
tags: [channel-capacity, finite-state-channel, channels-with-memory, feedback, magnetic-recording, markov-inputs]
lean_status: pending
---

## Statement

The **binary Ising channel** (Berger–Bonomi 1990) has input and output alphabet $\{0,1\}$ and state
$S_t = X_{t-1}$. Given the past, the output at time $t$ is
$$Y_t = \begin{cases} X_t & \text{if } X_t = S_t, \\ \text{uniform on } \{0,1\}, \text{ independent of everything else} & \text{if } X_t \ne S_t. \end{cases}$$
Equivalently, $Y_t$ equals $X_t$ or $X_{t-1}$ with probability $1/2$ each. Fix the initial state
$S_1 = X_0 = 0$ (the state is determined by the previous input, so this choice does not affect the
limit). The capacity without feedback is
$$C_{\mathrm{Ising}} = \lim_{n \to \infty} \frac1n \max_{P_{X^n}} I(X^n; Y^n).$$

**Problem.** Determine $C_{\mathrm{Ising}}$ exactly: give a closed form, or an exact finite
characterization (for instance, prove that some finite-order Markov input attains it and identify
the optimal one). A proof that no finite-order Markov input attains $C_{\mathrm{Ising}}$ would also
count as a resolution of the structural question.

## Background

Berger and Bonomi (1990) introduced the Ising channel as a model of magnetic recording, where
inter-symbol transitions are the unreliable events: an input equal to its predecessor is
received correctly, while a transition is received as a fair coin. It is one of the two
canonical two-state finite-state channels, with Blackwell's trapdoor channel, whose capacity
without feedback is unknown although the channel is extremely simple.

With noiseless feedback the problem was solved exactly by Elishco and Permuter (2014), and
feedback strictly increases capacity, so the gap is specifically about the non-feedback case. The
catalog entry `finite-state-channel-capacity` settled negatively the universal question of whether
finite-memory inputs always achieve finite-state channel capacity, but it explicitly does not
decide the Ising channel.

**Related questions.** (i) The $q$-ary Ising channel. (ii) Whether a finite-order Markov input
achieves $C_{\mathrm{Ising}}$.

## What is known

- **Zero-error capacity.** Berger and Bonomi (1990) proved that the zero-error capacity of the Ising
  channel is $0.5$ bits per use, and gave initial bounds on $C_{\mathrm{Ising}}$.
- **Feedback capacity, solved.** Elishco and Permuter (2014) derived the feedback capacity in closed
  form, $C^{\mathrm{FB}}_{\mathrm{Ising}} = \frac{2 h_2(a)}{3 + a} \approx 0.575522$ bits per use, where
  $a \approx 0.4503$ is a root of a quartic polynomial ($x^4 - 5x^3 + 6x^2 - 4x + 1$).
- **Without feedback (corrected bounds).** An earlier catalog note claiming "lower bounds around $0.548$ bits per use" is **erroneous**: the $0.5451$ lower bound attributed to Sharov–Roth appears invalid, Huleihel et al.'s $0.5482$ under-evaluates their own Thm. 8 (which gives $0.547993$ as an upper bound), and the best valid published lower bound in the literature is Iyengar, Siegel, and Wolf (2011, $\approx 0.5111$). Independent refereed computation in this repository now certifies the sharp bracket $0.5441143 \le C_{\mathrm{Ising}} \le 0.54481611$, well below $C^{\mathrm{FB}}_{\mathrm{Ising}} \approx 0.575522$.
- **Open gap.** No closed form or matching upper and lower bounds are known for
  $C_{\mathrm{Ising}}$, and it is unknown whether a finite-order Markov input achieves it.
- **Pitfalls.** Elishco–Permuter's $\approx 0.575522$ is the *feedback* capacity, not the
  non-feedback capacity. As with the trapdoor channel, valid non-feedback upper bounds must not
  grant the encoder causal knowledge (such as output feedback) that it does not have.

## References

- T. Berger and F. Bonomi, "Capacity and zero-error capacity of Ising channels," IEEE Trans. Inf.
  Theory, 1990.
- O. Elishco and H. Permuter, "Capacity and coding for the Ising channel with feedback," IEEE Trans.
  Inf. Theory, 2014.
- O. Sabag, H. H. Permuter, and H. D. Pfister, "A single-letter upper bound on the feedback capacity
  of unifilar finite-state channels," IEEE Trans. Inf. Theory, 2017.
