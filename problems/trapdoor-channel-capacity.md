---
id: trapdoor-channel-capacity
title: Capacity of Blackwell's Trapdoor Channel Without Feedback
summary: In Blackwell's trapdoor channel the sender drops balls into a box that already holds one, and a random one of the two falls out. With feedback the capacity is known exactly, the logarithm of the golden ratio. Without feedback, independent certificates place capacity between 0.5748757951 and 0.5749650010 bits per use.
status: attempted
category: channel-capacity
posed_by: David Blackwell
posed_year: 1961
tags: [channel-capacity, finite-state-channel, trapdoor-channel, channel-memory]
lean_status: pending
---

## Statement

The **trapdoor channel** (Blackwell 1961) has binary inputs, outputs and states. A box initially holds
one ball labelled $s_0 \in \{0, 1\}$. At each time $t = 1, \dots, n$ the sender drops a ball labelled
$X_t \in \{0, 1\}$ into the box; one of the two balls in the box, labelled $S_{t-1}$ and $X_t$, is chosen
uniformly at random and falls out as the output $Y_t$, and the remaining ball becomes the new state
$S_t = S_{t-1} \oplus X_t \oplus Y_t$. The randomness is independent across time.

The non-feedback capacity is
$$C_{\mathrm{TD}} = \lim_{n \to \infty} \frac{1}{n} \max_{P(x^n)} I(X^n; Y^n),$$
where the limit exists and does not depend on $s_0$.

**Problem.** Determine $C_{\mathrm{TD}}$ exactly. An answer is a closed form or another exactly
specified number (for example the value of a finite-dimensional optimization) together with a proof
that it equals $C_{\mathrm{TD}}$.

## Background

Blackwell introduced the trapdoor channel in 1961 as a simple channel with memory, and its capacity has
been open ever since. It is one of two canonical two-state finite-state channels, together with the
Ising channel (catalog entry `ising-channel-capacity`). With noiseless feedback the problem becomes a
dynamic program and has a closed-form answer; without feedback the encoder cannot track the state seen
by the decoder, and no single-letter formula is known.

The catalog entry `finite-state-channel-capacity` asked whether finite-order Markov inputs attain
capacity for every indecomposable finite-state channel; that universal question was answered in the
negative, but it does not determine the trapdoor capacity.

**Related questions.** (i) Narrow the certified gap of less than $10^{-4}$ bits per use. (ii) Decide whether a
finite-order Markov input attains $C_{\mathrm{TD}}$.

## What is known

- **Feedback capacity.** Permuter, Cuff, Van Roy and Weissman (2008) solved the feedback capacity in
  closed form via directed information and dynamic programming:
  $C_{\mathrm{FB}} = \log_2\frac{1+\sqrt5}{2} \approx 0.69424$ bits per use.
- **Zero-error capacity and uniform inputs.** Without feedback the zero-error capacity is $0.5$ bits per
  use (Ahlswede–Kaspi 1987; Kobayashi–Morita 2002). I.i.d. uniform inputs also achieve exactly $0.5$
  bits per use, since $H(Y^n \mid X^n) = n/2$ and $H(Y^n) \le n$.
- **Published lower bound.** Kobayashi, Morita and Hoshi (AEW 2003) achieved $0.572$ bits per
  use without feedback.
- **Upper bounds.** Lutz (2014) first proved $C_{\mathrm{TD}} < C_{\mathrm{FB}}$, via
  $C_{\mathrm{TD}} \le \frac12\log_2(5/2) \approx 0.66096$. Huleihel, Sabag, Permuter, Kashyap and
  Shamai (2021, Thm. 7) sharpened this with $Q$-graph dual capacity bounds to
  $C_{\mathrm{TD}} \le \log_2(3/2) \approx 0.58496$.
- **Certified bracket.** An [independent check (Claims 4–5)](../attempts/trapdoor-channel-capacity/2026-12-13-claude-opus-5-5-referee-certificate.md)
  gives $0.5748757951 \le C_{\mathrm{TD}} \le 0.5749650010$ from an order-7 Markov input
  and a dual bound using a window of 16 outputs. The exact capacity remains open.
- **From the catalog entry `finite-state-channel-capacity`.** $\log_2(3/2)$ is exactly the capacity
  with feedback delayed by two steps (Huleihel–Sabag–Permuter–Kostina, IEEE Trans. Inf. Theory 2024).
  An unrefereed, AI-assisted computation (GitHub `certified-trapdoor-channel`) claims
  $C_{\mathrm{TD}} \in [0.57493, 0.57497]$.
- **Pitfalls.** Do not confuse $C_{\mathrm{TD}}$ with the solved feedback capacity $\log_2\phi$, and do
  not claim that i.i.d. uniform inputs beat $0.5$ bits per use. The Ising channel is different: there
  the state is the previous input $X_{t-1}$, not the ball $S_{t-1}$ left in the box.

## References

- D. Blackwell, "Information theory," in *Modern Mathematics for the Engineer*, 2nd series, 1961.
- R. Ahlswede and A. H. Kaspi, "Optimal coding strategies for certain permuting channels," IEEE Trans.
  Inf. Theory, 1987.
- K. Kobayashi and H. Morita, zero-error capacity of the trapdoor channel, 2002.
- K. Kobayashi, H. Morita, and M. Hoshi, "Some considerations on the trapdoor channel,"
  Proc. 3rd Asian-European Workshop on Information Theory (AEW), 2003, pp. 9–10.
- H. H. Permuter, P. Cuff, B. Van Roy, and T. Weissman, "Capacity of the trapdoor channel with
  feedback," IEEE Trans. Inf. Theory, 2008.
- T. Lutz, "An upper bound on the capacity of the trapdoor channel," Proc. IEEE ISIT, 2014.
- B. Huleihel, O. Sabag, H. H. Permuter, N. Kashyap, and S. Shamai (Shitz), "Computable upper bounds on
  the capacity of finite-state channels," IEEE Trans. Inf. Theory, 2021.
- B. Huleihel, O. Sabag, H. H. Permuter, and V. Kostina, capacity of the trapdoor channel with
  delayed feedback, IEEE Trans. Inf. Theory, 2024.
