---
id: energy-harvesting-finite-battery
title: Exact Capacity of Energy-Harvesting Channels with a Finite Battery
summary: A transmitter powered by random energy arrivals stores them in a small battery and can send a 1 only when the battery holds energy. Even for a noiseless binary channel with a one-unit battery, no closed-form capacity is known, though it can be computed numerically to any precision.
status: attempted
category: channel-capacity
posed_by: Omur Ozel and Sennur Ulukus; Kaya Tutuncuoglu, Omur Ozel, Aylin Yener and Sennur Ulukus
posed_year: 2012
tags: [channel-capacity, energy-harvesting, channels-with-state, timing-channel, single-letter-characterization]
lean_status: pending
---

## Statement

**Unit-battery binary energy-harvesting channel.** Fix $q \in (0, 1)$. At each slot
$t = 1, 2, \dots$ an energy unit arrives with probability $q$: $E_t \in \{0, 1\}$ i.i.d.
$\mathrm{Bern}(q)$. The transmitter has a battery of capacity $B_{\max} = 1$, with state
$B_t \in \{0, 1\}$ and $B_0 = 0$, updated as
$$B_t = \min\{1,\ B_{t-1} - X_t + E_t\},$$
subject to strict energy causality $X_t \le B_{t-1}$. The input is $X_t \in \{0, 1\}$ (sending a
$1$ costs one energy unit), and the channel is noiseless: the receiver observes $Y_t = X_t$. The
encoder observes the energy arrivals causally (so it knows the battery state); the receiver does
not observe the arrivals or the battery state. Let $C(q)$ be the Shannon capacity in bits per slot.

**Problem.** Determine $C(q)$ in closed form (an explicit expression, or a single-letter formula
over a finite-dimensional set of distributions) for every $q \in (0, 1)$, starting with the
benchmark $q = 1/2$.

An answer must give the exact value; numerical evaluation to arbitrary precision is already
available (Shemuel–Sabag–Permuter 2025).

## Background

Energy-harvesting transmitters, such as sensors powered by solar or vibration energy, must spend
energy only after it has arrived. With an unlimited battery the energy constraint is asymptotically
as good as an average power constraint, by save-and-transmit (Ozel–Ulukus 2012). With a finite
battery energy can overflow, and the encoder can also carry information in the *timing* of when it
spends energy, so the channel behaves like a channel with an input-dependent state. Even with one
unit of storage and no noise the problem is surprisingly hard: the unit-battery noiseless binary
channel is equivalent to a timing channel with geometric service times (Tutuncuoglu et al. 2017).

The general problem asks for the capacity $C(B_{\max}, P_E)$ for any finite battery size
$0 < B_{\max} < \infty$, with $c(X_t) = X_t^2$ for the AWGN channel $Y_t = X_t + Z_t$ or
$c(X_t) = X_t \in \{0, 1\}$ for a noiseless or BSC binary channel, with and without causal
battery-state knowledge at the receiver. The Statement isolates the simplest open case.

**Related questions.** Exact capacity of the finite-battery AWGN energy-harvesting channel
(closing the known constant-bit gaps); the unit-battery binary channel with BSC noise; versions with
battery-state information at the receiver.

## What is known

- **Infinite battery.** For the AWGN channel, $C(\infty) = \frac{1}{2}\log_2(1 + \mathbb{E}[E]/\sigma^2)$,
  achieved by save-and-transmit (Ozel–Ulukus 2012).
- **Zero battery.** The case $B_{\max} = 0$ reduces to a memoryless channel with causal encoder
  state, solved by Shannon's 1958 formula (Tutuncuoglu–Ozel–Yener–Ulukus 2017).
- **Unit battery, noiseless binary.** Equivalent to a timing channel with geometric service times,
  with tight upper and lower bounds (Tutuncuoglu–Ozel–Yener–Ulukus 2017). An algorithm computes the
  capacity to arbitrary numerical precision, but gives no closed form (Shemuel–Sabag–Permuter 2025).
- **Finite-battery AWGN, constant gap.** Universal constant-gap approximations for all $B_{\max}$
  and $P_E$: within $3.85$ bits with transmitter-only causal CSI and $2.85$ bits with causal CSI at
  both ends (Shaviv–Nguyen–Özgür 2016); $2.58$ bits for Bernoulli arrivals (Dong–Farnia–Özgür 2015).
- **Open.** For every finite $0 < B_{\max} < \infty$, even the unit-battery noiseless binary
  channel with $\mathrm{Bern}(q)$ arrivals, no exact closed-form single-letter capacity is known; for
  the finite-battery AWGN channel, closing the constant-bit gap is open (curated list, citing the
  works above).
- **Pitfalls.** The infinite-battery capacity $\frac{1}{2}\log_2(1 + \mathbb{E}[E]/\sigma^2)$ does not
  hold for finite $B_{\max}$: energy overflow causes a strict capacity loss. The encoder can encode
  information in the timing of battery use, which is what makes the unit-battery channel hard.

## References

- O. Ozel and S. Ulukus, "Achieving AWGN capacity under stochastic energy harvesting," IEEE Trans.
  Inf. Theory, 2012.
- D. Shaviv, P.-M. Nguyen, and A. Özgür, "Capacity of the energy-harvesting channel with a finite
  battery," IEEE Trans. Inf. Theory, 2016.
- K. Tutuncuoglu, O. Ozel, A. Yener, and S. Ulukus, "The binary energy harvesting channel with a
  unit-sized battery," IEEE Trans. Inf. Theory, 2017.
- E. Shemuel, O. Sabag, and H. H. Permuter, "Capacity of the binary energy harvesting channel with
  a unit-sized battery," IEEE Trans. Inf. Theory, 2025.
