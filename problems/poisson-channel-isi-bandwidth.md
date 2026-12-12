---
id: poisson-channel-isi-bandwidth
title: Capacity of the Poisson Photon-Counting Channel with Intersymbol Interference or Bandwidth Limits
summary: Photon-counting optical and molecular links are modelled as Poisson channels. Without bandwidth limits their capacity is known in closed form, but once each count also depends on the previous input, as with slow molecules or limited bandwidth, even the two-tap case has unknown capacity and unknown best input.
status: attempted
category: channel-capacity
posed_by: Shlomo Shamai (Shitz) and Amos Lapidoth; Aminian, Gohari, Mirmohseni and Nasiri-Kenari
posed_year: 1993
tags: [channel-capacity, poisson-channel, optical-communications, molecular-communication, intersymbol-interference, channels-with-memory]
lean_status: pending
---

## Statement

**Two-tap discrete-time Poisson ISI channel.** Fix a dark current $\lambda_0 \ge 0$, tap weights
$p_0, p_1 > 0$, and a peak amplitude $A > 0$. Inputs are intensities $X_t \in [0, A]$, with
$X_0 = 0$, and given the inputs the outputs $Y_t \in \mathbb{Z}_{\ge 0}$ are conditionally
independent with
$$Y_t \sim \mathrm{Poisson}\big(\lambda_0 + p_0 X_t + p_1 X_{t-1}\big), \qquad t = 1, 2, \dots$$
Let
$$C(\lambda_0, p_0, p_1, A) = \lim_{n \to \infty} \frac{1}{n} \sup_{P_{X^n}} I(X^n; Y^n),$$
the supremum over all distributions of $X^n$ on $[0, A]^n$ (optionally with an average constraint
$\frac{1}{n}\sum_t \mathbb{E}[X_t] \le P$).

**Problem.** Determine $C(\lambda_0, p_0, p_1, A)$ and the structure of the capacity-achieving
input process (for example, whether a stationary input with finitely many intensity levels is
optimal, and what its law is).

## Background

The Poisson channel models direct-detection optical communication, where the receiver counts
photons whose arrival rate follows the transmitted intensity, and diffusion-based molecular
communication, where it counts molecules. In continuous time with no bandwidth limit the capacity
is known in closed form: two-level $\{0, A\}$ switching with arbitrarily fast transitions is
optimal (Kabanov 1978; Davis 1980; Wyner 1988). Real devices cannot switch arbitrarily fast, and in
molecular channels molecules released in one slot keep arriving in later slots, so the count at
time $t$ depends on several past inputs. These two physical limits give two open extensions:

- *Model A (continuous time with a bandwidth or switching-rate constraint):* the intensity $X(t)$,
  $0 \le X(t) \le A$, may switch at most $K$ times per second, or lies in a bandlimited or
  finite-rise-time class.
- *Model B (discrete-time Poisson ISI, molecular, or MIMO):*
  $Y_t \sim \mathrm{Poisson}\big(\lambda_0 + \sum_{k=0}^{L} p_k X_{t-k}\big)$ with $L \ge 1$, or the
  vector channel $Y_j \sim \mathrm{Poisson}(\lambda_0 + (HX)_j)$.

The Statement takes the simplest case of Model B. The memoryless scalar discrete-time Poisson
channel is the subject of the catalog entry `poisson-channel-discrete-capacity`.

**Related questions.** The capacity and optimal inputs of Model A; of Model B with $L \ge 2$; and of
the $2 \times 2$ MIMO discrete-time Poisson channel $Y_j \sim \mathrm{Poisson}(\lambda_0 + (HX)_j)$.

## What is known

- **Continuous time, unconstrained bandwidth.** Completely solved: two-level $\{0, A\}$ switching
  with arbitrarily fast transitions is optimal (Kabanov 1978; Davis 1980; Wyner 1988).
- **Discrete-time memoryless scalar channel.** The optimal input has discrete support, and the
  high- and low-power asymptotic capacities are known (Shamai 1990; Lapidoth–Moser 2009;
  Cao–Hranilovic–Chen 2014); see `poisson-channel-discrete-capacity`.
- **Bandwidth or switching-rate constraints.** Upper and lower bounds (Shamai–Lapidoth 1993;
  Frey 1991).
- **Poisson ISI (molecular channels).** Only Markov-input lower bounds and genie-aided upper bounds
  are known (Aminian–Gohari–Mirmohseni–Nasiri-Kenari 2015).
- **Open.** Even for the 2-tap channel $Y_t \sim \mathrm{Poisson}(\lambda_0 + p_0 X_t + p_1 X_{t-1})$
  with $0 \le X_t \le A$, or a $2 \times 2$ MIMO discrete-time Poisson channel, the exact capacity
  and optimal input distributions are open (curated list, citing the works above).
- **Pitfalls.** Do not apply Wyner's (1988) continuous-time closed form once switching speed is
  bounded or sampling is discrete: Wyner's achievability requires infinite bandwidth (arbitrarily
  rapid pulse switching).

## References

- A. D. Wyner, "Capacity and error exponent for the direct detection photon channel — Parts I
  and II," IEEE Trans. Inf. Theory, 1988.
- A. Lapidoth and S. M. Moser, "On the capacity of the discrete-time Poisson channel," IEEE Trans.
  Inf. Theory, 2009.
- J. Cao, S. Hranilovic, and J. Chen, "Capacity-achieving distributions for the discrete-time
  Poisson channel," IEEE Trans. Inf. Theory, 2014.
- G. Aminian, A. Gohari, M. Mirmohseni, and M. Nasiri-Kenari, "Capacity of diffusion-based
  molecular communication networks," IEEE Trans. Mol. Biol. Multi-Scale Commun., 2015.
