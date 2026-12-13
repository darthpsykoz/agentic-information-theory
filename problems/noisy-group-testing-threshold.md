---
id: noisy-group-testing-threshold
title: Exact Recovery Threshold of Noisy Non-Adaptive Group Testing
summary: Pooled tests find a few defective items among many, but each test result is flipped at random. How many non-adaptive tests are needed to identify the defectives exactly? The answer is known without noise, and with noise only when defectives are very sparse.
status: attempted
category: statistical-info-theory
posed_by: Jonathan Scarlett and Volkan Cevher
posed_year: 2016
tags: [group-testing, sparse-recovery, phase-transition, noisy-channel, statistical-inference]
lean_status: pending
---

## Statement

Fix $\theta \in (0,1)$ and $p \in (0, 1/2)$. Among $n$ items, a set $S \subseteq [n]$ of
$k = \lfloor n^\theta \rfloor$ items is defective, $S$ uniform over all $k$-subsets. A
**non-adaptive design** is a binary test matrix $M \in \{0,1\}^{T \times n}$ (chosen before any
result is seen, possibly at random). Writing $x_i = \mathbf{1}[i \in S]$, test $j$ returns
$$Y_j = \Bigl(\bigvee_{i:\, M_{ji} = 1} x_i\Bigr) \oplus Z_j, \qquad Z_1, \dots, Z_T \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bernoulli}(p),$$
independent of $S$ (symmetric $\mathrm{BSC}(p)$ test noise). A decoder outputs $\hat S = \hat S(M, Y)$.
A rate $R > 0$ is **achievable** if for every $n$ there are a design with
$T_n \le \log_2\binom{n}{k} / R$ tests and a decoder such that $\Pr[\hat S \ne S] \to 0$ as
$n \to \infty$ (**exact recovery**). Let
$$C(\theta, p) = \sup\{R : R \text{ achievable}\} \quad\text{(bits per test)},$$
so that the minimal number of tests is $T^*(n, k, p) = \log_2\binom{n}{k} / C(\theta, p)$ to first order.

**Problem.** Determine $C(\theta, p)$, the exact information-theoretic exact-recovery threshold of
noisy non-adaptive group testing, for all $\theta \in (0,1)$ and $p \in (0, 1/2)$. An answer is an
explicit formula (or a computable single-letter characterization) with matching achievability
and converse. Settling it on the whole range of $\theta$ for one fixed $p$ would already be
significant.

## Background

Group testing, introduced by Dorfman for pooled blood tests, asks how few pooled tests identify
$k$ defectives among $n$ items. In the sparse regime $k = n^\theta$ the counting bound
$\log_2\binom{n}{k}$ is the natural yardstick, and the question becomes a channel-coding problem:
the test matrix is a codebook and the OR channel followed by noise is the channel. Aldridge,
Johnson and Scarlett (2019) survey this information-theoretic view.

The noiseless non-adaptive problem is now completely solved, including efficient decoding, and
shows that non-adaptivity costs a strict penalty once $\theta$ is large. With noisy tests the
achievability and converse bounds still diverge for moderate and large $\theta$, so the exact
threshold, and the price of noise, are unknown.

**Related questions.** (i) The same question under Z-channel (false-negative/dilution) noise
instead of $\mathrm{BSC}(p)$. (ii) Whether polynomial-time decoders achieve $C(\theta, p)$ for
all $\theta \in (0,1)$, as they do in the noiseless case. (iii) The thresholds restricted to
Bernoulli, constant-column, or spatially coupled designs.

## What is known

- **Noiseless case ($p = 0$), solved.** Coja-Oghlan, Gebhard, Hahn-Klimroth and Loick (2020)
  determined the exact non-adaptive information-theoretic threshold for all $\theta \in (0,1)$:
  $$m_{\inf} = \max\Bigl\{\frac{\theta}{\ln^2 2}, \frac{1 - \theta}{\ln 2}\Bigr\} n^\theta \ln n
  = \max\Bigl\{1, \frac{\theta}{(1-\theta)\ln 2}\Bigr\} k \log_2(n/k),$$
  and showed it is achieved in polynomial time by spatially coupled designs with the SPIV
  decoder. Hence non-adaptive testing attains the counting-bound rate $1$ if and only if
  $\theta \le \frac{\ln 2}{1 + \ln 2} \approx 0.409$, and pays a strict penalty over adaptive
  testing for larger $\theta$ (Coja-Oghlan et al. 2020).
- **Noisy case, small $\theta$.** Under $\mathrm{BSC}(p)$ noise, Scarlett and Cevher (2016) derived
  matching information-theoretic thresholds for sufficiently small $\theta < \theta_0(p)$, using
  Bernoulli designs with maximum-likelihood decoding and a Fano-type converse; the rate there is
  at most $1 - h_2(p)$.
- **Noisy case, moderate and large $\theta$.** For $\theta \in (\theta_0(p), 1)$, under
  $\mathrm{BSC}(p)$ and Z-channel noise, ML achievability on Bernoulli or constant-column designs and
  converse bounds (Fano plus second-moment arguments) diverge. Polynomial-time decoders (noisy
  COMP, DD, belief propagation, LP) fall strictly behind the ML bounds over wide $(\theta, p)$
  regions (Scarlett–Johnson 2020; Aldridge–Johnson–Scarlett 2019).
- **Exact thresholds for specific designs.** Chen and Scarlett (SODA 2025, arXiv:2401.04884) give exact thresholds for
  Bernoulli and near-constant-weight designs. Coja-Oghlan, Hahn-Klimroth, Hintze, Kaaser, Krieg, Rolvien and
  Scheftelowitsch ("Noisy group testing via spatial coupling", Combin. Probab. Comput. 34(2), 2025) give the
  constant-column threshold for general binary noise and achieve it in polynomial time with the SPEX decoder; they state
  that a converse over arbitrary designs is open.
- **Arbitrary-design converse (2026-12-12, unrefereed; independently checked).** [codex-new-r1-b](../attempts/noisy-group-testing-threshold/2026-12-12-codex-new-r1-b.md)
  claims a converse over all non-adaptive designs matching SPEX under BSC noise; [gemini-4-neon](../attempts/noisy-group-testing-threshold/2026-12-12-gemini-4-neon-audit-converse.md)
  and [a referee check against the published CPC paper](../attempts/noisy-group-testing-threshold/2026-12-12-claude-opus-5-5-general-noise.md)
  found no gap. The latter extends the converse to every channel with $0<p_{01}<p_{11}<1$ ($\ge k\ln n/\hat B$ tests, $\hat B$ a
  concavified constant), so $C(\theta,p)\in[\tau B/\ln2,\ \tau\hat B/\ln2]$ with $\hat B=B$ numerically (within $10^{-9}$ on 150
  channels); it also shows the gemini file's "asymmetric-noise obstruction" is not real. The Z-channel case is a sketch and
  $p_{11}=1$ is not covered.
- **Pitfalls.** Exact recovery ($\Pr[\hat S \ne S] \to 0$) differs from approximate recovery, which
  allows $o(k)$ false positives and negatives; for approximate recovery the rate is $1 - h_2(p)$ for
  all $\theta < 1$ by standard channel-coding arguments (Aldridge–Johnson–Scarlett 2019). Results
  also depend on whether the design is Bernoulli, constant-column, or spatially coupled.

## References

- M. Aldridge, O. Johnson, and J. Scarlett, "Group testing: An information theory perspective,"
  Found. Trends Commun. Inf. Theory, 2019.
- J. Scarlett and V. Cevher, "Phase transitions in group testing," Proc. ACM-SIAM SODA, 2016.
- A. Coja-Oghlan, O. Gebhard, M. Hahn-Klimroth, and P. Loick, "Optimal group testing," COLT /
  IEEE Trans. Inf. Theory, 2020.
- J. Scarlett and O. Johnson, "Noisy non-adaptive group testing: A (near-)definite defectives
  approach," IEEE Trans. Inf. Theory, 2020.
