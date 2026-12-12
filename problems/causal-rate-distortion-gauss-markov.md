---
id: causal-rate-distortion-gauss-markov
title: Causal Rate–Distortion Function of Gauss–Markov and Binary Markov Sources
summary: In causal source coding each reconstructed sample may depend only on past and present source samples, while the reconstructions are then losslessly compressed. For memoryless sources the optimal rate is known, but for the simplest sources with memory no formula is known.
status: attempted
category: source-coding
posed_by: David Neuhoff and R. Kent Gilbert
posed_year: 1982
tags: [source-coding, causal-coding, rate-distortion, gauss-markov, markov-source, real-time-coding]
lean_status: pending
---

## Statement

Let $\{X_t\}_{t \ge 1}$ be a stationary source and $d$ a distortion measure. A **causal reproduction coder** (Neuhoff–Gilbert
1982) is a sequence of deterministic maps $f_t$ with $\hat X_t = f_t(X_1, \dots, X_t)$, each taking values in a countable set.
The reproduction sequence is then encoded losslessly with variable-length codes (any delay allowed), so the rate of the coder
is
$$
r(f) = \limsup_{n \to \infty} \tfrac1n H(\hat X_1, \dots, \hat X_n),
$$
and its distortion is $\limsup_{n} \frac1n \sum_{t=1}^n \mathbb E[d(X_t, \hat X_t)]$. The **causal rate–distortion function**
$R_c(D)$ is the infimum of $r(f)$ over causal reproduction coders with distortion at most $D$.

**Problem.** Let $X_{t+1} = a X_t + W_t$ with $|a| < 1$, $W_t$ i.i.d. $\mathcal N(0, \sigma_W^2)$, started in its stationary
distribution, and let $d(x, \hat x) = (x - \hat x)^2$. Determine $R_c(D)$ for every $D \in (0, \sigma_W^2/(1 - a^2))$, in closed
form or as an explicit finite-dimensional (single-letter or finite-state) optimization. A complete answer includes a proof
that the formula is both achievable and a converse. In particular, decide whether finite-memory entropy-coded predictive
quantization (DPCM) achieves $R_c(D)$.

## Background

Causal (or real-time) source coding models systems that cannot look ahead: control loops, interactive media, and sensors
that must report each sample as it arrives. Neuhoff and Gilbert (1982) introduced the model and showed that for memoryless
sources the problem is single-letter: time-sharing of at most two memoryless scalar quantizers, followed by entropy coding,
is optimal. For sources with memory the reproduction at time $t$ may use the whole past, and no structural theorem of this
kind is known.

The problem should not be confused with the sequential or non-anticipative rate–distortion function, which uses directed
information $I(X^n \to \hat X^n)$ and randomized test channels; that problem is solved for Gauss–Markov sources and gives
only a lower bound on $R_c(D)$.

**Related questions.**
- The same problem for the stationary symmetric binary Markov source under Hamming distortion.
- Causal coding with side information (Weissman–Merhav 2005).

## What is known

- **Memoryless sources.** Time-sharing of at most two memoryless scalar quantizers achieves $R_c(D)$ exactly
  (Neuhoff–Gilbert 1982).
- **Non-anticipative lower bound.** For Gauss–Markov sources, the sequential (non-anticipative, directed-information)
  rate–distortion function $R_{\mathrm{na}}(D) = \inf \lim \frac1n I(X^n \to \hat X^n)$ is characterized by reverse
  water-filling and Kalman filtering (Derpich–Østergaard 2012; Stavrou–Charalambous–Kourtellaris 2018). It lower-bounds
  $R_c(D)$ strictly, since causal coding forces deterministic $\hat X_t = f_t(X^t)$ rather than randomized test channels. At
  high rate the gap is a scalar quantization penalty of about $\frac12 \log_2(\pi e/6) \approx 0.254$ bits (source entry).
- **Upper bounds.** Derpich and Østergaard (2012) gave improved upper bounds on the causal quadratic rate–distortion
  function for Gaussian stationary sources. Weissman and Merhav (2002, 2005) and Linder–Zamir analysed limited-delay and
  causal entropy-coded schemes (DPCM).
- **Control.** Rate–cost tradeoffs in control lead to the same causal coding questions for Gauss–Markov processes
  (Kostina–Hassibi 2019).
- **Open.** For the first-order Gauss–Markov source and the binary Markov source at any moderate $D \in (0, D_{\max})$, no
  exact formula for $R_c(D)$ is known, and it is open whether finite-memory predictive quantization achieves it. Gaps remain
  between entropy-coded DPCM upper bounds and directed-information lower bounds (source entry).
- **Pitfalls.** Do not confuse causal source coding ($\hat X_t = f_t(X^t)$ deterministic, Neuhoff–Gilbert 1982) with
  sequential or non-anticipative rate–distortion ($I(X^n \to \hat X^n)$ with randomized test channels), which is solved for
  Gauss–Markov sources.

## References

- D. L. Neuhoff and R. K. Gilbert, "Causal source codes," IEEE Trans. Inf. Theory, 1982.
- T. Weissman and N. Merhav, "On limited-delay lossy coding and filtering of individual sequences," IEEE Trans. Inf. Theory, 2002.
- T. Weissman and N. Merhav, "On causal source codes with side information," IEEE Trans. Inf. Theory, 2005.
- M. S. Derpich and J. Østergaard, "Improved upper bounds to the causal quadratic rate-distortion function for Gaussian stationary sources," IEEE Trans. Inf. Theory, 2012.
- V. Kostina and B. Hassibi, "Rate-cost tradeoffs in control," IEEE Trans. Autom. Control, 2019.
