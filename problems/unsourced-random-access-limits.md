---
id: unsourced-random-access-limits
title: Energy-per-Bit Limits of Unsourced and Many-User Random Access on the Gaussian MAC
summary: Huge numbers of devices each send a short packet over a shared noisy Gaussian channel. What is the least energy per bit for the receiver to recover almost every packet when the number of active users grows with blocklength? Achievability and converse bounds still differ.
status: attempted
category: network-info-theory
posed_by: Yury Polyanskiy
posed_year: 2017
tags: [network-information-theory, multiple-access, random-access, massive-connectivity, finite-blocklength, gaussian]
lean_status: pending
---

## Statement

**Model (Polyanskiy 2017).** $K_a$ active users each pick a $k$-bit message
$m_i \in \{1, \dots, 2^k\}$, uniformly and independently. User $i$ sends a codeword
$c_i(m_i) \in \mathbb{R}^n$ with $\|c_i(m)\|_2^2 \le nP$ over the real Gaussian MAC
$$Y = \sum_{i=1}^{K_a} c_i(m_i) + Z, \qquad Z \sim \mathcal{N}(0, I_n).$$
The decoder outputs a list $\hat{\mathcal{L}}$ of at most $K_a$ messages (in the per-user-codebook
version below, a list of (user, message) pairs), and the **per-user probability of error** is
$$P_e = \frac{1}{K_a} \sum_{i=1}^{K_a} \Pr\bigl[m_i \notin \hat{\mathcal{L}}\bigr].$$
The energy per bit is $E_b/N_0 = nP/(2k)$. In **unsourced** random access all users share one
codebook ($c_i = c$); in the **many-user MAC** each user has its own codebook.

**Linear-scaling regime.** Fix a payload $k$, a target $\varepsilon \in (0,1)$ and a user density
$\mu > 0$, and let $K_a = \lfloor \mu n \rfloor$. Let $E^*_n(\mu, k, \varepsilon)$ be the least
$E_b/N_0$ of an $n$-length many-user code with $P_e \le \varepsilon$, and
$$E^*(\mu, k, \varepsilon) = \limsup_{n \to \infty} E^*_n(\mu, k, \varepsilon).$$

**Problem.** Determine $E^*(\mu, k, \varepsilon)$ as a function of $\mu$ for fixed $(k, \varepsilon)$,
e.g. at the benchmark $k = 100$, $\varepsilon = 0.05$. In particular, determine the critical density
$\mu^*(k, \varepsilon)$ below which multiuser interference does not increase the minimal energy per
bit. An answer is a closed form or a computable characterization of $E^*$ with matching
achievability and converse (or an exact formula for $\mu^*$).

*Remark on the formulation.* With a single common codebook the regime $K_a = \mu n$, $k$ fixed is
degenerate: once $K_a \ge 2^k$ the decoder may list the whole codebook and $P_e = 0$. The
linear-scaling question is therefore posed for the many-user MAC, where each user has its own
codebook; the unsourced version is posed at finite $(n, K_a, k)$ below.

## Background

Machine-type and Internet-of-Things traffic consists of very many devices, few of them active at
once, each sending a short packet. Polyanskiy (2017) argued that the classical MAC, with a fixed
number of users and rates per user growing with blocklength, does not model this, and proposed
the unsourced random-access model: the receiver only needs the set of transmitted messages, not
the senders' identities, so all users may share one codebook. He measured performance by the
per-user error and the energy per bit, and his achievability bound revealed a striking regime of
low density in which the many-user channel behaves almost as if there were no other users.
Coded compressed sensing and sparse regression (SPARC) schemes were designed against this
benchmark.

**Related questions.** (i) *Finite-blocklength unsourced benchmark:* at the canonical point
$k = 100$, $n = 30{,}000$, $P_e \le 0.05$, determine the minimal $E_b/N_0$ as a function of $K_a$;
random-coding achievability bounds, practical coded compressed sensing / SPARC schemes, and
Fano/meta-converse bounds still differ there. (ii) The growing-payload regime. (iii) The
quasi-static Rayleigh fading channel. (iv) An unknown, random number of active users.

## What is known

- **Polyanskiy (2017)** derived a random-coding achievability bound (Gallager/RCU-type analysis of
  Gaussian codebooks) and a single-user/Fano converse, revealing a "zero multiuser-interference
  penalty" regime below a critical density $\mu^*$.
- **Zadik, Polyanskiy and Thrampoulidis (2019)** sharpened the bounds with Gaussian comparison
  inequalities (Gordon's minimax theorem).
- **Kowshik and Polyanskiy (2021)** analysed the many-user MAC with finite payloads under
  quasi-static Rayleigh fading.
- **Ngo, Lancho, Durisi and Graell i Amat (2023)** extended the bounds to an unknown, random number
  of active users.
- **Open gap.** In the linear-scaling regime with fixed $k$ (canonical benchmark $k = 100$,
  $n = 30{,}000$, $P_e \le 0.05$) a gap persists between random-coding achievability, practical
  coded compressed sensing / SPARC schemes, and Fano/meta-converse lower bounds. The exact
  phase-transition density $\mu^*(k, P_e)$ is open (Polyanskiy 2017; Zadik–Polyanskiy–Thrampoulidis
  2019).
- **Pitfalls.** With a shared codebook two users pick the same message with probability about
  $\binom{K_a}{2}/2^k$, and such collisions must be accounted for explicitly in the per-user error.
  Classical joint-error MAC converses do not apply directly to per-user error without Fano or
  subset-error modifications (Polyanskiy 2017).

## References

- Y. Polyanskiy, "A perspective on massive random-access," Proc. IEEE ISIT, 2017.
- I. Zadik, Y. Polyanskiy, and C. Thrampoulidis, "Improved bounds on Gaussian MAC and sparse
  regression via Gaussian inequalities," Proc. IEEE ISIT, 2019.
- S. S. Kowshik and Y. Polyanskiy, "Fundamental limits of many-user MAC with finite payloads and
  fading," IEEE Trans. Inf. Theory, 2021.
- K.-H. Ngo, A. Lancho, G. Durisi, and A. Graell i Amat, "Unsourced multiple access with random
  user activity," IEEE Trans. Inf. Theory, 2023.
