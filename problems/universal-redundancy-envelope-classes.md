---
id: universal-redundancy-envelope-classes
title: Exact Minimax Redundancy of Universal Compression for Power-Law Envelope Classes
summary: A universal code must compress well for every source in a class without knowing which one is active. For memoryless sources on infinite alphabets whose probabilities obey a power-law cap, the growth order of the unavoidable excess code length is studied, but its exact leading constant is unknown.
status: attempted
category: source-coding
posed_by: Stéphane Boucheron, Aurélien Garivier and Elisabeth Gassiat
posed_year: 2009
tags: [source-coding, universal-compression, minimax-redundancy, infinite-alphabet, envelope-classes, shtarkov-sum]
lean_status: pending
---

## Statement

For a class $\mathcal P$ of distributions on a countable alphabet $\mathcal A$, let $\mathcal P^n = \{P^{\otimes n} : P \in \mathcal P\}$
and define the **expected minimax redundancy** and the **worst-case (Shtarkov) redundancy**
$$
R_n(\mathcal P) = \inf_{Q} \sup_{P \in \mathcal P} D(P^{\otimes n} \,\|\, Q), \qquad
R_n^*(\mathcal P) = \log \sum_{x^n \in \mathcal A^n} \sup_{P \in \mathcal P} P^{\otimes n}(x^n),
$$
where $Q$ ranges over distributions on $\mathcal A^n$.

Fix $\alpha > 1$ and $C > 0$ with $C\,\zeta(\alpha) \ge 1$, and let $f(j) = C j^{-\alpha}$ for $j \in \mathbb N = \{1, 2, \dots\}$.
The **envelope class** is $\Lambda_f = \{P \text{ on } \mathbb N : P(j) \le f(j) \text{ for all } j\}$.

**Problem.** Determine the exact first-order asymptotics of $R_n(\Lambda_f)$ and of $R_n^*(\Lambda_f)$ as $n \to \infty$:
find explicit functions $g(n) = g_{\alpha, C}(n)$ and $g^*(n)$ with
$$
\lim_{n \to \infty} \frac{R_n(\Lambda_f)}{g(n)} = 1, \qquad \lim_{n \to \infty} \frac{R_n^*(\Lambda_f)}{g^*(n)} = 1,
$$
including the sharp leading constant. A full answer also decides whether $R_n$ and $R_n^*$ have the same leading term.

## Background

Universal lossless compression asks for one code that is good for every source in a class; its excess expected code
length over the best code for the true source is the redundancy. For a fixed finite alphabet the problem is classical and
solved to $o(1)$ precision (Clarke–Barron 1994; Xie–Barron 2000). Over infinite or growing alphabets, the class of all
memoryless sources has infinite redundancy, so some restriction is needed. Boucheron, Garivier and Gassiat (2009)
introduced envelope classes, which cap the tail of the source, and showed how the redundancy depends on the envelope. The
power-law envelope is the canonical heavy-tailed case; the exact constant is what separates competing coding schemes.

The catalog entry `universal-lossy-redundancy` treats lossy (d-semifaithful) universal coding over a finite alphabet, and
`minimax-kl-large-alphabet` the per-sample KL estimation risk at alphabet size proportional to $n$; neither covers the
lossless redundancy of envelope classes. The capacity-achieving prior for i.i.d. Bernoulli samples is
`bernoulli-capacity-prior-atoms`.

**Related questions.**
- **Large alphabets.** Exact asymptotics, with sharp constants and $o(1)$ terms, of $R_n$ and $R_n^*$ for i.i.d. sources on an
  alphabet of size $k = k(n)$ across the whole phase diagram, $k/n \to c \in (0, \infty)$ and $k = \omega(n)$.
- **Renewal processes.** Sharp second-order terms, and the worst-case versus average-case gap, for binary renewal processes
  with moment or tail constraints on the inter-arrival times.
- **Non-stationary or switching Markov sources.** Exact leading constants of the redundancy.

## What is known

- **Fixed finite alphabet.** For fixed $k$, $R_n = \frac{k-1}{2} \log \frac{n}{2\pi e} + \log \frac{\Gamma(1/2)^k}{\Gamma(k/2)} + o(1)$
  (Clarke–Barron 1994; Xie–Barron 2000). Correction: the source list wrote the constant as $\log(\Gamma(k/2)/\sqrt\pi)$; the
  constant above is the log of the Jeffreys-prior normalizer $\int \prod_i p_i^{-1/2}\,dp = \Gamma(1/2)^k/\Gamma(k/2)$.
- **Large alphabets.** For $k = \Theta(n)$ or $k \gg n$, Orlitsky, Santhanam and Zhang (2004) and Szpankowski and Weinberger
  (2012) established the exact order of the redundancy, $\Theta(n \log(k/n))$ for $k \gg n$.
- **Patterns.** Orlitsky, Santhanam and Zhang (2004) studied the redundancy of the pattern (index-invariant) of the sequence,
  which is sublinear in $n$; their lower bound is of order $n^{1/3}$ and their upper bound, from counting integer partitions, of
  order $\sqrt n$. (The source list states the pattern redundancy as $\Theta(n^{1/3})$.)
- **Renewal processes.** $R_n = \Theta(\sqrt n)$ (Csiszár–Shields 1996). For unconstrained renewal processes, Flajolet and
  Szpankowski (2002) determined the exact leading $\Theta(\sqrt n)$ Shtarkov constant by Mellin transforms.
- **Envelope classes.** Boucheron, Garivier and Gassiat (2009) introduced envelope classes $\Lambda_f$, including the power-law
  case $P(j) \le C j^{-\alpha}$ with $\alpha > 1$, and bounded their redundancy. Exact leading constants and sharp second-order
  terms remain open for these classes (source entry).
- **Pitfalls.** Distinguish worst-case Shtarkov redundancy $R_n^*$ from average-case (Bayes or minimax) redundancy $R_n$: they
  agree to $o(1)$ for fixed finite $k$ but can differ for large or infinite alphabets. Also distinguish symbol redundancy from
  pattern redundancy.

## References

- B. S. Clarke and A. R. Barron, "Jeffreys' prior is asymptotically least favorable under entropy risk," J. Statist. Plann. Inference, 1994.
- Q. Xie and A. R. Barron, "Asymptotic minimax regret for data compression, gambling, and prediction," IEEE Trans. Inf. Theory, 2000.
- I. Csiszár and P. C. Shields, "Redundancy rates for renewal and other processes," IEEE Trans. Inf. Theory, 1996.
- P. Flajolet and W. Szpankowski, "Analytic variations on redundancy rates of renewal processes," IEEE Trans. Inf. Theory, 2002.
- A. Orlitsky, N. P. Santhanam, and J. Zhang, "Universal compression of memoryless sources over unknown alphabets," IEEE Trans. Inf. Theory, 2004.
- S. Boucheron, A. Garivier, and E. Gassiat, "Coding on countably infinite alphabets," IEEE Trans. Inf. Theory, 2009.
- W. Szpankowski and M. J. Weinberger, "Minimax pointwise redundancy for memoryless models over large alphabets," IEEE Trans. Inf. Theory, 2012.
