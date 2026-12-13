---
id: communication-constrained-closeness-testing
title: Sample Complexity of Closeness Testing under Communication Constraints
summary: Many users each hold one sample and may send only a few bits to a referee who must decide whether two unknown distributions are equal or far apart. Uniformity testing in this setting is solved; for closeness testing, and for the value of multi-round interaction, tight bounds are open.
status: attempted
category: statistical-info-theory
posed_by: Jayadev Acharya, Clément L. Canonne, and Himanshu Tyagi
posed_year: 2020
tags: [distribution-testing, communication-constraints, interactivity, closeness-testing, sample-complexity]
lean_status: pending
---

## Statement

Let $k \ge 2$, $\varepsilon \in (0, 1)$ and $1 \le \ell < \log_2 k$. There are $2n$ users: users
$1, \dots, n$ each hold one sample drawn i.i.d. from an unknown distribution $P$ on $[k]$, and users
$n+1, \dots, 2n$ each hold one sample drawn i.i.d. from an unknown distribution $Q$ on $[k]$; each
user knows which group it is in. Each user sends one message of at most $\ell$ bits to a central
referee, and all parties share public randomness $U$.

- In a **non-interactive** protocol each user's message is a function of its sample and $U$.
- In a **sequentially interactive** protocol the users speak once each, in a fixed order, and a
  user's message may also depend on all earlier messages.

The referee must accept with probability at least $2/3$ if $P = Q$ and reject with probability at
least $2/3$ if $\|P - Q\|_{\mathrm{TV}} \ge \varepsilon$. Let $n^*_{\mathrm{NI}}(k, \varepsilon, \ell)$
and $n^*_{\mathrm{SI}}(k, \varepsilon, \ell)$ be the least $n$ for which such a protocol exists.

**Problem.** Determine $n^*_{\mathrm{NI}}(k, \varepsilon, \ell)$ and
$n^*_{\mathrm{SI}}(k, \varepsilon, \ell)$ up to constant factors for all $k$, $\varepsilon$ and
$\ell < \log_2 k$, and thereby determine exactly how much sequential interaction helps for
closeness testing.

## Background

Distribution testing under local information constraints models federated and sensor settings
in which each data holder can transmit only a few bits. For uniformity and identity testing the
picture is sharp: Acharya, Canonne and Tyagi (2020) found a polynomial separation between private-
and public-coin non-interactive protocols, and Acharya, Canonne, Liu, Sun and Tyagi (2021) showed
that sequential interaction gives no further gain for uniformity testing. For closeness testing,
where neither distribution is known, matching bounds across all parameter regimes are not known.

The catalog entry `ldp-interactivity-separation` asks the analogous interactivity question under
local differential privacy rather than a communication budget.

**Related questions (from the source).**
- Independence testing on $[k] \times [k]$ under $\ell$-bit sequential versus blackboard
  communication: tight upper and lower bounds across all $(k, \ell, \varepsilon)$.
- *Blackboard protocols.* When users may speak several times within a total budget of $\ell$ bits
  each, does multi-round interaction give a strict polynomial separation over one-pass sequential
  protocols for identity or closeness testing?

## What is known

- **Unconstrained uniformity testing:** $n = \Theta(\sqrt k/\varepsilon^2)$ samples
  (Paninski 2008).
- **Non-interactive $\ell$-bit uniformity testing, $\ell \le \log_2 k$:** private-coin protocols need
  $\Theta\bigl(\frac{k^{3/2}}{\varepsilon^2 2^\ell}\bigr)$ samples, while public-coin protocols need
  $\Theta\bigl(\frac{k}{\varepsilon^2 2^{\ell/2}}\bigr)$ (Acharya, Canonne and Tyagi 2020).
- **Sequential interaction:** with public coins, uniformity testing under $\ell$-bit communication constraints still takes
  $\Theta\bigl(\frac{k}{\varepsilon^2 2^{\ell/2}}\bigr)$ samples, matching non-interactive
  public-coin protocols up to constants (Acharya, Canonne, Liu, Sun and Tyagi 2021). Note: contrary to an earlier catalog misattribution, the only interactivity separation proved in Acharya–Canonne–Liu–Sun–Tyagi (2021) is for uniformity testing under *leaky-query* channels, not for $\ell$-bit closeness testing.
- **Fisher-information lower bounds** for learning distributions under communication constraints
  (Barnes, Han and Özgür 2020).
- **Pitfalls:** always specify whether shared public randomness is available (without it,
  non-interactive uniformity testing degrades from $\Theta(k/(\varepsilon^2 2^{\ell/2}))$ to
  $\Theta(k^{3/2}/(\varepsilon^2 2^\ell))$ for $\ell \le \log_2 k$) and whether each user holds one
  sample or $m > 1$ samples (source).

## References

- J. Acharya, C. L. Canonne, and H. Tyagi, "Inference under information constraints I & II: Lower
  bounds and communication constraints," IEEE Trans. Inf. Theory, 2020.
- J. Acharya, C. L. Canonne, Y. Liu, Z. Sun, and H. Tyagi, "Interactive inference under
  information constraints," IEEE Trans. Inf. Theory, 2021.
- C. L. Canonne, "A survey on distribution testing: Your data is big. But is it blue?," Theory of
  Computing Library, 2020.
- L. P. Barnes, Y. Han, and A. Özgür, "Lower bounds for learning distributions under communication
  constraints via Fisher information," J. Mach. Learn. Res., 2020.
