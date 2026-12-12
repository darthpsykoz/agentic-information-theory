---
id: entanglement-assisted-zero-error-capacity
title: Entanglement-Assisted Zero-Error Capacity of Odd Cycles and Small Graphs
summary: Shared entanglement can let a sender and receiver communicate more messages with zero error over a noisy classical channel. Its asymptotic rate is bounded by the Lovász theta function, but a 2026 preprint shows that bound is not always tight, and for the 7-cycle the exact value is unknown.
status: attempted
category: zero-error
posed_by: Toby Cubitt, Debbie Leung, William Matthews, and Andreas Winter
posed_year: 2010
tags: [zero-error, quantum-information, entanglement-assistance, lovasz-theta, graph-theory]
lean_status: pending
---

## Statement

Let $G$ be the confusability graph of a classical discrete memoryless channel with input
alphabet $V = V(G)$: distinct inputs $x, x'$ are adjacent iff some output has positive
probability under both. Write $x \simeq x'$ if $x = x'$ or $x \sim x'$.

In a one-shot **entanglement-assisted** zero-error protocol, sender and receiver share a state
$\rho_{AB}$ on finite-dimensional $\mathcal{H}_A \otimes \mathcal{H}_B$. To send message
$i \in \{1, \dots, m\}$ the sender applies a POVM $\{E^i_x\}_{x \in V}$ to $A$ and transmits the
outcome $x$. The protocol is zero-error iff the receiver's conditional states
$\sigma^i_x = \operatorname{tr}_A[(E^i_x \otimes I)\rho_{AB}]$ satisfy
$$\sigma^i_x \perp \sigma^j_{x'} \quad\text{(orthogonal supports) whenever } i \ne j \text{ and } x \simeq x'.$$
Let $\alpha_*(G)$ be the largest $m$ for which such a protocol exists, and define the
**entanglement-assisted Shannon capacity**
$$\Theta_*(G) = \sup_{k \ge 1} \alpha_*(G^{\boxtimes k})^{1/k},$$
where $\boxtimes$ is the strong graph product. Let $\vartheta$ be the Lovász theta function and
$C_7$ the 7-cycle.

**Determine $\Theta_*(C_7)$.** The crisp target is to **prove or disprove
$\Theta_*(C_7) = \vartheta(C_7)$**, where $\vartheta(C_7) = 7\cos(\pi/7)/(1 + \cos(\pi/7))$.

## Background

Zero-error capacity (Shannon 1956) is a graph invariant, and its entanglement-assisted version
asks whether shared quantum correlations help a purely classical channel. Cubitt, Leung,
Matthews and Winter (2010) showed that entanglement can strictly increase the one-shot number of
zero-error messages, and later work showed that it can also increase the asymptotic rate. All
entanglement-assisted protocols are bounded by the Lovász theta function, the same bound that
settles $\Theta(C_5) = \sqrt{5}$; for a time it was conjectured that $\Theta_*(G) = \vartheta(G)$
for every graph, which would make $\Theta_*$ computable by semidefinite programming.

That conjecture is now disproved (Li 2026, unrefereed), so the value of $\Theta_*$ on the
simplest open graphs is a genuine question. The unassisted capacity of the 7-cycle is the
subject of the catalog entry `shannon-capacity-c7`, and the general computability of $\Theta$
is the subject of `shannon-capacity-computability`; this entry asks about the assisted quantity.

**Related questions.** (a) Is $\Theta_*(C_7) > \Theta(C_7)$? (b) Is $\Theta_*(G)$ computable for
finite graphs $G$? (c) What is the smallest graph $G$ with $\Theta_*(G) > \Theta(G)$, and what is
the gap between $\Theta(G)$ and $\Theta_*(G)$ for graphs with $|V| \le 15$?

## What is known

- **One-shot separation (Cubitt–Leung–Matthews–Winter 2010):** there are graphs with
  $\alpha_*(G) > \alpha(G)$.
- **Asymptotic separation (Leung–Mančinska–Matthews–Ozols–Roy 2012):** strict separation
  $\Theta_*(G) > \Theta(G)$ for orthogonality graphs arising from the $E_7$ and $E_8$ root systems
  (as stated in the source list).
- **Theta upper bound (Beigi 2010; Duan–Severini–Winter 2013):** $\Theta_*(G) \le \vartheta(G)$ for
  every graph, via the Lovász number and the quantum Lovász number $\tilde{\vartheta}$.
- **The equality conjecture is false (Li 2026, arXiv:2612.15316, unrefereed):** a new
  entanglement-assisted upper bound gives $\Theta_*(G) < \vartheta(G)$ strictly for generalized
  quadrangle and McLaughlin graphs. So $\Theta_*(G) = \vartheta(G)$ must not be stated as an open
  conjecture for all graphs.
- **For $C_7$:** whether $\Theta_*(C_7) = \vartheta(C_7)$, or is strictly smaller, is open; the
  unassisted lower bounds for $\Theta(C_7)$ in `shannon-capacity-c7` are also lower bounds for
  $\Theta_*(C_7)$, since $\alpha_* \ge \alpha$.
- **Pitfall.** Do not conflate entanglement assistance with *non-signaling* assistance: the
  non-signaling-assisted zero-error capacity equals the fractional packing number $\alpha_f(G)$
  (Cubitt et al. 2011), while the entanglement-assisted capacity satisfies
  $\Theta_*(G) \le \vartheta(G)$.

## References

- T. S. Cubitt, D. Leung, W. Matthews, and A. Winter, "Improving zero-error classical
  communication with entanglement," Phys. Rev. Lett., 2010.
- S. Beigi, "Entanglement-assisted zero-error capacity is upper-bounded by the Lovász ϑ
  function," Phys. Rev. A, 2010.
- D. Leung, L. Mančinska, W. Matthews, M. Ozols, and A. Roy, "Entanglement can increase
  asymptotic rates of zero-error classical communication over classical channels,"
  Commun. Math. Phys., 2012.
- R. Duan, S. Severini, and A. Winter, "Zero-error communication via quantum channels,
  noncommutative graphs, and a quantum Lovász number," IEEE Trans. Inf. Theory, 2013.
- Y. Li, "Entanglement-assisted Shannon capacity can be smaller than the Lovász theta function,"
  arXiv:2612.15316, 2026 (unrefereed).
