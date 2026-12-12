---
id: shannon-capacity-c9
title: The Shannon Capacity of the 9-Cycle and Larger Odd Cycles
summary: The zero-error capacity of the 9-cycle is known only to lie between about 4.3267 and the Lovász theta bound 4.3601. For no odd cycle longer than five is it known whether the capacity falls strictly below theta, and how that gap behaves for long cycles is open.
status: attempted
category: zero-error
posed_by: Claude Shannon
posed_year: 1956
tags: [zero-error, graph-theory, lovasz-theta, odd-cycles, strong-product]
lean_status: pending
---

## Statement

For a finite simple graph $G$, let $\alpha(G)$ be its independence number and $G^{\boxtimes m}$
its $m$-fold strong product. The Shannon zero-error capacity is
$$\Theta(G) = \sup_{m \ge 1} \alpha(G^{\boxtimes m})^{1/m} = \lim_{m \to \infty} \alpha(G^{\boxtimes m})^{1/m}.$$
Let $C_9$ be the cycle on $9$ vertices and $\vartheta$ the Lovász theta function, with
$$\vartheta(C_9) = \frac{9\cos(\pi/9)}{1 + \cos(\pi/9)} \approx 4.36009 .$$

**Determine $\Theta(C_9)$.** The crisp target is to **prove or disprove $\Theta(C_9) < \vartheta(C_9)$**;
an exact value of $\Theta(C_9)$ would settle it.

## Background

Shannon introduced zero-error capacity in 1956, and Lovász settled the 5-cycle in 1979 with
$\Theta(C_5) = \vartheta(C_5) = \sqrt{5}$. Every longer odd cycle is open. The catalog entry
`shannon-capacity-c7` covers the 7-cycle, whose frozen statement asks whether
$\Theta(C_7) < \vartheta(C_7)$. This entry asks the same question for the next case, $C_9$, and
collects the questions about long odd cycles.

$C_9$ is a natural separate target: its small strong powers have unusually good independent
sets ($\alpha(C_9^{\boxtimes 3}) = 81$), so the lower bound is already within about $0.034$ of
$\vartheta(C_9)$. Yet no technique is known that beats $\vartheta$ on any odd cycle.

**Related questions.** (a) Is $\Theta(C_{2k+1}) < \vartheta(C_{2k+1})$ for *any* odd cycle with
$k \ge 3$? (b) How does the gap $\vartheta(C_{2k+1}) - \Theta(C_{2k+1})$ behave as $k \to \infty$?

## What is known

- **$C_5$ (Shannon 1956; Lovász 1979):** $\Theta(C_5) = \vartheta(C_5) = \sqrt{5}$.
- **Upper bound (Lovász 1979):** $\Theta(C_{2k+1}) \le \vartheta(C_{2k+1}) =
  \frac{(2k+1)\cos(\pi/(2k+1))}{1 + \cos(\pi/(2k+1))}$; for $C_9$ this is $\approx 4.36009$,
  against $\alpha(C_9) = 4$.
- **Lower bounds for $C_9$:** $\alpha(C_9^{\boxtimes 2}) = 18$ gives $\Theta(C_9) \ge 3\sqrt{2}
  \approx 4.2426$. Baumert, McEliece, Rodemich, Rumsey, Stanley and Taylor (1971) proved
  $\alpha(C_9^{\boxtimes 3}) = 81$, so $\Theta(C_9) \ge 81^{1/3} \approx 4.32675$, and gave general
  packing constructions for odd cycles.
- **Current gap for $C_9$:** $4.32675 \le \Theta(C_9) \le 4.36009$ (as summarized in the source list).
- **Other odd cycles:** constructions were extended for $C_7, C_{11}, C_{13}, C_{15}$ by Mathew and
  Östergård (2017) and for $C_7^{\boxtimes 10}$ by Itty, Rosin, Carstensen and Reichman
  (arXiv:2607.21517, 2026). For $C_7$ see `shannon-capacity-c7`.
- **No known bound beats $\vartheta$ on odd cycles:** Haemers' minrank bound does not improve on
  $\vartheta(C_{2k+1})$ for odd cycles, unlike for the Schläfli graph (Haemers 1979, as summarized
  in the source list). Strict inequality $\Theta(C_{2k+1}) < \vartheta(C_{2k+1})$ is not known for
  any $k \ge 3$.

## References

- C. E. Shannon, "The zero error capacity of a noisy channel," IRE Trans. Inf. Theory, 1956.
- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. Inf. Theory, 1979.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph,"
  IEEE Trans. Inf. Theory, 1979.
- L. D. Baumert, R. J. McEliece, E. Rodemich, H. C. Rumsey, R. Stanley, and H. Taylor,
  "A combinatorial packing problem," Computers in Algebra and Number Theory, 1971.
- K. A. Mathew and P. R. J. Östergård, "New lower bounds for the Shannon capacity of odd cycles,"
  Des. Codes Cryptogr., 2017.
- N. Itty, C. D. Rosin, C. Carstensen, and D. Reichman, "Improved lower bounds for the Shannon
  capacity of odd cycles," arXiv:2607.21517, 2026.
