---
id: randomized-communication-direct-sum
title: Direct Sum Conjecture for Randomized Communication Complexity of Total Functions
summary: Computing k independent copies of a two-party function should cost about k times as much communication as one copy. For randomized protocols and total Boolean functions this is still unproved; the best general bound gives only the square root of k, and known counterexamples are partial functions.
status: attempted
category: source-coding
posed_by: Folklore (direct sum question; Karchmer, Raz and Wigderson)
posed_year: 1991
tags: [communication-complexity, information-complexity, direct-sum, interactive-compression]
lean_status: pending
---

## Statement

Let $f : \mathcal X \times \mathcal Y \to \{0, 1\}$ be a **total** Boolean function on finite sets.
For $\varepsilon \in (0, 1/2)$, let $R_\varepsilon(f)$ be its bounded-error public-coin randomized
communication complexity: the least worst-case number of bits exchanged by a two-party protocol that,
on every input $(x, y)$, outputs $f(x, y)$ with probability at least $1 - \varepsilon$. For $k \ge 1$
let
$$
f^k\big((x_1, \dots, x_k), (y_1, \dots, y_k)\big) = \big(f(x_1, y_1), \dots, f(x_k, y_k)\big),
$$
and define $R_\varepsilon(f^k)$ in the same way, with the protocol required to output the whole
vector correctly with probability at least $1 - \varepsilon$.

**Direct Sum Conjecture (prove or disprove).** Fix $\varepsilon \in (0, 1/2)$ (e.g. $\varepsilon = 1/3$).
There is a constant $c > 0$ such that for every total Boolean function $f$ and every $k \ge 1$,
$$
R_\varepsilon(f^k) \ \ge\ c \cdot k \cdot R_\varepsilon(f).
$$
The weaker form $R_\varepsilon(f^k) = \Omega\big(k \cdot (R_\varepsilon(f) - O(1))\big)$ also answers the
question. A disproof is a family of total Boolean functions $f$ and $k = k(f)$ with
$R_\varepsilon(f^k) = o(k \cdot R_\varepsilon(f))$.

## Background

Direct sum questions ask whether solving $k$ independent instances costs $k$ times as much as one.
In communication complexity the question goes back to Karchmer, Raz and Wigderson's work on circuit
depth, and information complexity was developed largely to attack it. Braverman and Rao (2014)
proved that the amortized cost $\lim_k R_\varepsilon(f^k)/k$ equals the internal information complexity
$\mathrm{IC}_\varepsilon(f)$, so the direct sum conjecture for $f$ is equivalent to the single-copy
compression statement $R_\varepsilon(f) = O(\mathrm{IC}_\varepsilon(f))$.

This entry asks for total functions only. A related catalog entry,
`interactive-info-complexity-compression`, asks whether protocols compress to their *external*
information cost; the direct sum question concerns *internal* information cost, where Ganor, Kol and
Raz (2014) already separated communication from information for a partial function.

**Related questions.** Prove $R_\varepsilon(f) = O(\mathrm{IC}_\varepsilon(f))$ for all total $f$, or lift a
Ganor–Kol–Raz-type separation to a total Boolean function.

## What is known

- **Amortization.** With error $\varepsilon$ required *per coordinate*,
  $\lim_{k \to \infty} R_\varepsilon(f^k)/k = \mathrm{IC}_\varepsilon(f)$ (Braverman–Rao 2014). With *global* error
  (all $k$ outputs correct with probability $1-\varepsilon$, the model in the Statement) the amortized cost is
  instead $\Theta(\mathrm{IC}_0(f))$, zero-error information complexity (Suruga 2026, arXiv:2608.04141, preprint).
  (Corrected 2026-12-12: this entry previously applied the per-coordinate identity to the global-error model.)
  In the global-error model, $R_\varepsilon(f)\le C\max_\mu\mathrm{IC}^\mu_\varepsilon(f)$ for all total $f$ suffices for the
  conjecture, and $R_\varepsilon(f)\le\mathrm{IC}_0(f)/c$ is necessary ([attempt](../attempts/randomized-communication-direct-sum/2026-12-12-claude-opus-5-5-global-error-sandwich.md);
  necessity is a sketch via Suruga Prop. 10). The two differ: for $f=\mathrm{HD}_{\le1}$ on $n$ bits,
  $R_{1/3}\le19$ but $\mathrm{IC}_0\ge\log n-1$. Suruga notes it is open whether any total function separates $R$
  from $\mathrm{IC}_0$.
- **Recent related results.** Sherstov (2026, arXiv:2611.30432, preprint) gives
  $\mathrm{IC}_\varepsilon(F^k)=\Theta(k\,\mathrm{IC}_{\varepsilon/k}(F))$; Mackenzie and Saffidine (STOC 2025) refute only the
  exact deterministic form of direct sum. See also [codex-new-r1-g](../attempts/randomized-communication-direct-sum/2026-12-12-codex-new-r1-g.md).
- **Square-root direct sum.** $R_\varepsilon(f^k) = \tilde\Omega(\sqrt k \cdot R_\varepsilon(f))$, via protocol
  compression $R \le \tilde O(\sqrt{\mathrm{IC} \cdot C})$ (Barak–Braverman–Chen–Rao 2010). For total
  Boolean functions the gap between $\tilde\Omega(\sqrt k \cdot R_\varepsilon(f))$ and $\Omega(k \cdot R_\varepsilon(f))$
  is open.
- **Counterexample for partial functions.** Ganor, Kol and Raz (2014) proved an exponential separation
  between communication and information complexity, disproving direct sum for *partial* functions /
  relations. Extensions by Rao–Sinha (2015) remain partial.
- **Textbook account.** Rao and Yehudayoff (2020) survey information complexity and direct sums.
- **Pitfalls.** Do not cite Ganor–Kol–Raz (2014) as refuting direct sum for *total* Boolean functions:
  their counterexample is a promise problem / relation. Distinguish *internal* from *external*
  information cost.

## References

- B. Barak, M. Braverman, X. Chen, and A. Rao, "How to compress interactive communication," STOC, 2010.
- M. Braverman and A. Rao, "Information equals amortized communication," IEEE Trans. Inf. Theory, 2014.
- A. Ganor, G. Kol, and R. Raz, "Exponential separation of information and communication," FOCS, 2014.
- A. Rao and A. Yehudayoff, *Communication Complexity*, Cambridge Univ. Press, 2020.
