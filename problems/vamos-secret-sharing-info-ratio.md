---
id: vamos-secret-sharing-info-ratio
title: Exact Information Ratio of Vámos Secret Sharing and the Linear–Nonlinear Gap
summary: The Vámos matroid gives a small access structure for which no ideal secret-sharing scheme exists. Its optimal share-to-secret ratio is only known to lie between 10/9 and 4/3, and closing the gap needs non-Shannon inequalities. Related questions ask for exact values on small graphs and for the largest linear-versus-nonlinear gap.
status: attempted
category: security-privacy
posed_by: Amos Beimel, Noam Livne and Carles Padró
posed_year: 2008
tags: [secret-sharing, information-ratio, matroids, vamos-matroid, non-shannon-inequalities, linear-vs-nonlinear]
lean_status: pending
---

## Statement

A monotone **access structure** $\Gamma$ on a finite set $Q$ of participants is an upward-closed
family of nonempty subsets of $Q$ (the *qualified* sets). A **perfect secret-sharing scheme**
realizing $\Gamma$ is a tuple of finite-valued random variables $(S_0, (S_i)_{i \in Q})$ with
$H(S_0) > 0$ such that $H(S_0 \mid S_A) = 0$ for every $A \in \Gamma$ and
$H(S_0 \mid S_A) = H(S_0)$ for every $A \notin \Gamma$, where $S_A = (S_i)_{i \in A}$. The
**optimal information ratio** is
$$
\sigma(\Gamma) := \inf \max_{i \in Q} \frac{H(S_i)}{H(S_0)},
$$
the infimum ranging over all perfect schemes realizing $\Gamma$. Write $\lambda(\Gamma)$ for the
same infimum restricted to *linear* schemes (shares and secret are linear functions of a uniform
vector over a finite field), so $\sigma(\Gamma) \le \lambda(\Gamma)$.

The **Vámos matroid** $V$ has ground set $E = P_1 \cup P_2 \cup P_3 \cup P_4$, where the $P_j$
are four disjoint pairs ($|E| = 8$). It has rank $4$, and every $4$-subset of $E$ is a basis
except the five sets $P_i \cup P_j$ with $\{i, j\} \ne \{3, 4\}$. For $e \in E$, the **port**
of $V$ at $e$ is the access structure $\Gamma_e$ on $Q = E \setminus \{e\}$ in which
$A \subseteq Q$ is qualified iff $r_V(A \cup \{e\}) = r_V(A)$.

**Problem.** Determine $\sigma(\Gamma_e)$ exactly for the ports of the Vámos matroid (for each
$e \in E$). It is known that $10/9 \le \sigma(\Gamma_e) \le 4/3$. An answer is the exact value
for each port, with a matching scheme and lower-bound proof.

## Background

A scheme is *ideal* if every share has the size of the secret ($\sigma = 1$ attained). Ports of
matroids are exactly the candidates for ideal access structures (Brickell and Davenport), and the
Vámos matroid is the standard example of a matroid whose ports are not ideal (Seymour 1992). Its
ports are therefore the smallest natural test case for the question of how far from ideal a
matroid port can be, and for the power of non-Shannon information inequalities: Shannon-type
linear-programming bounds alone give only $\sigma \ge 1$ there. The existing catalog entry
`secret-sharing-optimal-info-ratio` asks about the worst-case growth of $\sigma$ with the number
of parties. This entry asks for exact values on small, fixed access structures instead.

**Related questions.** (i) Determine $\sigma(G)$ exactly for the smallest graph access
structures where it is unknown: for a graph $G = (V, E)$, the qualified sets are those
containing both ends of some edge. The source points to some 6-vertex graphs. (ii) Determine
the largest possible multiplicative gap $\lambda(\Gamma)/\sigma(\Gamma)$ between linear and
general schemes. Can it be super-constant, or exponential, as the number of parties
$n \to \infty$?

## What is known

- **Small access structures:** exact $\sigma(\Gamma)$ is known for all access structures on
  $n \le 4$ parties and for all graphs on $n \le 5$ vertices (Jackson and Martin 1996; van Dijk
  1995; Csirmaz and Tardos).
- **Vámos ports are not ideal:** Seymour (1992) proved that no ideal scheme exists for them (in
  particular no ideal linear scheme).
- **Vámos lower bound $10/9$:** Beimel, Livne and Padró (2008) and Metcalf-Burton (2011) used
  non-Shannon inequalities (Zhang–Yeung; Dougherty–Freiling–Zeger) to prove that even nonlinear
  schemes satisfy $\sigma \ge 10/9$; the same sources record an upper
  bound of $4/3$, leaving $[10/9, 4/3]$ open.
- **Linear versus nonlinear:** Beimel and Ishai (2001) proved that nonlinear schemes can beat
  linear ones on specific access structures. The largest known multiplicative separation
  $\lambda(\Gamma)/\sigma(\Gamma)$ is small: sub-exponential only under algebraic assumptions, and
  $O(1)$ for explicit graphs.
- **Tools:** conditional and non-Shannon information inequalities for entropic and almost-entropic
  points (Kaced and Romashchenko 2013); constructions for very dense graphs (Beimel, Farràs and
  Mintz 2016).
- **Pitfalls.** Linear-programming lower bounds that use only Shannon inequalities give
  $\sigma(\text{Vámos}) \ge 1$, which is useless. Beating $1$ for non-representable matroids
  requires non-Shannon inequalities for $\sigma$, or Ingleton-type inequalities for the linear
  ratio $\lambda$.

## References

- A. Beimel, "Secret-sharing schemes: A survey," IWCC, 2011.
- A. Beimel, N. Livne, and C. Padró, "Matroids can be far from ideal secret sharing," TCC, 2008.
- T. Kaced and A. Romashchenko, "Conditional information inequalities for entropic and almost
  entropic points," IEEE Trans. Inf. Theory, 2013.
- A. Beimel, O. Farràs, and Y. Mintz, "Secret-sharing schemes for very dense graphs," J.
  Cryptology, 2016.
