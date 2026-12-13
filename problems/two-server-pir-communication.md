---
id: two-server-pir-communication
title: Optimal Communication Complexity of 2-Server Private Information Retrieval
summary: A user retrieves one bit from a database copied on two servers that do not talk to each other, so that neither server learns which bit. The best schemes use communication far below the database size, yet the best lower bound is only logarithmic, and the true cost is unknown.
status: attempted
category: security-privacy
posed_by: Benny Chor, Oded Goldreich, Eyal Kushilevitz, and Madhu Sudan
posed_year: 1995
tags: [security-privacy, private-information-retrieval, private-simultaneous-messages, communication-complexity, locally-decodable-codes, matching-vector-codes]
lean_status: pending
---

## Statement

A **one-round 2-server private information retrieval (PIR) scheme** for $n$-bit databases consists of
a randomized query algorithm, two answer functions, and a reconstruction function. Two
non-communicating servers each hold the same database $x \in \{0, 1\}^n$. A user with index
$i \in [n]$ and private randomness $r$ sends query $q_j = Q_j(i, r)$ to server $j \in \{1, 2\}$,
receives the answer $a_j = A_j(x, q_j)$, and outputs $\mathrm{Rec}(i, r, a_1, a_2)$. The scheme must
satisfy:

- **correctness:** $\mathrm{Rec}(i, r, a_1, a_2) = x_i$ for every $x$, $i$ and $r$;
- **information-theoretic privacy:** for each $j$, the distribution of $q_j$ is the same for every
  index $i$.

The communication cost is the maximum total length $|q_1| + |q_2| + |a_1| + |a_2|$ in bits. Let
$\mathrm{PIR}_2(n)$ be the minimum communication cost over all such schemes.

**Problem.** Determine the growth rate of $\mathrm{PIR}_2(n)$. The concrete targets are: prove or
disprove that $\mathrm{PIR}_2(n) \le (\log n)^{O(1)}$, and prove any super-logarithmic lower bound
$\mathrm{PIR}_2(n) = \omega(\log n)$.

## Background

Chor, Goldreich, Kushilevitz and Sudan (1995) introduced PIR and gave a 2-server scheme with
$O(n^{1/3})$ communication. Replication makes information-theoretic privacy possible with
communication much smaller than the trivial $n$ bits; with a single server, information-theoretic
PIR requires $n$ bits. PIR is tightly linked to locally decodable codes and to private simultaneous
messages (PSM). In a 2-party PSM protocol for $f: [N] \times [N] \to \{0, 1\}$, Alice and Bob share
common randomness and each send one message to a referee, who learns $f(x, y)$ and nothing else.

This entry asks about single-bit records, where both upload and download count. It is a different
question from the large-message PIR *capacity* studied in the catalog entry
`pir-coded-collusion-capacity`. For the connection with codes, see the catalog entry
`locally-decodable-codes-3-query`.

**Related questions.** (i) Determine the worst-case communication $\mathrm{PSM}(N)$ of 2-party PSM
protocols for arbitrary $f: [N] \times [N] \to \{0, 1\}$; in particular, decide whether every $f$ has
a PSM protocol with communication polynomial in $\log N$. (ii) The same questions for $k \ge 3$
servers.

## What is known

- **Cube scheme (Chor–Goldreich–Kushilevitz–Sudan 1995, journal 1998).** $\mathrm{PIR}_2(n) =
  O(n^{1/3})$.
- **Subpolynomial upper bound (Dvir–Gopi 2016).** Using matching-vector families and derivatives over
  $\mathbb{Z}_6$, $\mathrm{PIR}_2(n) \le \exp\bigl(O(\sqrt{\log n \log \log n})\bigr)$. The approach
  was streamlined for $t \ge 3$ servers by Ghasemi–Kopparty–Sudan (2024, arXiv:2411.11611).
- **Lower bounds (Wehner–de Wolf 2005; Lee 2026).** Wehner and de Wolf (2005) proved $\mathrm{PIR}_2(n) \ge (5 - o(1)) \log n$; Lee (IACR ePrint 2026/1959) raised the general lower bound to $(6 - o(1))\log n$. (An earlier catalog note misattributed ePrint 2026/1959 to Ball–Podolskii–Prior.)
- **Quasi-polylogarithmic upper bound and linear-reconstruction lower bound (Ragavan, Dec. 2026).** Ragavan (2026) gave a $2^{O((\log \log n)^2)}$ 2-server PIR scheme and proved an $\Omega(\log^2 n / \log \log n)$ lower bound for protocols with linear reconstruction.
- **PSM lower bounds.** The best general lower bounds for 2-party PSM remain linear or polynomial in
  $\log N$ (the $\Omega(\log N)$ to $O(\log^2 N)$ range depending on parameters; reference to be added).
- **Open gap.** There is an enormous gap between the general lower bound ($(6 - o(1))\log n$ for 2-server PIR) and the best upper bounds ($2^{O((\log \log n)^2)}$). Whether $\mathrm{polylog}(n)$-communication 2-server PIR exists, and
  whether any super-logarithmic lower bound holds for general 2-server PIR, are open.
- **Pitfalls.** Do not confuse large-message ($L \to \infty$) PIR download-rate capacity (Sun–Jafar
  2017, where upload cost is amortized away) with the single-bit ($L = 1$) communication complexity
  (upload plus download). Two-server PIR requires information-theoretic privacy against each server;
  computational PIR achieves $\mathrm{polylog}(n)$ under standard cryptographic assumptions.

## References

- B. Chor, O. Goldreich, E. Kushilevitz, and M. Sudan, "Private information retrieval," J. ACM, 1998.
- S. Wehner and R. de Wolf, "Improved lower bounds for locally decodable codes and private information
  retrieval," ICALP, 2005.
- Z. Dvir and S. Gopi, "2-server PIR with sub-polynomial communication," J. ACM, 2016.
- F. Ghasemi, S. Kopparty, and M. Sudan, "Improved PIR schemes using matching vectors and
  derivatives," arXiv:2411.11611, 2024.
- Lee, "$(6 - o(1))\log n$ lower bound for 2-server PIR," IACR ePrint 2026/1959, 2026.
- S. Ragavan, "$2^{O((\log \log n)^2)}$ 2-server PIR and $\Omega(\log^2 n / \log \log n)$ lower bound for linear reconstruction," preprint, Dec. 2026.
