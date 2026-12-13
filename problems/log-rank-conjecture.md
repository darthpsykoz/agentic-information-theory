---
id: log-rank-conjecture
title: The Log-Rank Conjecture in Communication Complexity
summary: Two parties holding inputs x and y must compute a yes/no function f(x, y) exactly by exchanging bits. The logarithm of the rank of the function's matrix is a lower bound on the bits needed. Is the true cost always at most polynomial in that logarithm? Known bounds are exponentially far apart.
status: attempted
category: zero-error
posed_by: László Lovász and Michael Saks
posed_year: 1988
tags: [zero-error, communication-complexity, log-rank, matrix-rank, deterministic-protocols]
lean_status: pending
---

## Statement

Let $\mathcal{X}, \mathcal{Y}$ be finite sets and $f : \mathcal{X} \times \mathcal{Y} \to \{0, 1\}$ a total
Boolean function. Its **communication matrix** is $M_f = \bigl(f(x, y)\bigr)_{x \in \mathcal{X}, y \in \mathcal{Y}} \in \{0, 1\}^{|\mathcal{X}| \times |\mathcal{Y}|}$,
and $r(f) = \operatorname{rank}_{\mathbb{R}}(M_f)$ is its rank over the real numbers. Let $D(f)$ be the
**deterministic communication complexity** of $f$: the minimum, over deterministic two-party protocols
in which Alice holds $x$, Bob holds $y$ and both must output $f(x, y)$ correctly on every input pair,
of the number of bits exchanged in the worst case.

**Log-Rank Conjecture (Lovász–Saks 1988).** There exist universal constants $c, C > 0$ such that
for all finite $\mathcal{X}, \mathcal{Y}$ and every total $f : \mathcal{X} \times \mathcal{Y} \to \{0,1\}$,
$$D(f) \le C \bigl(\log_2 (r(f) + 2)\bigr)^{c}.$$
(The shift $r + 2$ only handles the trivial cases $r \in \{0, 1\}$.) Prove or disprove the conjecture.

## Background

The rank lower bound $D(f) \ge \log_2 r(f)$ (Mehlhorn–Schmidt 1982) is one of the oldest tools of
communication complexity, and the log-rank conjecture asks whether it is tight up to a polynomial.
Equivalently, it asks whether every $\{0,1\}$ matrix of rank $r$ can be partitioned into
$2^{\mathrm{polylog}(r)}$ monochromatic combinatorial rectangles, or whether such a matrix always
contains a monochromatic rectangle covering a $2^{-\mathrm{polylog}(r)}$ fraction of its entries
(Nisan–Wigderson 1995). Deterministic protocols compute $f$ with zero error on every input, so $D(f)$
is a worst-case zero-error interactive cost; the conjecture connects this cost to a linear-algebraic
quantity of the function's matrix.

The question is related to, but distinct from, the information-complexity compression problem in the
catalog entry `interactive-info-complexity-compression`, which concerns randomized protocols and
information cost rather than deterministic communication and rank.

**Related questions.** (i) Improve Lovett's upper bound to $D(f) = O(r^{1/2 - \varepsilon})$ for some
constant $\varepsilon > 0$. (ii) Raise the lower-bound separation to $(\log r)^{2 + \varepsilon}$, or to a
super-polylogarithmic function of $\log r$, which would disprove the conjecture.

## What is known

- **Rank lower bound.** $D(f) \ge \log_2 r(f)$ for every total $f$ (Mehlhorn–Schmidt 1982).
- **Rectangles and partition number.** $D(f) = O(\log^2 \chi(M_f))$, where $\chi$ is the monochromatic
  partition number (Aho–Ullman–Yannakakis 1983; used in this form by Nisan–Wigderson 1995). Nisan and
  Wigderson (1995) also reduced the conjecture to the existence of large monochromatic rectangles in
  low-rank matrices.
- **Separations.** Nisan and Wigderson (1995), using a construction of Kushilevitz, exhibited $f$ with
  $D(f) = \Omega\bigl((\log r)^{\log_3 6}\bigr)$, $\log_3 6 \approx 1.63$. Göös, Pitassi and Watson
  (2018) improved the separation to $D(f) = \tilde{\Omega}\bigl((\log r)^2\bigr)$, so the constant $c$
  in the conjecture, if it holds, must be at least $2$.
- **Upper bounds.** Lovett (2014) broke the linear barrier with $D(f) = O(\sqrt{r}\,\log r)$, later
  refined to $O(\sqrt{r})$ (Sudakov–Tomon 2023, via discrepancy methods). An exponential gap remains between
  $O(\sqrt{r})$ and $\tilde{\Omega}((\log r)^2)$.
- **Randomized analogue is false.** The log-approximate-rank conjecture, the randomized analogue, was
  disproved by Chattopadhyay, Mande and Sherif (2019).
- **Pitfalls.** The conjecture concerns rank over $\mathbb{R}$ and deterministic protocols (equivalently,
  monochromatic rectangle partitions of size $2^{\mathrm{polylog}(r)}$). Over $\mathbb{F}_2$ the analogue
  is false: inner product mod 2 on $n$-bit inputs has $\mathbb{F}_2$-rank $n$, while $D(f) = n$, which
  is exponential in $\log_2 \operatorname{rank}_{\mathbb{F}_2}(M_f)$.

## References

- K. Mehlhorn and E. M. Schmidt, "Las Vegas is better than determinism in VLSI and distributed
  computing," Proc. ACM STOC, 1982.
- A. V. Aho, J. D. Ullman, and M. Yannakakis, "On notions of information transfer in VLSI circuits,"
  Proc. ACM STOC, 1983.
- L. Lovász and M. Saks, "Lattices, Möbius functions and communication complexity," Proc. IEEE FOCS,
  1988.
- N. Nisan and A. Wigderson, "On rank vs. communication complexity," Combinatorica, 1995.
- S. Lovett, "Communication is bounded by root of rank," J. ACM, 2014.
- M. Göös, T. Pitassi, and T. Watson, "Deterministic communication vs. partition number," SIAM J.
  Comput., 2018.
- B. Sudakov and I. Tomon, "Matrix discrepancy and the log-rank conjecture," arXiv, 2023.
- A. Chattopadhyay, N. S. Mande, and S. Sherif, "The log-approximate-rank conjecture is false," Proc.
  ACM STOC, 2019.
