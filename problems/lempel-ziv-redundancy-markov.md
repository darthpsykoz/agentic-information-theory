---
id: lempel-ziv-redundancy-markov
title: Exact Redundancy Constant of Lempel–Ziv Compression for Markov Sources
summary: Lempel–Ziv compressors approach the entropy of any stationary ergodic source, but slowly, with excess about a constant over the logarithm of the length. The constant is known for memoryless sources under the incremental parser; for Markov sources, and for the sliding-window parser, it is not.
status: attempted
category: source-coding
posed_by: Serap Savari; Aaron Wyner and Jacob Ziv
posed_year: 1997
tags: [source-coding, universal-compression, lempel-ziv, redundancy, markov-source, analytic-combinatorics]
lean_status: pending
---

## Statement

Let $\mathcal A$ be a finite alphabet with $|\mathcal A| \ge 2$. The **LZ78 incremental parsing** of $x^n \in \mathcal A^n$ splits it
as $x^n = w_1 w_2 \cdots w_c\, w'$, where each phrase $w_i$ is the shortest prefix of the remaining string that differs from
all of $w_1, \dots, w_{i-1}$, and the tail $w'$ (possibly empty) equals some earlier phrase. Each $w_i$ equals $w_j a$ for a
unique $j \in \{0, 1, \dots, i-1\}$ ($w_0$ the empty word) and $a \in \mathcal A$, so it is described by one of $i|\mathcal A|$
possibilities. Define the code length, in bits, as
$$
L_{78}(x^n) = \sum_{i=1}^{c(x^n)} \log_2 \big(i\,|\mathcal A|\big),
$$
the length achieved, up to $O(\log n)$ bits for the tail and $O(1)$ for arithmetic coding, by coding each pair $(j, a)$
uniformly.

Let $\{X_t\}$ be a stationary ergodic first-order Markov chain on $\mathcal A$ with all transition probabilities positive,
entropy rate $H > 0$, and let $\rho_n = \frac1n \mathbb E[L_{78}(X^n)] - H$.

**Problem.** Determine the limit
$$
\kappa = \lim_{n \to \infty} \rho_n \log_2 n
$$
(prove that it exists and give it as an explicit function of the transition matrix), or show that $\rho_n \log_2 n$ has no
limit and determine its oscillating leading term.

## Background

The Lempel–Ziv algorithms (Ziv–Lempel 1977, 1978) are the basis of most practical lossless compressors. They are
universal: their per-symbol length converges to the entropy rate for every stationary ergodic source. The price is a slow
rate of convergence. For memoryless and unifilar Markov sources, the LZ78 redundancy decays only like $1/\log n$, far slower
than the minimax-optimal $\frac{|\mathcal A|-1}{2} \frac{\log n}{n}$ for memoryless sources (Savari 1997). The exact constant governs
how far a widely used parser is from optimal at practical lengths, and its computation for memoryless sources was a
showcase of analytic combinatorics on digital search trees (Jacquet–Szpankowski 2015).

The catalog entry `universal-redundancy-envelope-classes` concerns minimax redundancy of source classes, not the
redundancy of a fixed practical parser.

**Related questions.**
- The same constant for $k$-th order Markov sources, $k \ge 2$.
- **LZ77.** For sliding-window LZ77 (window $W = n$) with optimal pointer coding on finite-order Markov sources, is
  $\rho_n = \Theta(1/\log n)$ or $\Theta(\log\log n / \log n)$, and what is the leading constant?
- Exact redundancy rates of LZ77 and LZ78 on broader mixing processes, such as $\psi$-mixing and hidden Markov sources.

## What is known

- **Universality.** $\rho_n \to 0$ for all stationary ergodic sources (Ziv–Lempel 1977, 1978).
- **No universal rate.** No universal convergence rate holds across all ergodic sources (Shields 1993).
- **LZ78.** For i.i.d. and unifilar Markov sources, the LZ78 redundancy is $\Theta(1/\log n)$, and the exact leading constant
  is known for memoryless sources (Savari 1997).
- **LZ77.** Wyner and Ziv (1994) and Plotnik, Weinberger and Ziv (1992) upper-bounded the LZ77 redundancy by
  $O(\log\log n / \log n)$. Matching lower bounds $\Omega(\log\log n / \log n)$ hold for standard Elias-coded offset/length
  LZ77, while optimized prefix coding of LZ77 pointers reaches $O(1/\log n)$ on i.i.d. sources (Wyner–Wyner 1995) (source entry).
- **Open.** The exact leading constant of LZ77 redundancy under optimal pointer coding for general finite-order Markov
  sources, and the exact redundancy rates of LZ77 and LZ78 on broader mixing processes, are open (source entry).
- **Pitfalls.** The convergence rate of LZ77 depends on the prefix code used for phrase lengths and window offsets: naive
  Elias coding adds a $\log\log n / \log n$ term that does not come from the parsing itself. At the $1/\log n$ scale, the
  constant also depends on the exact phrase encoding, which is why the Statement fixes it.

## References

- J. Ziv and A. Lempel, "A universal algorithm for sequential data compression," IEEE Trans. Inf. Theory, 1977.
- J. Ziv and A. Lempel, "Compression of individual sequences via variable-rate coding," IEEE Trans. Inf. Theory, 1978.
- P. C. Shields, "Universal redundancy rates do not exist," IEEE Trans. Inf. Theory, 1993.
- A. D. Wyner and J. Ziv, "The sliding-window Lempel–Ziv algorithm is asymptotically optimal," Proc. IEEE, 1994.
- S. A. Savari, "Redundancy of the Lempel–Ziv incremental parsing rule," IEEE Trans. Inf. Theory, 1997.
- P. Jacquet and W. Szpankowski, *Analytic Pattern Matching*, Cambridge Univ. Press, 2015.
