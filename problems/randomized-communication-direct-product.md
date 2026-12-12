---
id: randomized-communication-direct-product
title: Strong Direct Product Conjecture for Randomized Communication Complexity of Total Functions
summary: Solving k independent copies of a two-party problem with less than k times the communication of one copy should make success exponentially unlikely. This strong direct product conjecture is open for total Boolean functions; known bounds lose a square root of k or hold only for restricted protocols.
status: attempted
category: source-coding
posed_by: Folklore (direct product question in communication complexity)
posed_year: 2012
tags: [communication-complexity, information-complexity, direct-product, direct-sum]
lean_status: pending
---

## Statement

Let $f : \mathcal{X} \times \mathcal{Y} \to \{0,1\}$ be a **total** Boolean function on finite
sets. Let $R_{1/3}(f)$ be its bounded-error public-coin randomized communication complexity:
the least worst-case number of bits exchanged by a two-party protocol that, on every input
$(x,y)$, outputs $f(x,y)$ with probability at least $2/3$. For $k \ge 1$ let
$$f^k\big((x_1,\dots,x_k),(y_1,\dots,y_k)\big) = \big(f(x_1,y_1),\dots,f(x_k,y_k)\big),$$
and for $\delta \in (0,1]$ let $R_{1-\delta}(f^k)$ be the least worst-case communication of a
public-coin protocol that, on every input, outputs the whole vector $f^k$ correctly with
probability at least $\delta$.

**Strong Direct Product Conjecture (prove or disprove).** There are absolute constants
$c, c' > 0$ such that for every total Boolean function $f$ and every $k \ge 1$,
$$R_{1 - 2^{-ck}}(f^k) \ \ge\ c' \cdot k \cdot R_{1/3}(f).$$
That is, any protocol for $k$ copies that uses fewer than $c' k R_{1/3}(f)$ bits succeeds with
probability only $2^{-\Omega(k)}$. A disproof is a family of total Boolean functions $f$ and
$k = k(f)$ for which $f^k$ is solved with success probability $2^{-o(k)}$ using
$o(k \cdot R_{1/3}(f))$ bits.

## Background

A direct product theorem is the strong form of a direct sum theorem. A direct sum theorem
(see the catalog entry `randomized-communication-direct-sum`) says that solving $k$ copies
with constant error costs $\Omega(k)$ times as much as one copy. A direct product theorem
says more: with less than that budget, the success probability decays exponentially in $k$.
Such theorems are central to hardness amplification, and in communication complexity they
are proved through information complexity (see also `interactive-info-complexity-compression`).

The conjecture is known for restricted classes of protocols and distributions, and it fails
for partial functions and relations. For total Boolean functions under worst-case inputs,
the general bounds lose a factor of order $\sqrt{k}$, or replace $R_{1/3}(f)$ by the
information complexity $\mathrm{IC}(f)$.

## What is known

- **Restricted settings:** proved for one-way communication, for distributional complexity
  under product distributions (Jain, Pereszlenyi and Yao 2012), and for low-round and
  information-bounded protocols.
- **Information-complexity direct product:** Braverman, Rao, Weinstein and Yehudayoff (2013)
  proved $R_{1 - 2^{-\Omega(k)}}(f^k) = \Omega\big(k \cdot \mathrm{IC}(f)/\log(\cdots)\big)$.
- **Square-root bound for total functions:** Braverman, Garg, Ko, Mao and Touchette (2018)
  tightened direct-product bounds via information complexity to
  $\Omega(\sqrt{k} \cdot R(f))$ for arbitrary total $f$.
- **Partial functions:** as with direct sum, Ganor, Kol and Raz (2014) refuted the direct
  product statement for partial functions and relations.
- **Open:** for total Boolean $f$, the gap between $\tilde\Omega(\sqrt{k} \cdot R_{1/3}(f))$ (or
  $\tilde\Omega(k \cdot \mathrm{IC}(f))$) and $\Omega(k \cdot R_{1/3}(f))$ at success probability
  $2^{-\Omega(k)}$ (Rao and Yehudayoff 2020).
- **Pitfalls.** Direct product is strictly stronger than direct sum: it bounds protocols
  allowed to fail with probability $1 - 2^{-\Omega(k)}$, not merely $1/3$. Do not confuse the
  distributional direct product under product input distributions (solved by Jain,
  Pereszlenyi and Yao 2012) with arbitrary non-product or worst-case inputs.

## References

- R. Jain, A. Pereszlenyi, and P. Yao, "A direct product theorem for the two-party
  bounded-round public-coin communication complexity," FOCS, 2012.
- M. Braverman, A. Rao, O. Weinstein, and A. Yehudayoff, "Direct products in communication
  complexity," FOCS, 2013.
- M. Braverman, A. Garg, Y. K. Ko, J. Mao, and D. Touchette, "Near-optimal direct product
  theorem for information complexity," SIAM J. Comput., 2018.
- A. Ganor, G. Kol, and R. Raz, "Exponential separation of information and communication,"
  FOCS, 2014.
- A. Rao and A. Yehudayoff, Communication Complexity, Cambridge Univ. Press, 2020.
