---
id: lrc-availability-distance
title: Optimal Minimum Distance of Locally Recoverable Codes with Availability
summary: In distributed storage, a lost symbol should be recoverable from a few others, in several disjoint ways so that hot data can be read in parallel. What is the best minimum distance such a code can have? Known upper bounds are tight only in special parameter ranges.
status: attempted
category: coding-theory
posed_by: Wang, Zhang and Liu; Tamo, Barg and Frolov
posed_year: 2015
tags: [coding-theory, locally-recoverable-codes, availability, distributed-storage]
lean_status: pending
---

## Statement

Let $C \subseteq \mathbb{F}_q^n$ be a linear code of dimension $k$. A coordinate $i \in [n]$ is
*recoverable from* a set $R \subseteq [n] \setminus \{i\}$ if $c_i$ is determined by $(c_j)_{j \in R}$
for every codeword $c \in C$ (for a linear code: $c_i$ is a fixed linear combination of the
$c_j$, $j \in R$). The code has **all-symbol locality $r$ and availability $t$** if every coordinate
$i \in [n]$ is recoverable from each of $t$ pairwise disjoint sets $R_{i,1}, \dots, R_{i,t}$ with
$|R_{i,j}| \le r$. Call such a code an $(n, k, r, t)_q$ LRC, and let $d_{\max}(n, k, r, t; q)$ be the
largest minimum distance of an $(n, k, r, t)_q$ LRC. Let
$d_{\max}(n, k, r, t) = \max_q d_{\max}(n, k, r, t; q)$ be its large-field value.

For $t \ge 2$, Tamo, Barg and Frolov (2016) proved
$$d \le n - k - \left\lceil \frac{t(k-1) + 1}{t(r-1) + 1} \right\rceil + 2 .$$

**Problem.** For $t \ge 2$, determine $d_{\max}(n, k, r, t)$ for all parameters $(n, k, r, t)$. In
particular, determine exactly for which $(n, k, r, t)$ the Tamo–Barg–Frolov bound is attained, and
give a tight bound where it is not. A closed formula, or matching upper bounds and constructions in a
stated parameter range beyond the known ones, would count as an answer.

## Background

Locally recoverable codes (LRCs) let a storage system rebuild a lost symbol by reading only $r$
other symbols. *Availability* asks for $t$ disjoint repair groups per symbol, so that several users
can read the same hot data in parallel and failures can be repaired along several routes. The cost
of availability shows up in the minimum distance. For $t = 1$ the tradeoff is settled over large
fields. For $t \ge 2$ the exact tradeoff is unknown. Related catalog entries are
`regenerating-codes-exact-repair` (repair bandwidth rather than locality) and
`batch-codes-optimal-redundancy` (parallel reads).

**Related questions.**
- Determine $d_{\max}(n, k, r, t; q)$ over fixed small fields, notably $q = 2$.
- Determine the minimum field size $q$ needed to attain the Gopalan–Huang–Simitci–Yekhanin bound,
  even for $t = 1$.

## What is known

- **No availability ($t = 1$).** Gopalan, Huang, Simitci and Yekhanin (2012) proved the Singleton-like
  bound $d \le n - k - \lceil k/r \rceil + 2$. Tamo and Barg (2014) achieved it over fields of size
  $q = O(n)$. Over *fixed* small $q$, Cadambe and Mazumdar (2015) proved a tighter field-dependent
  bound.
- **Availability ($t \ge 2$).** Tamo, Barg and Frolov (2016) proved the bound in the Statement for
  all-symbol locality and availability. Wang, Zhang and Liu (2015) gave an earlier bound for
  information-symbol availability.
- **Tightness.** The Tamo–Barg–Frolov bound is tight only in sparse parameter regimes (for example
  $t = 2$ or divisibility cases), and explicit constructions attaining it for general $(n, k, r, t)$
  are not known. Constructions come from product, hypergraph and expander codes (as summarized in the
  curated source list).
- **LP bounds.** Kang, Xiong, Hsieh and Lai (2026, arXiv:2609.39230, preprint) give linear
  programming bounds for LRCs with availability, based on multi-view block distance distributions.
- **Pitfalls.** Specify *all-symbol* versus *information-symbol* locality and availability: their
  optimal distance bounds differ strictly. Also distinguish large-field ($q \ge n$) bounds from
  binary ($q = 2$) bounds.

## References

- P. Gopalan, C. Huang, H. Simitci and S. Yekhanin, "On the locality of codeword symbols," IEEE Trans. Inf. Theory, 2012.
- I. Tamo and A. Barg, "A family of optimal locally recoverable codes," IEEE Trans. Inf. Theory, 2014.
- V. Cadambe and A. Mazumdar, "Bounds on the size of locally recoverable codes," IEEE Trans. Inf. Theory, 2015.
- I. Tamo, A. Barg and A. Frolov, "Bounds on the parameters of locally recoverable codes," IEEE Trans. Inf. Theory, 2016.
- Kang, Xiong, Hsieh and Lai, "Multi-view block distance distributions and linear programming bounds for locally recoverable codes with availability," arXiv:2609.39230, 2026.
