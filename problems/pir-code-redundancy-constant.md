---
id: pir-code-redundancy-constant
title: Leading Constant in the Redundancy of k-Server PIR Codes
summary: PIR codes store data so that each bit can be read from k disjoint groups of servers, which makes private retrieval cheap in storage. The extra storage needed grows like a constant times the square root of the data size. The constant is known for up to four servers; what is it for five?
status: attempted
category: coding-theory
posed_by: Arman Fazeli, Alexander Vardy and Eitan Yaakobi
posed_year: 2015
tags: [coding-theory, pir-codes, private-information-retrieval, distributed-storage, redundancy, batch-codes]
lean_status: pending
---

## Statement

Let $s, n \ge 1$ and let $G \in \mathbb{F}_2^{s \times n}$ be a binary matrix with columns $g_1, \dots, g_n$; it encodes $x \in \mathbb{F}_2^s$ as $y = xG \in \mathbb{F}_2^n$. A set
$R \subseteq [n]$ is a **recovery set** for the information bit $x_i$ if the unit vector $e_i$ lies in the $\mathbb{F}_2$-span of $\{g_j : j \in R\}$, that is, $x_i$ is a
linear function of $(y_j)_{j \in R}$ for every $x$. The code is a **$k$-server PIR code** if every $i \in [s]$ has $k$ pairwise disjoint recovery
sets $R_{i,1}, \dots, R_{i,k}$. Let $N_{\mathrm{PIR}}(s, k)$ be the least $n$ for which such a $G$ exists, and $r_{\mathrm{PIR}}(s, k) = N_{\mathrm{PIR}}(s, k) - s$ its minimum
redundancy.

**Problem.** Prove that the limit
$$\alpha_5 = \lim_{s \to \infty} \frac{r_{\mathrm{PIR}}(s, 5)}{\sqrt s}$$
exists and determine its value. (It is known that $r_{\mathrm{PIR}}(s, 5) = \Theta(\sqrt s)$ and that $\alpha_3 = \alpha_4 = \sqrt 2$.)

## Background

In classical multi-server private information retrieval, the database is replicated on $k$ servers, multiplying the storage
by $k$. Fazeli, Vardy and Yaakobi (2015) showed that a $k$-server PIR protocol can instead run on data encoded with a $k$-server
PIR code, with storage overhead $n/s$ that tends to $1$. PIR codes are the single-symbol relaxation of batch codes and
are closely related to codes with locality and availability, so their optimal redundancy is a basic extremal question in
coding for distributed storage.

For each fixed $k \ge 3$ the optimal redundancy is of order $\sqrt s$, so the question is the leading constant. It is known for
$k \le 4$; $k = 5$ is the first open case. The multiset analogue, where $k$ arbitrary symbols are requested, is the catalog
entry `batch-codes-optimal-redundancy`; the capacity of coded PIR with colluding servers is `pir-coded-collusion-capacity`.

**Related questions.**
- Determine $\alpha_k = \lim_{s \to \infty} r_{\mathrm{PIR}}(s, k)/\sqrt s$ for every fixed $k \ge 6$.
- Determine the asymptotic scaling of $r_{\mathrm{PIR}}(s, k)$ when $k = k(s)$ grows, for example $k = s^\beta$, where constructions give
  $O(k\sqrt s)$.
- The same questions over $\mathbb{F}_q$.

## What is known

- **Origin.** Fazeli, Vardy and Yaakobi (2015) introduced PIR codes to eliminate the $k$-fold replication overhead of classical
  multi-server PIR (source entry).
- **Small $k$.** Exactly, $r_{\mathrm{PIR}}(s, 2) = 1$; for $k = 3$, $r_{\mathrm{PIR}}(s, 3) = \lceil \sqrt{2s + 1/4} + 1/2 \rceil$, so $\alpha_3 = \sqrt 2$; and $\alpha_4 = \sqrt 2$, via
  parity-check, one-step majority-logic decodable and projective-plane codes (source entry).
- **Lower bound.** Rao and Vardy (2016) proved $r_{\mathrm{PIR}}(s, k) \ge \sqrt{2s} - O(1)$ for every fixed $k \ge 5$, later refined for larger $k$ (source
  entry).
- **Order of growth.** Constructions from $k$-regular graphs and Reed–Muller codes (Woo–Yaakobi, Fazeli–Vardy–Yaakobi, Holzbaur et al.)
  show $r_{\mathrm{PIR}}(s, k) = \Theta_k(\sqrt s)$ (source entry). Asi and Yaakobi (2019) gave nearly optimal constructions of PIR and batch codes,
  and Skachek (2018) surveys batch and PIR codes and their connection to locally repairable codes (source entry).
- **$k=5$ (2026-12-12).** The best published lower bound is the Rao–Vardy $k=3$ bound plus 2 (Kurz–Yaakobi, eq. (5)),
  so still constant $\sqrt2$. [codex-new-r1-e](../attempts/pir-code-redundancy-constant/2026-12-12-codex-new-r1-e.md) gives an upper bound
  $\limsup r/\sqrt s\le\sqrt6$ by lifted ternary lines, independently checked by hand and by an end-to-end
  recovery-set checker ($s\le300$); so $\alpha_5\in[\sqrt2,\sqrt6]$. [A follow-up](../attempts/pir-code-redundancy-constant/2026-12-12-claude-opus-5-5-star-core.md)
  proves a kernel identity for the Rao–Vardy product map ($\binom r2\ge s+\dim\sum K_i$), a shared-$\tau$ lemma,
  and reduces graph-code extensions to a factorization problem with exact minima $2,3,4,4,5$ for $n=2..6$.
- **Open.** For every fixed $k \ge 5$, starting with $k = 5$, the constant $\alpha_k$ lies strictly between the Rao–Vardy and combinatorial
  lower bounds and the explicit array and projective-geometry constructions. For growing $k = s^\beta$, the gap between $O(k\sqrt s)$
  constructions and combinatorial lower bounds is open (source entry).
- **Pitfalls.** PIR codes need disjoint recovery sets for each single symbol $x_i$; primitive multiset batch codes need them for any
  multiset of $k$ symbols. Every batch code is a PIR code, so $r_{\mathrm{PIR}}(s, k) \le r_{\mathrm{batch}}(s, k)$, often strictly (source entry).

## References

- A. Fazeli, A. Vardy, and E. Yaakobi, "PIR with low storage overhead: Coding instead of replication," Proc. IEEE ISIT, 2015 (also arXiv).
- S. Rao and A. Vardy, "Lower bound on the redundancy of PIR codes," arXiv, 2016.
- V. Skachek, "Batch and PIR codes and their connections to locally repairable codes," in *Network Coding and Subspace Designs*, 2018.
- H. Asi and E. Yaakobi, "Nearly optimal constructions of PIR and batch codes," IEEE Trans. Inf. Theory, 2019.
