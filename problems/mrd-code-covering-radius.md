---
id: mrd-code-covering-radius
title: Covering Radius and Classification of Maximum Rank Distance Codes
summary: Maximum rank distance codes are the optimal codes for matrices under the rank metric, used in network coding and cryptography. Which of them cover the space as tightly as possible, and which leave some matrix one step further away? Their classification is open even for 5-by-5 binary matrices.
status: attempted
category: coding-theory
posed_by: Maximilien Gadouleau and Zhiyuan Yan
posed_year: 2008
tags: [coding-theory, rank-metric-codes, mrd-codes, gabidulin-codes, covering-radius]
lean_status: pending
---

## Statement

Let $q$ be a prime power and $m \ge n \ge 2$. Endow $\mathbb{F}_q^{m \times n}$ with the **rank metric** $d_R(A, B) = \operatorname{rank}(A - B)$. A
code $\mathcal{C} \subseteq \mathbb{F}_q^{m \times n}$ with minimum rank distance $d$ obeys the Singleton-like bound $|\mathcal{C}| \le q^{m(n - d + 1)}$
(Delsarte 1978); codes attaining it are **maximum rank distance (MRD)** codes. Write $k = n - d + 1$, so an MRD code has
$q^{mk}$ elements, $1 \le k \le n - 1$. The **covering radius** of $\mathcal{C}$ is
$$\rho(\mathcal{C}) = \max_{A \in \mathbb{F}_q^{m \times n}} \ \min_{B \in \mathcal{C}} \operatorname{rank}(A - B).$$

Gabidulin codes are MRD codes with $\rho = n - k$ for every $m \ge n$. For $m = n$ every MRD code has $\rho = n - k$, and for $m > n$
it is known, in wide regimes, that MRD codes satisfy $n - k \le \rho \le n - k + 1$ and that $\rho$ can strictly exceed $n - k$
(see What is known).

**Problem.** For $m > n$, give necessary and sufficient conditions on $(q, m, n, k)$ for the existence of an MRD code
$\mathcal{C} \subseteq \mathbb{F}_q^{m \times n}$ with $|\mathcal{C}| = q^{mk}$ and $\rho(\mathcal{C}) > n - k$. Equivalently, determine the set of covering radii
attained by MRD codes with these parameters.

## Background

Rank-metric codes correct errors and erasures in random linear network coding, where errors are modelled by low-rank
matrices, and they underlie several code-based cryptosystems. MRD codes are their analogue of MDS codes, but unlike
MDS codes, which need alphabet size at least about $n - 1$, MRD codes exist over every finite field, including
$\mathbb{F}_2$, for all $m \ge n$. Linearized-polynomial constructions (Delsarte 1978; Gabidulin 1985; Roth 1991) give MRD codes for
all parameters, and for decades Gabidulin codes were essentially the only known linear family.

The covering radius governs list decoding and the rank-metric analogue of sphere covering. For codes that are linear over
$\mathbb{F}_{q^m}$ (vector rank-metric codes), the redundancy bound and the supercode lemma give $\rho = n - k$ for Gabidulin codes. The
open questions concern MRD codes that are only $\mathbb{F}_q$-linear (matrix codes), additive, or nonlinear, when $m > n$.

**Related questions.**
- **Classification.** Classify all $\mathbb{F}_q$-linear (and additive or nonlinear) MRD codes for small parameters. Complete classification is
  known only for $m = n \le 4$ and tiny $q$; even $m = n = 5$, $d = 3$ over $\mathbb{F}_2$ is open, outside Sheekey's classification of
  $d = n - 1$ for $n \le 6$.
- Decide whether non-Gabidulin $\mathbb{F}_{q^m}$-linear MRD codes exist for all $n \ge 4$ and $2 \le d \le n - 2$.
- Determine the exact sphere-covering asymptotics of general rank-metric codes.

## What is known

- **Constructions.** Delsarte (1978), Gabidulin (1985) and Roth (1991) constructed linear MRD codes for all $(q, m, n, d)$ via
  linearized polynomials (source entry).
- **Non-Gabidulin families.** Sheekey (2016) introduced twisted Gabidulin codes, the first new general family, followed by further
  infinite families of Otal–Özbudak, Trombetti–Zhou, and Csajbók–Marino–Polverino–Zanella (source entry).
- **Classification.** Complete classification of MRD codes is settled only for $m = n \le 4$ and tiny $q$, together with Sheekey's
  classification of $d = n - 1$ for $n \le 6$ (source entry).
- **Covering radius, $m = n$.** Every MRD code has $\rho = n - k = d - 1$ (source entry).
- **Covering radius, $m > n$.** Gadouleau and Yan (2008), Byrne–Ravagnani–Sheekey (2021) and Gorla–Ravagnani (2023) proved
  $n - k \le \rho \le n - k + 1$ in wide regimes and showed that $\rho$ can strictly exceed $n - k$ (source entry).
- **Survey.** Bartz, Holzbaur, Liu, Puchinger, Renner and Wachter-Zeh (2022) survey rank-metric codes and their applications.
- **Pitfalls.** Distinguish $\mathbb{F}_{q^m}$-linear (vector) rank-metric codes from $\mathbb{F}_q$-linear (matrix) codes. MRD codes exist over every
  finite field for all $m \ge n$, so there is no analogue of the MDS length restriction (source entry).

## References

- P. Delsarte, "Bilinear forms over a finite field, with applications to coding theory," J. Combin. Theory Ser. A, 1978.
- E. M. Gabidulin, "Theory of codes with maximum rank distance," Probl. Peredachi Inf., 1985.
- R. M. Roth, "Maximum-rank array codes and their application to crisscross error correction," IEEE Trans. Inf. Theory, 1991.
- M. Gadouleau and Z. Yan, "Packing and covering properties of rank metric codes," IEEE Trans. Inf. Theory, 2008.
- J. Sheekey, "A new family of linear maximum rank distance codes," Adv. Math. Commun., 2016.
- H. Bartz, L. Holzbaur, H. Liu, S. Puchinger, J. Renner, and A. Wachter-Zeh, "Rank-metric codes and their applications," Found. Trends Commun. Inf. Theory, 2022.
