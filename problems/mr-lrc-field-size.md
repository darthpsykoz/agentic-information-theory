---
id: mr-lrc-field-size
title: Minimum Field Size of Maximally Recoverable Locally Recoverable Codes
summary: Storage codes with local groups and a few global parities are maximally recoverable when they repair every erasure pattern their layout could possibly repair. How large must the finite field be? It is known only in special regimes; elsewhere the bounds differ by polynomial or exponential factors.
status: attempted
category: coding-theory
posed_by: Parikshit Gopalan, Cheng Huang, Bob Jenkins and Sergey Yekhanin
posed_year: 2014
tags: [coding-theory, locally-recoverable-codes, maximal-recoverability, distributed-storage, field-size, skew-polynomials]
lean_status: pending
---

## Statement

Fix integers $r > a \ge 1$, $h \ge 1$ and $g\ge1$, and let $n = gr$. Split the coordinates $[n]$ into
$g$ disjoint **local groups** $\Gamma_1,\dots,\Gamma_g$ of size $r$. An $(n,r,h,a)$ **local reconstruction
code** over $\mathbb{F}_q$ is a linear code $\mathcal{C} = \ker H \subseteq\mathbb{F}_q^n$ whose
parity-check matrix has the form
$$H = \begin{pmatrix} L_1 & & \\ & \ddots & \\ & & L_g \\ G_1 & \cdots & G_g\end{pmatrix},
\qquad L_i\in\mathbb{F}_q^{a\times r},\ G_i\in\mathbb{F}_q^{h\times r}.$$
That is, $a$ local parity checks are supported on each group and $h$ global ("heavy") parity checks
are supported anywhere. An erasure pattern $E\subseteq[n]$ is correctable by $\mathcal{C}$ iff the
columns of $H$ indexed by $E$ are linearly independent. The code is **maximally recoverable** (an
MR-LRC) if it corrects every pattern $E$ such that $|E\cap\Gamma_i| = a + e_i$ with $e_i\ge0$ and
$\sum_i e_i = h$. These are $a$ erasures in each group plus $h$ more anywhere, which is every pattern
that this topology could possibly correct.

Let $q^*(n,r,h,a)$ be the least prime power $q$ for which an $(n,r,h,a)$ MR-LRC over $\mathbb{F}_q$
exists. It is finite, since a generic choice of the blocks over a large enough field works.

**Problem.** Determine the order of growth of $q^*(n,r,h,a)$. The bounds
$\Omega_{a,h}\big(n\cdot r^{\min\{a,h-2\}}\big)$ (for constant $a,h$ and $g\ge h$) and
$\big(O(\max\{r,n/r\})\big)^{\min\{h,r-a\}}$ are known. They match only in special regimes. A
concrete first target is $a=1$, $h=3$ with small or constant locality $r$: is
$q^*(n,r,3,1) = \Theta(nr)$, or larger?

## Background

Modern cloud storage uses local reconstruction codes. Each small group of disks has a local parity,
so a single failure is repaired by reading only that group. A few global parities protect against
larger failures. Gopalan, Huang, Jenkins and Yekhanin (2014) introduced maximal recoverability: the code
should correct every erasure pattern that any code with the same parity-check topology could correct.
Generic codes have this property over huge fields, but practical systems need small fields, since
encoding and decoding cost grows with field size.

Distance-optimal LRCs, such as the Tamo–Barg codes, exist over fields of linear size. Maximal
recoverability is a much stronger requirement and provably needs superlinear fields. The field-size
question is linked to higher-order MDS codes and to MR tensor and grid codes; see the catalog entries
`higher-order-mds-field-size` and `lrc-availability-distance`.

**Related questions.** (a) Close the gap between the lower bound $\Omega(n\cdot r^{\min\{a,h-2\}})$ and the
upper bound $(O(\max\{r,n/r\}))^{\min\{h,r-a\}}$ when $h>a+2$. (b) Growing $r$ with $h\ge4$. (c) Do MR
grid (tensor) codes of size $m\times m$ with $h\ge2$ require exponential field size (source entry)?

## What is known

- **Definition and motivation.** Maximally recoverable codes with locality were introduced to formalize
  optimal erasure resilience in cloud storage (Gopalan, Huang, Jenkins and Yekhanin 2014,
  arXiv:1307.4150).
- **Superlinear lower bound.** For constant $a,h$ and $g\ge h$,
  $q^*(n,r,h,a) = \Omega_{a,h}\big(n\cdot r^{\min\{a,h-2\}}\big)$. The same paper gives constructions over
  fields of linear size for $h=2$ (Gopi, Guruswami and Yekhanin 2020, arXiv:1710.10322).
- **Skew-polynomial constructions.** Explicit MR-LRCs with
  $q\le\big(O(\max\{r,n/r\})\big)^{\min\{h,r-a\}}$ (Gopi and Guruswami 2022, arXiv:2012.07804). This matches
  the lower bound $\Theta_h(n^{h/2})$ in the balanced regime $r=\Theta(\sqrt n)$, $h\le a+2$.
- **Grid codes and higher-order MDS.** Brakensiek, Gopi and Makam (arXiv:2107.10822, arXiv:2201.07718)
  linked MR tensor and grid codes to higher-order MDS codes. Brakensiek, Dhar and Gopi (2025,
  arXiv:2509.15013) improved the MR grid bounds. Brakensiek and Guruswami (2026, arXiv:2602.22042) survey
  the area.
- **Open regimes.** Outside the balanced skew-polynomial regime and $h\le2$, large polynomial-to-exponential
  gaps remain, e.g. for $a=1$, $h=3$ with constant $r$, and for growing $r$ with $h\ge4$ (source entry).
- **Pitfall.** Optimal-distance LRCs (Tamo and Barg 2014, over fields with $q=O(n)$) guarantee only
  minimum distance, not maximal recoverability. MR-LRCs genuinely need superlinear fields $q=\omega(n)$ as
  soon as $h\ge3$ and $r=\omega(1)$ (source entry).

## References

- P. Gopalan, C. Huang, B. Jenkins, and S. Yekhanin, "Explicit maximally recoverable codes with
  locality," IEEE Trans. Inf. Theory (arXiv:1307.4150), 2014.
- S. Gopi, V. Guruswami, and S. Yekhanin, "Maximally recoverable LRCs: A field size lower bound and
  constructions for few heavy parities," IEEE Trans. Inf. Theory (arXiv:1710.10322), 2020.
- S. Gopi and V. Guruswami, "Improved maximally recoverable LRCs using skew polynomials," IEEE Trans.
  Inf. Theory (arXiv:2012.07804), 2022.
- J. Brakensiek and V. Guruswami, "Maximal recoverability: A nexus of coding theory," arXiv:2602.22042,
  2026.
