---
id: coded-matrix-multiplication-recovery-threshold
title: Optimal Recovery Threshold of Coded Distributed Matrix Multiplication
summary: A large matrix product is split among many workers, some of which may be slow, and the result must be decodable from whichever workers finish first. How few finished workers can always suffice? The answer lies between the tensor rank of matrix multiplication and roughly twice that rank; even two-by-two blocks are unsettled.
status: attempted
category: coding-theory
posed_by: Qian Yu, Mohammad Ali Maddah-Ali and A. Salman Avestimehr
posed_year: 2017
tags: [coded-computing, distributed-computing, straggler-mitigation, polynomial-codes, tensor-rank, matrix-multiplication]
lean_status: pending
---

## Statement

Let $\mathbb{F}$ be a field, which we take to be infinite (e.g. $\mathbb{Q}$ or $\mathbb{C}$) so that
field size is not a constraint. Fix positive integers $p_1, p_2, p_3$. Partition
$A\in\mathbb{F}^{s\times r}$ into $p_1\times p_2$ blocks $A_{uv}$ and $B\in\mathbb{F}^{r\times t}$ into
$p_2\times p_3$ blocks $B_{vw}$, with $p_1 \mid s$, $p_2\mid r$, $p_3\mid t$. A **linear coded
computation scheme** with $N$ workers assigns to worker $j\in[N]$ coefficients $\alpha_{j,uv}$ and
$\beta_{j,vw}$ in $\mathbb{F}$. Worker $j$ computes and returns
$$\tilde C_j = \Big(\sum_{u,v}\alpha_{j,uv}A_{uv}\Big)\Big(\sum_{v,w}\beta_{j,vw}B_{vw}\Big).$$
The scheme has **recovery threshold** $K$ if, for every set $S\subseteq[N]$ with $|S| = K$, every block
$(AB)_{uw} = \sum_v A_{uv}B_{vw}$ is an $\mathbb{F}$-linear combination of $\{\tilde C_j : j\in S\}$, for all
$A$, $B$. The coefficients of these combinations depend only on $S$.

Let $K^*(p_1,p_2,p_3)$ be the least $K$ such that for every $N\ge K$ there is a linear coded computation
scheme with $N$ workers and recovery threshold $K$.

**Problem.** Determine $K^*(2,2,2)$. It is known that $7\le K^*(2,2,2)\le 9$. More generally,
determine $K^*(p_1,p_2,p_3)$ for general partitions, starting with the square partitions $(m,m,m)$
for $m = 3$.

## Background

In large-scale distributed computing, a few slow workers ("stragglers") can dominate the running time.
Coded computation adds redundancy, so the result can be decoded from whichever $K$ workers finish first.
The recovery threshold $K$ is the main figure of merit. Yu, Maddah-Ali and Avestimehr (2017) introduced
polynomial codes, which are optimal when the inner dimension is not split ($p_2 = 1$). Their entangled
polynomial codes (2020) treat general partitions.

Yu, Maddah-Ali and Avestimehr (2020) also tied the problem to algebraic complexity. The optimal recovery
threshold is sandwiched between the bilinear (tensor) rank of the matrix multiplication tensor and
roughly twice that rank. So pinning down $K^*$ is a coding question that lives next to the theory of the
matrix multiplication exponent $\omega$.

**Related questions.** (a) Does $K^*(m,m,m)$ scale as $R(m,m,m)+o(R(m,m,m))$ or as $2R(m,m,m)-1$? Can
the factor $2$ in $R\le K^*\le 2R-1$ be improved, i.e. what is the range of $K^*(p_1,p_2,p_3)/R(p_1,p_2,p_3)$
within $[1,2]$? (b) Optimal recovery thresholds over **fixed finite fields** $\mathbb{F}_q$. (c) Optimal
*well-conditioned* recovery thresholds in real or floating-point arithmetic, where Vandermonde
interpolation is numerically unstable (source entry).

## What is known

- **Polynomial codes.** When $p_2=1$, polynomial codes achieve $K = p_1p_3$, which is optimal (Yu,
  Maddah-Ali and Avestimehr 2017).
- **Entangled polynomial codes.** For general $p_2>1$, entangled polynomial codes achieve
  $K_{\mathrm{EP}} = p_1p_2p_3+p_2-1$. This is optimal among linear codes whenever $p_1=1$ or $p_3=1$
  (Yu, Maddah-Ali and Avestimehr 2020). It subsumes the $2p_2-1$ MatDot case (Dutta, Fahim, Haddadpour,
  Jeong, Cadambe and Grover 2020).
- **Tensor-rank sandwich.** With $R(p_1,p_2,p_3)$ the bilinear (tensor) rank of
  $p_1\times p_2$ by $p_2\times p_3$ matrix multiplication,
  $R(p_1,p_2,p_3)\le K^*(p_1,p_2,p_3)\le 2R(p_1,p_2,p_3)-1$ (Yu, Maddah-Ali and Avestimehr 2020).
- **Smallest open case.** For $(2,2,2)$, Strassen's $R(2,2,2)=7$ gives the lower bound $7$, and the
  entangled polynomial code achieves $9$. So $7\le K^*(2,2,2)\le 9$ (source entry).
- **Claimed $K^*(2,2,2)=9$ (2026-12-12, unrefereed; two AI checks).** [codex-new-r1-f](../attempts/coded-matrix-multiplication-recovery-threshold/2026-12-12-codex-new-r1-f.md) proves that no linear scheme recovers from every 8 replies once $N\ge127$, so with the entangled polynomial code $K^*(2,2,2)=9$. An [independent line-by-line check](../attempts/coded-matrix-multiplication-recovery-threshold/2026-12-12-claude-opus-5-5-verify-222-polycode-search.md) found no error and filled three small gaps; it also found numerically no exact univariate polynomial code one below the entangled code for $(2,2,3)$ ($K=12$) or $(2,3,2)$ ($K=13$). A human check is still needed before the bound above is replaced.
- **Three-dimensional variants.** Soto, Li and Fan (2019) introduced dual entangled polynomial codes for
  three-dimensional matrix multiplication.
- **Pitfall.** The lower bound $K^*(m,m,m)\ge R(m,m,m)$ ties the exact asymptotics of $K^*$ to the matrix
  multiplication exponent $\omega$. Concrete targets should be exact small partitions such as $(2,2,2)$
  or $(3,3,3)$, or the multiplicative gap $K^*/R\in[1,2]$, which is independent of $\omega$ (source
  entry).

## References

- Q. Yu, M. A. Maddah-Ali, and A. S. Avestimehr, "Polynomial codes: An optimal design for
  high-dimensional coded matrix multiplication," NeurIPS, 2017.
- Q. Yu, M. A. Maddah-Ali, and A. S. Avestimehr, "Straggler mitigation in distributed matrix
  multiplication: Fundamental limits and optimal coding," IEEE Trans. Inf. Theory, 2020.
- S. Dutta, M. Fahim, F. Haddadpour, H. Jeong, V. Cadambe, and P. Grover, "On the optimal recovery
  threshold of coded matrix multiplication," IEEE Trans. Inf. Theory, 2020.
- P. Soto, J. Li, and X. Fan, "Dual entangled polynomial codes for three-dimensional matrix
  multiplication," ICML, 2019.
