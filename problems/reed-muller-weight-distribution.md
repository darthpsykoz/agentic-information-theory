---
id: reed-muller-weight-distribution
title: Weight Distribution of Higher-Order Reed–Muller Codes
summary: Constant-rate Reed–Muller codes have exponentially more low-weight words than the random-code prediction allows. Does Samorodnitsky’s upper bound give the exact exponent?
status: attempted
category: coding-theory
posed_by: Tali Kaufman, Shachar Lovett and Ely Porat
posed_year: 2012
tags: [coding-theory, reed-muller-codes, weight-distribution, weight-enumerator, boolean-functions]
lean_status: pending
---

## Statement

For integers $0 \le r \le m$, the binary **Reed–Muller code** $\operatorname{RM}(r, m) \subseteq \mathbb{F}_2^{2^m}$ is the set of evaluation vectors
$(f(x))_{x \in \mathbb{F}_2^m}$ of all polynomials $f \in \mathbb{F}_2[x_1, \dots, x_m]$ of degree at most $r$. It has dimension
$k(r, m) = \sum_{i=0}^{r} \binom{m}{i}$ and minimum distance $d_{\min} = 2^{m - r}$. Let $A_w(r, m)$ be the number of codewords of Hamming
weight $w$, and $A_{\le w}(r, m) = \sum_{j \le w} A_j(r, m)$. Let $h(\omega) = -\omega \log_2 \omega - (1 - \omega) \log_2 (1 - \omega)$.

**Problem (constant-rate regime).** Let $N=2^m$ and suppose $k(r_m,m)/N\to R\in(0,1)$.
Set $a=1-2^{R-1}$ and $b=-\log_2(2^{1-R}-1)$. Determine whether Samorodnitsky's upper bound is tight
for every $0<x\le 1/2$, i.e., whether
$$
\lim_{m\to\infty}\frac{1}{N}\log_2 A_{\le\lfloor xN\rfloor}(r_m,m)=F(x),
\qquad F(x)=\begin{cases}
bx & 0<x\le a,\\
h(x)+R-1 & a<x\le1/2.
\end{cases}
$$

## Background

The weight distribution of a code controls its maximum-likelihood and list-decoding performance through union and
Poltyrev-type bounds, and for Reed–Muller codes it is also a question about Boolean functions of bounded degree. The
problem is classical: exact weight enumerators are known for degree one (Hadamard codes) and degree two (quadratic forms),
and beyond that only partially. Since 2012, asymptotic upper bounds on the weight distribution have been central to
proving that Reed–Muller codes achieve capacity. The related catalog
entries are `reed-muller-capacity-general-dmc` (capacity on general channels) and `reed-muller-covering-radius`.

**Related questions.**
- **Fixed degree.** For fixed $r \ge 3$ and growing $m$, sharpen the Kaufman–Lovett–Porat bounds on $A_w(r, m)$ to the exact asymptotic
  across the full medium-weight range $w \in [2.5\, d_{\min}, 2^{m-1}]$.
- **Exact enumerators.** Compute the exact weight enumerator of $\operatorname{RM}(3, m)$ for $m \ge 12$, and of $\operatorname{RM}(r, m)$ for $r \ge 4$ beyond the
  computed range.

## What is known

- **Degrees one and two.** The weight enumerator of $\operatorname{RM}(1, m)$ is elementary, and that of $\operatorname{RM}(2, m)$ was determined by Sloane and
  Berlekamp (1970) via Dickson's theorem on quadratic forms (source entry).
- **Low weights.** Kasami and Tokura (1970) classified all codewords of weight below $2 d_{\min}$, and Kasami, Tokura and Azumi (1976)
  extended this to weights below $2.5\, d_{\min}$ (source entry).
- **Asymptotic upper bounds.** Kaufman, Lovett and Porat (2012) proved asymptotically tight exponential upper bounds on $A_w(r, m)$ for
  fixed $r$ and growing $m$. These bounds are connected to the proofs that Reed–Muller codes achieve capacity on the BEC and on
  binary memoryless symmetric channels (Kudekar et al. 2017; Reeves–Pfister 2021; Abbe–Sandon 2023) (source entry).
- **Failure of the binomial prediction.** For $x=2^{-\ell}$ with integer $\ell\ge2$ and $h(x)<1-R$,
  the Kaufman–Lovett–Porat construction gives a lower limit of at least $2Rx>0$
  (Abbe–Sberlo–Shpilka–Ye 2023, Obs. 1), whereas $\max\{h(x)+R-1,0\}=0$.
- **Tightness.** Samorodnitsky (2020, Prop. 1.4) gives the upper bound $F(x)$.
  A [matching lower bound](../attempts/reed-muller-weight-distribution/2026-12-12-codex-new-r1-h.md)
  has a [positive referee report](../attempts/reed-muller-weight-distribution/2026-12-12-claude-opus-5-5-referee-weight-exponent.md)
  covering the varying-rate argument. The proof remains unverified.
- **Computation.** Exact weight enumerators of $\operatorname{RM}(3, m)$ have been computed through $m = 10, 11$; they are unknown for $r = 3$,
  $m \ge 12$, and for $r \ge 4$ beyond small cases (source entry).
- **Pitfalls.** Degree $r = 2$ is not open. The constant-rate regime $r \approx m/2$ behaves very differently from fixed degree
  $r = O(1)$: for fixed $r$ the code has only $2^{O(m^r)}$ codewords, so the binomial prediction is not the right benchmark there
  (source entry, last clause added).

## References

- T. Kasami and N. Tokura, "On the weight structure of Reed–Muller codes," IEEE Trans. Inf. Theory, 1970.
- N. J. A. Sloane and E. R. Berlekamp, "Weight enumerator for second-order Reed–Muller codes," IEEE Trans. Inf. Theory, 1970.
- T. Kaufman, S. Lovett, and E. Porat, "Weight distribution and list-decoding size of Reed–Muller codes," IEEE Trans. Inf. Theory, 2012.
- E. Abbe and C. Sandon, "A proof that Reed–Muller codes achieve Shannon capacity on symmetric channels," Proc. IEEE FOCS, 2023.
- A. Samorodnitsky, "[An improved bound on $\ell_q$ norms of noisy functions](https://arxiv.org/abs/2010.02721)," 2020, Prop. 1.4.
- E. Abbe, O. Sberlo, A. Shpilka, and M. Ye, "Reed–Muller codes," Found. Trends Commun. Inf. Theory, 2023, Obs. 1, Thm. 14, Cor. 6 and Prop. 9.
