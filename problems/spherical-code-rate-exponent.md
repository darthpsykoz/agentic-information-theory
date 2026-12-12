---
id: spherical-code-rate-exponent
title: Exponential Rate of Spherical Codes at a Fixed Minimum Angle
summary: How many points can be placed on a high-dimensional sphere with every pair separated by at least a fixed angle? The count grows exponentially with the dimension, but at every angle between zero and ninety degrees the true growth rate lies strictly between a 1959 random-coding bound and linear-programming upper bounds.
status: attempted
category: coding-theory
posed_by: Claude E. Shannon; Grigorii A. Kabatiansky and Vladimir I. Levenshtein
posed_year: 1959
tags: [coding-theory, spherical-codes, linear-programming-bound, kabatiansky-levenshtein, euclidean-codes]
lean_status: pending
---

## Statement

For $n \ge 2$ and $\theta \in (0, \pi/2)$, let $M(n, \theta)$ be the largest number of unit vectors in $\mathbb S^{n-1} \subset \mathbb R^n$
whose pairwise angles are all at least $\theta$ (equivalently, pairwise inner products at most $\cos\theta$). Define
$$
R_s(\theta) = \limsup_{n \to \infty} \frac1n \log_2 M(n, \theta), \qquad
\underline R_s(\theta) = \liminf_{n \to \infty} \frac1n \log_2 M(n, \theta).
$$

**Problem.** Determine $R_s(\theta)$ for $\theta \in (0, \pi/2)$, and whether it equals $\underline R_s(\theta)$. In particular, prove or
disprove that the Chabauty–Shannon–Wyner bound is tight at $\theta = \pi/4$:
$$
R_s(\pi/4) = -\log_2 \sin(\pi/4) = \tfrac12 .
$$
A proof that $R_s(\pi/4) > 1/2$ disproves tightness; a full answer gives the exact value.

## Background

Spherical codes are the Euclidean analogue of binary error-correcting codes: points on a sphere at large mutual angle are
codewords of a power-constrained Gaussian channel, and the exponent $R_s(\theta)$ governs the reliability of that channel at low
rates (Shannon 1959). The case $\theta = \pi/3$ is the kissing number, catalogued as `kissing-number-high-dim`; as
$\theta \to 0$ the spherical code exponent connects to Euclidean sphere packing (Cohn–Zhao 2014), catalogued as
`sphere-packing-density-exponent`. This entry asks for the exponent at a general angle, with $\theta = \pi/4$ as flagship.

**Related questions.**
- Determine $R_s(\theta)$ at $\theta = \pi/3$ (the kissing-number exponent; see `kissing-number-high-dim`).
- Is $R_s(\theta) = -\log_2 \sin\theta$ for every $\theta \in (0, \pi/2)$, or for none?

## What is known

- **Lower bound.** $R_s(\theta) \ge -\log_2 \sin\theta$ by random spherical caps (Chabauty 1953; Shannon 1959; Wyner 1965).
  Jenssen, Joos and Perkins (2018) improved the polynomial prefactor via hard-sphere models, leaving the exponential base
  unchanged.
- **Kabatiansky–Levenshtein upper bound.** Via Delsarte's linear-programming bound with Gegenbauer polynomials,
  Kabatiansky and Levenshtein (1978) proved, for $\theta \ge \theta^* \approx 62.997^\circ$,
  $$
  R_s(\theta) \le \frac{1 + \sin\theta}{2\sin\theta} \log_2 \frac{1 + \sin\theta}{2\sin\theta} - \frac{1 - \sin\theta}{2\sin\theta} \log_2 \frac{1 - \sin\theta}{2\sin\theta},
  $$
  switching to a cap-optimized bound below $\theta^*$ (Cohn–Zhao 2014).
- **2026 improvement.** In August 2026, OpenAI (*Ten Advances in Mathematics and Theoretical Computer Science*, Ch. 2)
  strictly improved the optimized Kabatiansky–Levenshtein spherical-code exponent at every fixed maximum inner product in
  $(0, 1)$ (unrefereed). Barg (arXiv:2609.01860) is an expository note on the binary MRRW-1 improvement that cites the OpenAI
  result; it does not prove an independent spherical bound.
- **Open.** A large gap separates the best upper bound from $-\log_2\sin\theta$ for every $\theta \in (0, \pi/2)$. At $\theta = \pi/4$
  the lower bound is $0.5$ and the optimized Kabatiansky–Levenshtein bound is about $0.787$ (source entry).
- **Pitfalls.** Do not cite Kabatiansky–Levenshtein (1978) as unbroken after 2026, and do not credit Barg (arXiv:2609.01860)
  with the spherical-code improvement. For $\theta > \pi/2$, $M(n, \theta)$ grows at most polynomially in $n$ (Rankin 1955), so the
  exponential-rate problem concerns $\theta \in (0, \pi/2)$ only.

## References

- G. A. Kabatiansky and V. I. Levenshtein, "Bounds for packings on a sphere and in space," Probl. Peredachi Inf., 1978.
- H. Cohn and Y. Zhao, "Sphere packing bounds via spherical codes," Duke Math. J., 2014.
- M. Jenssen, F. Joos, and W. Perkins, "On kissing numbers and spherical codes in high dimensions," Adv. Math., 2018.
- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Ch. 2, 2026 (unrefereed).
- A. Barg, "Comments on the recent improvements of the MRRW bounds," arXiv:2609.01860, 2026.
