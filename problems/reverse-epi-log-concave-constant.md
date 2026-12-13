---
id: reverse-epi-log-concave-constant
title: Sharp Constant in the Reverse Entropy Power Inequality for Log-Concave Random Variables
summary: For log-concave random variables, the entropy power of a sum is at most a constant times the sum of entropy powers. Even on the real line the best constant is unknown; it lies between 2 and 2π/e. In higher dimensions the gap is far larger.
status: attempted
category: entropy-inequalities
posed_by: Bobkov and Madiman
posed_year: 2012
tags: [entropy-inequalities, entropy-power, log-concave, convex-geometry, reverse-inequalities]
lean_status: pending
---

## Statement

For a random vector $X$ in $\mathbb{R}^n$ with density $f$, let
$h(X) = -\int f \ln f$ be its differential entropy and
$N(X) = \frac{1}{2\pi e} e^{2h(X)/n}$ its entropy power. A density is **log-concave** if
it has the form $e^{-V}$ with $V : \mathbb{R}^n \to (-\infty, \infty]$ convex.

**Problem (dimension one).** Determine
$$C_1^* = \sup \frac{N(X + Y)}{N(X) + N(Y)},$$
where the supremum is over all pairs of independent real random variables $X, Y$ with
log-concave densities. The known bounds are
$$2 \le C_1^* \le \frac{2\pi}{e} \approx 2.311.$$
An answer is the exact value of $C_1^*$, together with a description of the extremal or
near-extremal pairs.

## Background

Shannon's entropy power inequality gives $N(X+Y) \ge N(X) + N(Y)$ for all independent
random vectors. No reverse inequality can hold in general. Bobkov and Madiman (2012)
proved that, for log-concave vectors, a reverse inequality holds after a volume-preserving
alignment: there are $T_1, T_2 \in \mathrm{SL}(n, \mathbb{R})$ (an "$M$-position") with
$$N(T_1 X + T_2 Y) \le C\,(N(X) + N(Y)),$$
where $C$ is a universal constant independent of $n$. For isotropic log-concave vectors no
maps are needed: $N(X+Y) \le C_{\mathrm{iso}}(N(X) + N(Y))$. This is the entropic form of
Milman's reverse Brunn–Minkowski inequality, and it ties entropy to convex geometry (see the
catalog entries `renyi-entropy-power-sharp`, `renyi-epi-fixed-dimension` and
`discrete-entropy-power-inequality` for forward inequalities).

In dimension one, $\mathrm{SL}(1,\mathbb{R})$ is trivial and the problem reduces to the
single constant $C_1^*$ above. Even this case is open.

**Related questions.** (i) Determine the i.i.d. constant in dimension one,
$C^*_{\mathrm{i.i.d.},1}$, the supremum of $N(X+Y)/(N(X)+N(Y))$ over i.i.d. log-concave
$X, Y$; it lies in $[e^{2\gamma}/2, 2]$. (ii) Determine the symmetric (even log-concave)
constant $C^*_{\mathrm{sym},1}$. (iii) In general dimension, determine the optimal
constants $C^*$ (with $\mathrm{SL}(n,\mathbb{R})$ alignment), $C^*_{\mathrm{sym}}$ and
$C^*_{\mathrm{iso}}$, and close the gap between low-dimensional lower bounds ($\ge 2$) and
the reverse Brunn–Minkowski upper bounds.

## What is known

- **Existence of a universal constant:** Bobkov and Madiman (2012) derived a finite
  universal $C$ from Milman's reverse Brunn–Minkowski inequality; the resulting constant is
  implicit and large.
- **i.i.d. case in dimension one:** Cover and Zhang (1994) proved
  $N(X+Y) \le 2(N(X) + N(Y))$ for identically distributed log-concave $X, Y$.
- **Lower bound $C_1^* \ge 2$:** take $X \sim \mathrm{Exp}(1)$ and $Y \sim -\mathrm{Exp}(1)$
  independent. Then $X + Y \sim \mathrm{Laplace}(1)$ and the ratio equals exactly $2$. For
  comparison, i.i.d. $\mathrm{Exp}(1)$ gives $e^{2\gamma}/2 \approx 1.586$ ($\gamma$ is
  Euler's constant), and i.i.d. $\mathrm{Laplace}(1)$ gives about $1.1016$ (direct
  computation from the closed-form entropies).
- **Upper bound $C_1^* \le 2\pi/e$:** an elementary general one-dimensional bound
  (Melbourne, Nayar and Roberto).
- **Pitfalls.** Without the volume-preserving alignment (or isotropy), no finite constant
  exists for $n \ge 2$: take independent, orthogonally oriented thin "pancakes". Even for
  $n = 1$ the constant exceeds $1$, as the $\mathrm{Exp}(1)$ and $\mathrm{Laplace}(1)$
  examples show.

## References

- S. G. Bobkov and M. Madiman, "Reverse Brunn–Minkowski and reverse entropy power
  inequalities for convex measures," J. Funct. Anal., 2012.
- M. Madiman, J. Melbourne, and P. Xu, "Forward and reverse entropy power inequalities in
  convex geometry," in Convexity and Concentration, Springer, 2017.
- M. Fradelizi, J. Li, and M. Madiman, "Concentration of information content for convex
  measures," Electron. J. Probab., 2020.
