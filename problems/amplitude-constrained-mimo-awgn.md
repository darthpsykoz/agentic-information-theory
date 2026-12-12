---
id: amplitude-constrained-mimo-awgn
title: Optimal Inputs and Capacity of the Amplitude-Constrained Vector and MIMO Gaussian Channel
summary: For a Gaussian-noise channel with a peak limit on each input, the best input uses finitely many levels in one dimension. With two transmit antennas mixed by a fixed channel matrix and a per-antenna peak limit, is the best input still a finite set of points? Neither the answer nor the capacity is known.
status: attempted
category: channel-capacity
posed_by: Alex Dytso, Mario Goldenbaum, H. Vincent Poor and Shlomo Shamai (Shitz)
posed_year: 2019
tags: [channel-capacity, gaussian-channel, mimo, amplitude-constraint, peak-power, discrete-input]
lean_status: pending
---

## Statement

Let $H \in \mathbb{R}^{2 \times 2}$ be invertible and let $A > 0$. Consider the real $2 \times 2$
MIMO Gaussian channel
$$Y = H X + Z, \qquad Z \sim \mathcal{N}(0, I_2),$$
with $H$ known to transmitter and receiver, under the **per-antenna peak (box) constraint**
$\|X\|_\infty \le A$, i.e. $|X_1| \le A$ and $|X_2| \le A$ almost surely. Its capacity is
$$C(H, A) = \max_{P_X:\ P_X([-A, A]^2) = 1} I(X; HX + Z).$$
The maximum is attained, and because $H$ is invertible and Gaussian convolution is injective on
probability measures, the maximizer $P_X^\star = P_X^\star(H, A)$ is unique.

**Problem.** Prove or disprove: for every invertible $H \in \mathbb{R}^{2 \times 2}$ and every
$A > 0$, the capacity-achieving input $P_X^\star(H, A)$ has **finite support**.

A disproof would exhibit $(H, A)$ for which $P_X^\star$ has infinitely many support points (for
example, support on a curve or on a boundary arc of the square $[-A, A]^2$).

## Background

Smith (1971) proved that the capacity-achieving input of the scalar amplitude-constrained Gaussian
channel is discrete with finitely many mass points. In higher dimensions the shape of the
constraint set and the channel matrix both matter. For the Euclidean ball with $H = I$, rotational
symmetry reduces the problem to the radius, and the optimal input is uniform on finitely many
concentric spheres (Shamai–Bar-David 1995 for $n = 2$; Rassouli–Clerckx 2016; Dytso et al. 2019).
A box constraint or a non-isotropic $H$ breaks this symmetry, and the geometry of the optimal input
(isolated points, curves, or boundary support) is only partly classified. When $H$ is diagonal
the box-constrained channel splits into two scalar Smith channels, so the question is how the
mixing by $H$ interacts with the box.

The catalog entry `amplitude-constrained-awgn-support` asks whether the number of mass points of
the scalar real optimal input is monotone in $A$; this entry asks about vector and MIMO channels.

**Related questions.**
- *Complex scalar (quadrature) channel,* $|X| \le A$ in $\mathbb{C}$: a closed form for $C(A)$,
  and the exact high-$A$ asymptotic coefficient of the number of rings $K_2^\star(A)$ of the
  optimal input.
- *Euclidean-ball constraint with non-isotropic $H$:* $\|X\|_2 \le A$, $Y = HX + Z$ with unequal
  singular values. Determine the geometry of $P_X^\star$.
- *General dimension:* the exact capacity $C(H, A)$, the structure of $P_X^\star$, and its
  high-amplitude support asymptotics as $A \to \infty$, for $n$-dimensional real or complex MIMO
  channels under ball or box constraints.

## What is known

- **Scalar real channel.** The optimal input is discrete with finite support (Smith 1971). A
  December 2026 preprint derives the high-amplitude support cardinality asymptotics
  $\sim \frac{3}{4\pi}(3\pi/2)^{1/3} A^{4/3}$ (Li 2026, arXiv:2612.10235, pending peer review),
  complementing lower bounds by Firdaus, Barletta and Dytso (2026).
- **Isotropic ball, $H = I_n$, $\|X\|_2 \le A$.** The optimal input is supported on finitely
  many concentric $(n-1)$-spheres, with discrete radii and uniform distribution on each sphere
  (Shamai–Bar-David 1995 for $n = 2$, complex quadrature; Rassouli–Clerckx 2016;
  Dytso–Goldenbaum–Poor–Shamai 2019). Dytso et al. (2019) bound the number of shells for large $A$.
- **Non-isotropic MIMO.** For $H \ne I$, e.g. $2 \times 2$ real MIMO with $\|X\|_2 \le A$ or with
  a box constraint, the exact geometry of $P_X^\star$ (discrete points versus one-dimensional curves
  versus boundary support) was only partially classified (Dytso–Bustin–Poor–Shamai, 2018–2020).
- **Open.** For $n = 2$ complex quadrature, neither a closed-form $C(A)$ nor the exact high-$A$
  coefficient of the ring count is known; for general $2 \times 2$ MIMO with per-antenna peak
  constraints, whether $P_X^\star$ has finite support for all invertible $H$ is open (curated list,
  citing the works above).
- **Pitfalls.** Do not assume concentric spheres remain optimal when $H$ has unequal singular
  values or under a box constraint $\|X\|_\infty \le A$, which breaks rotational symmetry. The scalar
  $A^{4/3}$ asymptotics are claimed in an unrefereed December 2026 preprint (Li 2026).

## References

- J. G. Smith, "The information capacity of amplitude- and variance-constrained scalar Gaussian
  channels," Inform. Control, 1971.
- S. Shamai (Shitz) and I. Bar-David, "The capacity of average and peak-power-limited quadrature
  Gaussian channels," IEEE Trans. Inf. Theory, 1995.
- A. Dytso, M. Goldenbaum, H. V. Poor, and S. Shamai (Shitz), "Amplitude constrained MIMO
  channels: Properties of optimal input distributions and bounds on the capacity," Entropy, 2019.
- L. Li, "Support asymptotics of the capacity-achieving input distribution for the
  amplitude-constrained Gaussian channel via heat flow," arXiv:2612.10235, 2026 (unrefereed).
