---
id: brascamp-lieb-stability
title: Quantitative Stability of the General Brascamp–Lieb Inequality
summary: The Brascamp–Lieb inequality contains the entropy power, Young and Loomis–Whitney inequalities as special cases, and Gaussians are its extremizers. If a random vector nearly attains equality, must it be close to an extremizer, and how close? Sharp answers exist only for special cases.
status: attempted
category: entropy-inequalities
posed_by: folklore, following Bennett, Carbery, Christ and Tao
posed_year: 2008
tags: [entropy-inequalities, brascamp-lieb, stability, functional-inequalities, gaussian-extremizers]
lean_status: pending
---

## Statement

A **Brascamp–Lieb datum** $(\mathbf{B}, \mathbf{c})$ consists of surjective linear maps
$B_j : \mathbb{R}^n \to \mathbb{R}^{n_j}$ and exponents $c_j > 0$, $j = 1, \dots, m$. Its
**Brascamp–Lieb constant** is
$$\mathrm{BL}(\mathbf{B}, \mathbf{c}) = \sup_{f_j \ge 0}
\frac{\int_{\mathbb{R}^n} \prod_{j=1}^m f_j(B_j x)^{c_j}\,dx}{\prod_{j=1}^m \big(\int_{\mathbb{R}^{n_j}} f_j\big)^{c_j}}.$$
Assume the datum is **feasible**, $\mathrm{BL}(\mathbf{B}, \mathbf{c}) < \infty$, which by
Bennett, Carbery, Christ and Tao (2008) means $\sum_j c_j n_j = n$ and
$\sum_j c_j \dim(B_j V) \ge \dim V$ for every subspace $V \subseteq \mathbb{R}^n$. In the
dual entropic form (Carlen and Cordero-Erausquin 2009), every random vector $X$ in
$\mathbb{R}^n$ with finite second moment and a density satisfies
$$\delta(X) := \sum_{j=1}^m c_j\, h(B_j X) - h(X) + \ln \mathrm{BL}(\mathbf{B}, \mathbf{c}) \ \ge\ 0,$$
where $h$ is differential entropy in nats. Let $\mathcal{E}$ be the set of laws with
$\delta(X) = 0$ (the extremizers), and assume $\mathcal{E}$ is non-empty, i.e. the datum is
**extremizable**; by Bennett, Carbery, Christ and Tao it then contains centred Gaussians.
Let $D(X \,\|\, \mathcal{E}) = \inf_{Z \in \mathcal{E}} D(P_X \,\|\, P_Z)$ be the
relative-entropy distance to the extremizers. Both $\delta$ and
$D(\cdot \,\|\, \mathcal{E})$ are invariant under dilations of $X$.

Define the **stability exponent** $\alpha^*(\mathbf{B}, \mathbf{c})$ as the supremum of
$\alpha > 0$ for which there is a constant $K < \infty$ with
$$D(X \,\|\, \mathcal{E}) \le K\, \delta(X)^{\alpha} \qquad \text{for every such } X \text{ with } \delta(X) \le 1$$
(and $\alpha^* = 0$ if no such $\alpha$ exists).

**Problem.** For general extremizable data, including non-simple data that have critical
subspaces ($\sum_j c_j \dim(B_j V) = \dim V$ for some proper non-zero $V$), prove that
$\alpha^*(\mathbf{B}, \mathbf{c}) > 0$ with an explicit constant $K$, or find a datum with
$\alpha^* = 0$; and determine the sharp exponent $\alpha^*$, dimension-free where possible.
Analogous formulations with $L^1$ or $W_2$ distance in place of relative entropy also
count.

## Background

The Brascamp–Lieb inequality is a single family that contains Hölder's inequality, the
sharp Young convolution inequality, the Loomis–Whitney inequality and, through its entropic
dual, Shannon's entropy power inequality, Han's inequality and entropy subadditivity. Lieb
(1990) proved that the constant is exhausted by centred Gaussians, and Bennett, Carbery,
Christ and Tao (2008) characterized finiteness and the existence and structure of
extremizers. Courtade and Liu (2021) unified the forward and reverse Brascamp–Lieb
inequalities with information-theoretic applications (see also the catalog entry
`gaussian-optimality-mutual-information`).

A stability theorem says that near-equality forces near-extremality, quantitatively. Such
results are the analytic core of robust versions of the entropy power inequality and of
hypercontractivity, and they control the behaviour of near-optimal codes and estimators in
problems that reduce to Brascamp–Lieb functionals.

**Related questions.** (i) Stability for the reverse Brascamp–Lieb (Barthe) inequality.
(ii) The explicit dependence of $K$ on $(\mathbf{B}, \mathbf{c})$.

## What is known

- **Gaussian extremizers:** Lieb (1990) proved that $\mathrm{BL}(\mathbf{B}, \mathbf{c})$
  is always exhausted by centred Gaussians.
- **Finiteness and extremizers:** Bennett, Carbery, Christ and Tao (2008) characterized
  finiteness ($\sum_j c_j \dim(B_j V) \ge \dim V$ for all subspaces $V$, plus the scaling
  condition) and the existence of Gaussian extremizers.
- **Entropic duality:** Carlen and Cordero-Erausquin (2009) established the exact duality
  between Brascamp–Lieb inequalities and entropy subadditivity.
- **Forward–reverse unification:** Courtade and Liu (2021).
- **Special cases with stability:** sharp Young's inequality (Christ 2014); Loomis–Whitney
  and Bollobás–Thomason; and simple Brascamp–Lieb data under strict subspace inequality
  (Bennett, Bez, Flock and Lee 2018; Valdimarsson).
- **Open:** uniform quantitative stability with explicit, sharp exponents and explicit
  dependence on $(\mathbf{B}, \mathbf{c})$ for general non-simple Gaussian-extremizable
  data, and for the reverse (Barthe) inequality.
- **Pitfalls.** When critical subspaces exist, non-Gaussian extremizers can exist (for
  example product measures in Loomis–Whitney). Stability towards Gaussians can then hold
  only for simple data, or up to quotienting by critical subspaces; this is why the
  Statement measures distance to the full extremizer set $\mathcal{E}$.

## References

- E. H. Lieb, "Gaussian kernels have only Gaussian maximizers," Invent. Math., 1990.
- J. Bennett, A. Carbery, M. Christ, and T. Tao, "The Brascamp–Lieb inequalities:
  Finiteness, structure and extremals," Geom. Funct. Anal., 2008.
- E. A. Carlen and D. Cordero-Erausquin, "Subadditivity of the entropy and its relation to
  Brascamp–Lieb type inequalities," Geom. Funct. Anal., 2009.
- T. A. Courtade and J. Liu, "Euclidean forward–reverse Brascamp–Lieb inequalities," IEEE
  Trans. Inf. Theory, 2021.
