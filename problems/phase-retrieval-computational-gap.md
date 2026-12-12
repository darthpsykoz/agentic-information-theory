---
id: phase-retrieval-computational-gap
title: Information–Computation Gap for Full Recovery in Gaussian Phase Retrieval
summary: A signal is measured only through magnitudes of random linear projections. Exact recovery is possible in principle once measurements exceed the dimension, but known efficient algorithms need about 13 percent more. Is that narrow gap a genuine computational barrier, or can a better algorithm close it?
status: attempted
category: statistical-info-theory
posed_by: Jean Barbier, Florent Krzakala, Nicolas Macris, Léo Miolane, and Lenka Zdeborová
posed_year: 2019
tags: [phase-retrieval, statistical-computational-gap, approximate-message-passing, generalized-linear-models, high-dimensional-inference]
lean_status: pending
---

## Statement

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. Observe $m = \lfloor \alpha d \rfloor$ phaseless
measurements
$$y_i = |\langle a_i, x^* \rangle|^2 + w_i, \qquad i = 1, \dots, m,$$
of an unknown signal $x^* \in \mathbb{K}^d$ with i.i.d. standard Gaussian sensing vectors
$a_i \sim \mathcal N_{\mathbb{K}}(0, I_d)$ and noise $w_i$; in the noiseless case $w_i = 0$. The
signal has i.i.d. standard Gaussian entries (the standard prior under which the thresholds below
are computed), and recovery is up to a global sign ($\mathbb{K} = \mathbb{R}$) or phase
($\mathbb{K} = \mathbb{C}$). Consider the limit $d \to \infty$ at fixed oversampling ratio
$\alpha = m/d$.

Let $\alpha_{\mathrm{alg}}$ be the infimum of $\alpha$ for which some polynomial-time algorithm
achieves vanishing normalized mean squared error in the noiseless model.

**Problem.** In the noiseless real case, determine $\alpha_{\mathrm{alg}}$. In particular, prove
or refute that $\alpha_{\mathrm{alg}} = \alpha_{\mathrm{AMP}} \approx 1.13$, i.e. that no
polynomial-time algorithm achieves vanishing error for $\alpha \in (1, \alpha_{\mathrm{AMP}})$,
where full recovery is information-theoretically possible. Either a matching lower bound in a
recognized model of computation (low-degree, statistical query, overlap gap) or a
polynomial-time algorithm succeeding below $\alpha_{\mathrm{AMP}}$ would count as progress; a
full answer settles the complex case ($\alpha \in (2, 2.027)$) too.

## Background

Phase retrieval arises in X-ray crystallography, optics and imaging, where only intensities can be
measured. Barbier, Krzakala, Macris, Miolane and Zdeborová (2019) proved the replica-symmetric
formula for the Bayes-optimal mutual information and MMSE of all generalized linear models,
including phase retrieval, and state evolution of approximate message passing (AMP) locates the
algorithmic threshold. Their analysis predicts a narrow "hard" region in which exact recovery is
information-theoretically possible but AMP fails.

**Related questions (from the source).**
- The exact computational threshold for Bayes-optimal estimation in the noisy model.
- Structured or sparse phase retrieval: for $k$-sparse $x^*$, convex PhaseLift needs $m \asymp k^2$
  measurements, while the information-theoretic requirement is $m \asymp k \log(d/k)$.

## What is known

- **IT threshold, noiseless real case:** exact recovery is information-theoretically possible
  above $\alpha_{\mathrm{IT}} = 1$; uniqueness up to global sign holds for $m \ge 2d - 1$
  (Balan, Casazza and Edidin 2006). In the complex case $\alpha_{\mathrm{IT}} = 2$ (source).
- **Weak recovery:** the information-theoretic and spectral thresholds for weak recovery coincide at
  $\alpha_{\mathrm{WR}} = 1/2$ in the real case and $1$ in the complex case (Mondelli and Montanari
  2019; Luo, Alghamdi and Lu 2019).
- **Bayes-optimal limits:** the replica-symmetric MMSE and mutual information are proved for all
  generalized linear models, including phase retrieval (Barbier, Krzakala, Macris, Miolane and
  Zdeborová 2019).
- **AMP threshold:** under standard Gaussian priors state evolution places the AMP full-recovery
  threshold at $\alpha_{\mathrm{AMP}} \approx 1.13$ (real) and $\alpha_{\mathrm{AMP}} \approx 2.027$
  (complex); spectral initialization combined with GAMP or Wirtinger flow succeeds above
  $\alpha_{\mathrm{AMP}}$ (Barbier et al. 2019, as summarized in the source).
- **Convex relaxation:** PhaseLift gives exact and stable recovery by semidefinite programming
  (Candès, Strohmer and Voroninski 2013).
- **Pitfalls:** do not conflate weak recovery, where spectral methods match the IT threshold, with
  full/exact recovery in $(1, 1.13)$. Non-Gaussian priors, such as discrete binary signals, can
  admit lattice-reduction algorithms when the noise vanishes (source).

## References

- E. J. Candès, T. Strohmer, and V. Voroninski, "PhaseLift: Exact and stable signal recovery from
  magnitude measurements via convex programming," Comm. Pure Appl. Math., 2013.
- M. Mondelli and A. Montanari, "Fundamental limits of weak recovery with applications to phase
  retrieval," Found. Comput. Math., 2019.
- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase
  transitions in high-dimensional generalized linear models," Proc. Natl. Acad. Sci. USA, 2019.
- W. Luo, W. Alghamdi, and Y. M. Lu, "Optimal spectral initialization for signal recovery with
  applications to phase retrieval," IEEE Trans. Signal Process., 2019.
