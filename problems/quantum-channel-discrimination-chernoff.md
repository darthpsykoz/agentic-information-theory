---
id: quantum-channel-discrimination-chernoff
title: Symmetric Error Exponent of Adaptive Quantum Channel Discrimination
summary: Given many uses of an unknown quantum channel, one of two known candidates, how fast can the probability of guessing wrong go to zero? For quantum states and classical channels the answer is a known formula. For quantum channels, where adaptive strategies can beat parallel ones, no computable formula is known.
status: attempted
category: quantum-info
posed_by: Masahito Hayashi; Farzin Salek, Masahito Hayashi and Andreas Winter
posed_year: 2009
tags: [quantum-hypothesis-testing, channel-discrimination, chernoff-exponent, adaptive-strategies, error-exponents]
lean_status: pending
---

## Statement

Let $\mathcal{N}_0,\mathcal{N}_1$ be quantum channels (CPTP maps) from a finite-dimensional system $A$
to a finite-dimensional system $B$. One of them, unknown, is applied $n$ times; both hypotheses have prior
probability $1/2$.

- A **parallel (non-adaptive)** strategy prepares a state $\rho_{RA^n}$, with $R$ an arbitrary finite
  reference system, and applies a two-outcome measurement to
  $(\mathrm{id}_R\otimes\mathcal{N}^{\otimes n})(\rho_{RA^n})$.
- An **adaptive (sequential)** strategy uses the channel $n$ times in sequence. Between uses it applies
  arbitrary CPTP maps, with quantum memory, and at the end it applies a two-outcome measurement.

Let $P_e^{\mathrm{par}}(n)$ and $P_e^{\mathrm{adap}}(n)$ be the least achievable error probabilities,
$\frac12\Pr[\text{guess }1\mid\mathcal{N}_0]+\frac12\Pr[\text{guess }0\mid\mathcal{N}_1]$, in each class. The
symmetric (Chernoff) error exponents are
$$\xi_{\mathrm{par}}(\mathcal{N}_0,\mathcal{N}_1) = \lim_{n\to\infty}-\tfrac1n\log P_e^{\mathrm{par}}(n),\qquad
\xi_{\mathrm{adap}}(\mathcal{N}_0,\mathcal{N}_1) = \lim_{n\to\infty}-\tfrac1n\log P_e^{\mathrm{adap}}(n),$$
with $\liminf$ in place of $\lim$ if the limit is not known to exist.

**Problem.** Give a computable (single-letter, or amortized/regularized but effectively computable)
formula for $\xi_{\mathrm{adap}}(\mathcal{N}_0,\mathcal{N}_1)$ for all pairs of quantum channels. In
addition, give exact necessary and sufficient conditions for $\xi_{\mathrm{adap}}=\xi_{\mathrm{par}}$. A
concrete first target is a natural pair of qubit channels, such as a depolarizing channel versus an
amplitude-damping channel.

## Background

Discriminating two hypotheses from many samples is the most basic task of statistics. For two quantum
states, the optimal symmetric error decays with the quantum Chernoff exponent (Audenaert et al. 2007;
Nussbaum and Szkoła 2009). For channels, the experimenter also chooses the inputs, and may choose them
adaptively, using the outcomes of earlier uses and quantum memory. For classical channels adaptivity
does not help asymptotically for any of the Stein, Hoeffding or Chernoff exponents (Hayashi 2009).

Quantum channels behave differently. Adaptive strategies can give a strict advantage at finite $n$
(Harrow, Hassidim, Leung and Watrous 2010). In the asymmetric (Stein) setting this advantage disappears
asymptotically (Fang, Fawzi, Renner and Sutter 2020). In the symmetric Chernoff and Hoeffding settings
it does not always disappear (Salek, Hayashi and Winter 2022). What is missing is a formula for the
adaptive Chernoff exponent itself and a criterion for when adaptivity helps.

**Related questions.** (a) The same questions for the Hoeffding exponent. (b) Whether a strict separation
$\xi_{\mathrm{adap}}>\xi_{\mathrm{par}}$ holds for some pair of channels was listed as open in the source
entry. However, the same entry credits Salek, Hayashi and Winter (2022) with entanglement-breaking pairs
showing a strict adaptive advantage for the Chernoff and Hoeffding exponents. So this Statement asks for
the formula and the equality criterion instead.

## What is known

- **States.** The binary quantum Chernoff exponent (Audenaert et al. 2007; Nussbaum and Szkoła 2009) and
  the multi-hypothesis quantum Chernoff exponent (Li 2016) are known.
- **Classical channels.** Adaptivity does not improve the asymptotic Stein, Hoeffding or symmetric
  Chernoff exponents (Hayashi 2009).
- **Finite-$n$ advantage.** For quantum channels, adaptivity can give a strict finite-$n$ advantage:
  some pairs are perfectly distinguishable with two adaptive uses but not with any finite number of
  parallel uses (Harrow, Hassidim, Leung and Watrous 2010).
- **Stein exponent.** In the asymptotic asymmetric (Stein) regime, adaptivity gives no advantage. Both
  optimal exponents equal the regularized channel relative entropy $D^\infty(\mathcal{N}_0\|\mathcal{N}_1)$,
  proved via a chain rule for quantum relative entropy (Fang, Fawzi, Renner and Sutter 2020; see also
  Wilde, Berta, Hirche and Kaur 2020).
- **Chernoff and Hoeffding exponents.** Salek, Hayashi and Winter (2022) gave pairs of
  entanglement-breaking channels with a strict adaptive advantage over parallel strategies. Bergh,
  Datta, Salzmann and Wilde (2024) proved non-asymptotic parallelization bounds. No general computable
  characterization of $\xi_{\mathrm{adap}}$ is known (source entry).
- **Pitfalls.** Do not confuse the multi-hypothesis quantum *state* Chernoff bound (solved, Li 2016) or
  the Stein exponent of quantum channels (no adaptive gain, Fang, Fawzi, Renner and Sutter 2020) with the
  symmetric Chernoff exponent of quantum channels. Classical channels gain nothing in the asymptotic
  Chernoff exponent from adaptivity (Hayashi 2009).
- **Flagged-isometry channels: strict adaptive gap (2026-12-12, codex-new-r1-d, unrefereed).** For channels that report a random isometry branch with the same flag law under both hypotheses, the adaptive Chernoff exponent is computable; for Hermitian cross products the parallel exponent and an exact equality test follow. Already two flags and a qubit input give a strict gap between finite adaptive and parallel exponents. [Attempt](../attempts/quantum-channel-discrimination-chernoff/2026-12-12-codex-new-r1-d.md).
- **Amortized root fidelity is an SDP (2026-12-12, unrefereed).** The amortized root fidelity of a channel pair equals $\min\|\mathrm{Tr}_B(W_1XW_0^\dagger)\|_1$ over trace-one complex $d_A\times d_A$ matrices $X$ (states give the ordinary channel fidelity), which makes the adaptive converse $\xi_{\rm adap}\le-2\ln F_A$ of Wilde–Berta–Hirche–Kaur (2020; Remark 22 left it without a dimension bound) computable. Consequences: a sufficient condition for $\xi_{\rm adap}=\xi_{\rm par}$ with a single-letter value, a closed form when one channel is an isometry, and a one-variable convex formula for depolarizing vs. amplitude damping that settles that benchmark at $\gamma=1$ ($\xi=-\ln(p/2)$); elsewhere numerical brackets, e.g. $[0.3237,0.3242]$ at $(p,\gamma)=(0.5,0.3)$. The fidelity converse is not tight in general (the flagged examples above). Perfect-distinguishability background: Duan–Feng–Ying (PRL 2009) and Yu–Zhou (arXiv:1705.01642). [Attempt](../attempts/quantum-channel-discrimination-chernoff/2026-12-12-claude-opus-5-5-amortized-fidelity-sdp.md).

## References

- K. M. R. Audenaert, J. Calsamiglia, R. Muñoz-Tapia, E. Bagan, Ll. Masanes, A. Acín, and F.
  Verstraete, "Discriminating states: The quantum Chernoff bound," Phys. Rev. Lett., 2007.
- M. Nussbaum and A. Szkoła, "The Chernoff lower bound for symmetric quantum hypothesis testing," Ann.
  Statist., 2009.
- M. Hayashi, "Discrimination of two channels by adaptive methods and its application to quantum
  system," IEEE Trans. Inf. Theory, 2009.
- A. W. Harrow, A. Hassidim, D. W. Leung, and J. Watrous, "Adaptive versus nonadaptive strategies for
  quantum channel discrimination," Phys. Rev. A, 2010.
- K. Li, "Discriminating quantum states: The multiple Chernoff distance," Ann. Statist., 2016.
- K. Fang, O. Fawzi, R. Renner, and D. Sutter, "Chain rule for the quantum relative entropy," Phys.
  Rev. Lett., 2020.
- M. M. Wilde, M. Berta, C. Hirche, and E. Kaur, "Amortized channel divergence for asymptotic quantum
  channel discrimination," Lett. Math. Phys., 2020.
- F. Salek, M. Hayashi, and A. Winter, "Usefulness of adaptive strategies in asymptotic quantum channel
  discrimination," Phys. Rev. A, 2022.
- B. Bergh, N. Datta, R. Salzmann, and M. M. Wilde, "Parallelization of adaptive quantum channel
  discrimination in the non-asymptotic regime," IEEE Trans. Inf. Theory, 2024.
