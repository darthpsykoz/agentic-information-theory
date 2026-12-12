---
id: quantum-sdpi-tensorization
title: Tensorization of Quantum Strong Data Processing Coefficients for Relative Entropy
summary: A strong data processing coefficient says how much a noisy channel must shrink relative entropy. For classical channels the coefficient of two parallel channels is the larger of the two. Does this tensorization hold for quantum channels and Umegaki relative entropy, or is there an explicit counterexample?
status: attempted
category: quantum-info
posed_by: Fumio Hiai and Mary Beth Ruskai (quantum contraction coefficients)
posed_year: 2016
tags: [quantum-information, strong-data-processing, contraction-coefficients, relative-entropy, tensorization]
lean_status: pending
---

## Statement

For a quantum channel (CPTP map) $\mathcal{N} : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$
between finite-dimensional Hilbert spaces, define the **relative-entropy contraction coefficient**
$$
\eta_D(\mathcal{N}) = \sup_{\substack{\rho, \sigma \in \mathcal{S}(\mathcal{H}_A) \\ 0 < D(\rho \| \sigma) < \infty}}
\frac{D\bigl(\mathcal{N}(\rho) \,\|\, \mathcal{N}(\sigma)\bigr)}{D(\rho \,\|\, \sigma)},
$$
where $D(\rho \| \sigma) = \operatorname{Tr} \rho (\log \rho - \log \sigma)$ is the Umegaki relative
entropy. Always $\eta_D(\mathcal{N}_1 \otimes \mathcal{N}_2) \ge \max\{\eta_D(\mathcal{N}_1),
\eta_D(\mathcal{N}_2)\}$.

**Problem.** Prove or disprove: for all finite-dimensional quantum channels $\mathcal{N}_1$,
$\mathcal{N}_2$,
$$
\eta_D(\mathcal{N}_1 \otimes \mathcal{N}_2) = \max\{\eta_D(\mathcal{N}_1), \eta_D(\mathcal{N}_2)\}.
$$
A disproof is an explicit pair of channels (for instance a qubit channel $\mathcal{N}$ with
$\eta_D(\mathcal{N}^{\otimes 2}) > \eta_D(\mathcal{N})$); a proof establishes the identity for all
pairs.

## Background

Strong data processing inequalities quantify how much a noisy channel must contract a divergence
and drive results on noisy computation, mixing times and privacy. For classical channels the KL
contraction coefficient tensorizes: $\eta_{\mathrm{KL}}(W_1 \otimes W_2) =
\max\{\eta_{\mathrm{KL}}(W_1), \eta_{\mathrm{KL}}(W_2)\}$ (Ahlswede and Gács 1976 for product
inputs; Polyanskiy and Wu 2017 over arbitrary correlated inputs). Total-variation contraction
does not tensorize even classically: for $\mathrm{BSC}^{\otimes n}$ the all-zero and all-one
inputs become arbitrarily distinguishable as $n \to \infty$. The quantum question is whether
the relative-entropy property survives non-commutativity and entangled inputs.

The classical equality question between KL and $\chi^2$ coefficients is the catalog entry
`sdpi-kl-vs-chisq-equality`; the present entry is its quantum, tensorization counterpart.

**Related questions (from the source).**
(i) Does complete tensorization $\sup_k \eta_D(\mathcal{N} \otimes \mathrm{id}_k) = \eta_D(\mathcal{N})$
fail for explicit channels? Determine the completely bounded constant
$\eta_D^{\mathrm{cb}}(\mathcal{N}) = \sup_d \eta_D(\mathcal{N} \otimes \mathrm{id}_d)$ for general
qubit channels such as amplitude damping $\mathcal{A}_\gamma$.
(ii) Find exact conditions for $\eta_D(\mathcal{N}) = \eta_{\chi^2}(\mathcal{N})$ (for quantum
$\chi^2_\kappa$-divergences) and for strict separation $\eta_D(\mathcal{N}) < \eta_{\mathrm{Tr}}(\mathcal{N})$,
and analogous questions for Petz–Rényi divergences $D_\alpha$ and fixed-reference coefficients
$\eta_D(\mathcal{N}, \sigma)$.

## What is known

- **Classical tensorization:** $\eta_{\mathrm{KL}}$ tensorizes for all classical channels
  (Ahlswede and Gács 1976 for product inputs; Polyanskiy and Wu 2017 in general), while
  $\eta_{\mathrm{TV}}$ does not (source).
- **Quantum coefficients for specific channels:** Hiai and Ruskai (2016) analyzed $\eta_{\chi^2}$,
  $\eta_D$ and $\eta_{\mathrm{Tr}}$ for depolarizing and qubit channels.
- **$\chi^2$ tensorization with fixed reference:** Cao and Lu (2019) proved tensorization for
  quantum $\chi^2$-divergences under fixed reference states.
- **Special channel classes:** Hirche, Rouzé and Stilck França (2022) proved tensorization for
  quantum–classical and selected channel classes.
- **Complete inequalities for semigroups:** Gao and Rouzé (2022) proved complete modified
  log-Sobolev inequalities for quantum Markov semigroups via non-commutative $L_p$ spaces.
- **Private channels:** Nuradha and Wilde (2024) studied contraction of private quantum channels
  and quantum SDPI.
- **Pitfalls (source):** distinguish the global coefficient $\eta_D(\mathcal{N})$ from the
  fixed-reference coefficient $\eta_D(\mathcal{N}, \sigma)$; even classically the fixed-reference
  $\eta_{\mathrm{KL}}(W, \mu)$ can differ from $\eta_{\chi^2}(W, \mu)$. Since $\eta_{\mathrm{TV}}$
  already fails tensorization classically, the property tested in the quantum regime is
  relative-entropy tensorization.

## References

- F. Hiai and M. B. Ruskai, "Contraction coefficients for noisy quantum channels," J. Math.
  Phys., 2016.
- L. Cao and J. Lu, "Tensorization of the strong data processing inequality for quantum
  $\chi^2$-divergences," Quantum, 2019.
- C. Hirche, C. Rouzé, and D. Stilck França, "On contraction coefficients, partial orders and
  approximation of capacities for quantum channels," Quantum, 2022.
- L. Gao and C. Rouzé, "Complete entropic inequalities for quantum Markov chains," Arch. Ration.
  Mech. Anal., 2022.
- T. Nuradha and M. M. Wilde, "Contraction of private quantum channels and quantum SDPI," IEEE
  Trans. Inf. Theory, 2024.
