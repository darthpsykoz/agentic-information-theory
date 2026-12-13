---
id: quantum-sdpi-tensorization
title: Percolation Product Law for Quantum Strong Data Processing Coefficients
summary: A strong data processing coefficient says how much a noisy channel must shrink relative entropy. For two classical channels in parallel, the coefficient obeys a percolation bound, 1 minus the product of the two survival probabilities. Does the same bound hold for quantum channels and Umegaki relative entropy, where the classical proof breaks down?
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

**Problem (revised 2026-12-12).** Prove or disprove the **quantum percolation bound**: for all
finite-dimensional quantum channels $\mathcal{N}_1$, $\mathcal{N}_2$,
$$
\eta_D(\mathcal{N}_1 \otimes \mathcal{N}_2) \le 1 - \bigl(1-\eta_D(\mathcal{N}_1)\bigr)\bigl(1-\eta_D(\mathcal{N}_2)\bigr).
$$
A disproof is an explicit pair of channels violating it (for instance a qubit channel $\mathcal{N}$
with $\eta_D(\mathcal{N}^{\otimes 2}) > 1-(1-\eta_D(\mathcal{N}))^2$); a proof establishes it for all
pairs. For classical channels this is the Polyanskiy–Wu site-percolation bound, and it is tight
for erasure channels. The broader goal is the exact product law for $\eta_D$.

*Revision note.* The original statement asked whether
$\eta_D(\mathcal{N}_1 \otimes \mathcal{N}_2) = \max\{\eta_D(\mathcal{N}_1), \eta_D(\mathcal{N}_2)\}$.
That identity is false already for classical channels: Hirche, Rouzé and Stilck França (Quantum 6,
862, 2022, Lemma 3.10) give $\eta_D(\mathcal E_\varepsilon^{\otimes n})=1-\varepsilon^n$ for erasure
channels, with a witness on diagonal states (two half-erasure channels give $3/4>1/2$). The
statement was replaced by the percolation bound, which is the natural quantitative replacement
and is open for two fully quantum factors.

## Background

Strong data processing inequalities quantify how much a noisy channel must contract a divergence
and drive results on noisy computation, mixing times and privacy. For classical channels the input-dependent
KL coefficient tensorizes over product reference distributions (Ahlswede and Gács 1976), but the
global coefficient of a product channel can exceed the larger factor: for erasure channels
$\eta_{\mathrm{KL}}(\mathrm{BEC}_\varepsilon^{\otimes n})=1-\varepsilon^n$, and
$\eta_{\mathrm{KL}}(\mathrm{BSC}^{\otimes n})\to1$. The correct classical product law is the
site-percolation bound $\eta_{\mathrm{KL}}(W_1\otimes W_2)\le1-(1-\eta_1)(1-\eta_2)$ of Polyanskiy
and Wu (2017), proved by conditioning on one channel's output. With quantum outputs that
conditioning step fails (quantum side information), so the quantum question is whether the
percolation law survives non-commutativity and entangled inputs.

The classical equality question between KL and $\chi^2$ coefficients is the catalog entry
`sdpi-kl-vs-chisq-equality`; the present entry is its quantum, product-channel counterpart.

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

- **Classical tensorization (fixed product reference only):** the input-dependent coefficient $\eta_{\mathrm{KL}}(W,\mu)$ tensorizes over product references (Ahlswede and Gács 1976; Polyanskiy and Wu 2017), while $\eta_{\mathrm{TV}}$ does not (source). The global coefficient does **not** tensorize as a maximum, even classically: $\eta_{\mathrm{KL}}(\mathrm{BEC}_\varepsilon^{\otimes n})=1-\varepsilon^n$ (HRSF 2022, Lemma 3.10; corrected 2026-12-12).
- **Fixed-product-reference quantum version also fails:** Cao (arXiv:2608.13204v2, Prop. 4).
- **Known cases of the percolation bound.** Classical channels (Polyanskiy–Wu 2017, Thm. 5, Cor. 6); one factor a quantum erasure channel (HRSF 2022, Lemma 3.9).
- **Product bounds (2026-12-12, unrefereed).** [codex-new-r1-e](../attempts/quantum-sdpi-tensorization/2026-12-12-codex-new-r1-e.md) attains equality in the HRSF upper bound (3.56) and shows a quantitative strict increase under repetition for classical-input channels. [This attempt](../attempts/quantum-sdpi-tensorization/2026-12-12-claude-opus-5-5-percolation-bound.md) proves the percolation bound $\eta(\mathcal M\otimes\mathcal N)\le1-(1-\eta(\mathcal M))(1-\eta(\mathcal N))$ when $\mathcal M$ has classical output (tight for classical erasure, e.g. $\eta(\mathrm{BEC}_e\otimes D_p)=1-e+e(1-p)^2$), the lower bound $\eta/(1-\eta)\ge\sum_i\eta_i/(1-\eta_i)$ for products of unital qubit channels, and a Bell-state obstruction to the classical conditional-data-processing step; numerics find no two-qubit violation of quantum percolation.
- **Quantum coefficients for specific channels:** Hiai and Ruskai (2016) analyzed $\eta_{\chi^2}$,
  $\eta_D$ and $\eta_{\mathrm{Tr}}$ for depolarizing and qubit channels.
- **$\chi^2$ tensorization with fixed reference:** Cao and Lu (2019) proved tensorization for
  quantum $\chi^2$-divergences under fixed reference states.
- **Special channel classes:** Hirche, Rouzé and Stilck França (2022, Lemmas 3.8–3.11) give product
  bounds and exact values for quantum–classical, erasure and selected channel classes; their Lemma 3.10
  is the erasure counterexample to the max-identity.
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
