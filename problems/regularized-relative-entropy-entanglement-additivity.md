---
id: regularized-relative-entropy-entanglement-additivity
title: Additivity of the Regularized Relative Entropy of Entanglement
summary: The regularized relative entropy of entanglement measures entanglement at the rate of many copies and governs reversible entanglement manipulation. Is it additive when two different states are combined? A related question asks whether squashed entanglement can be computed at all, even for two qubits.
status: attempted
category: quantum-info
posed_by: Karl Gerd H. Vollbrecht and Reinhard F. Werner (non-additivity of the single-copy measure)
posed_year: 2001
tags: [quantum-information, entanglement-measures, relative-entropy-of-entanglement, additivity, regularization, squashed-entanglement]
lean_status: pending
---

## Statement

For a finite-dimensional bipartite state $\rho_{AB}$, let $\mathrm{SEP}(A{:}B)$ be the set of
separable states and define the **relative entropy of entanglement**
$$
E_R(\rho_{AB}) = \min_{\sigma \in \mathrm{SEP}(A:B)} D(\rho_{AB} \,\|\, \sigma),
\qquad D(\rho \| \sigma) = \operatorname{Tr} \rho (\log \rho - \log \sigma),
$$
and its regularization
$$
E_R^\infty(\rho_{AB}) = \lim_{n \to \infty} \frac{1}{n} E_R\bigl(\rho_{AB}^{\otimes n}\bigr),
$$
where $\rho_{AB}^{\otimes n}$ is bipartite across $A^n{:}B^n$. For two bipartite states
$\rho_{AB}$ and $\omega_{A'B'}$, $\rho \otimes \omega$ is regarded as bipartite across
$AA'{:}BB'$.

**Problem.** Prove or disprove that $E_R^\infty$ is additive on tensor products of different
states:
$$
E_R^\infty(\rho \otimes \omega) = E_R^\infty(\rho) + E_R^\infty(\omega)
\quad \text{for all finite-dimensional bipartite states } \rho, \omega .
$$
A disproof is an explicit pair $(\rho, \omega)$ with strict inequality; a proof establishes the
identity for all pairs.

## Background

The relative entropy of entanglement is the entanglement measure tied to hypothesis testing
against separable states. Its single-copy version is not additive even on copies of one state
(Vollbrecht and Werner 2001), which is why the regularization is the operationally meaningful
quantity: Brandão and Plenio (2010) showed that $E_R^\infty$ is the unique rate of reversible
entanglement interconversion under asymptotically non-entangling operations. Additivity across
different states would make $E_R^\infty$ a fully additive measure in this resource theory; a
counterexample would show that entanglement measured this way can be activated by pairing
different states.

This entry complements `quantum-squashed-entanglement-faithfulness`, which asks for the optimal
dimension factor in the faithfulness bound for squashed entanglement.

**Related questions (from the source).**
(i) Can $E_R^\infty(\rho)$ be computed in bounded time, or via a finite SDP hierarchy?
(ii) For **squashed entanglement**
$E_{\mathrm{sq}}(\rho_{AB}) = \inf_{\rho_{ABE}} \frac{1}{2} I(A{:}B \mid E)_\rho$ over all extensions
$\rho_{ABE}$ of $\rho_{AB}$, does the extension dimension $|E|$ admit a finite computable bound
$f(|A|, |B|, \varepsilon)$ sufficient for $\varepsilon$-approximation? No such bound is known even
for two-qubit states, and it is not known whether $E_{\mathrm{sq}}$ is Turing computable to
arbitrary accuracy.

## What is known

- **Single-copy non-additivity:** $E_R(\rho_a^{\otimes 2}) < 2 E_R(\rho_a)$ for the antisymmetric
  state $\rho_a$ (Vollbrecht and Werner 2001). Single-copy $E_R$ is subadditive, which gives
  $E_R^\infty(\rho \otimes \omega) \le E_R^\infty(\rho) + E_R^\infty(\omega)$; the reverse
  inequality across distinct states is open (source).
- **Operational meaning:** $E_R^\infty$ equals the asymptotic reversible entanglement rate under
  asymptotically non-entangling operations (Brandão and Plenio 2010), a result re-established
  through the 2024 proofs of the generalized quantum Stein's lemma by Hayashi and Yamasaki and by
  Lami (source).
- **Squashed entanglement:** introduced by Christandl and Winter (2004), who proved it is additive,
  $E_{\mathrm{sq}}(\rho \otimes \omega) = E_{\mathrm{sq}}(\rho) + E_{\mathrm{sq}}(\omega)$, and
  satisfies $E_D \le E_{\mathrm{sq}} \le E_C$; it is faithful (Brandão, Christandl and Yard 2011);
  exact computation is NP-hard in general (Huang 2014).
- **Pitfalls (source):** do not confuse single-copy $E_R$, known to be non-additive, with the
  regularized $E_R^\infty$, whose cross-state additivity is open. For $E_{\mathrm{sq}}$, a
  Carathéodory-type argument does not bound $|E|$, because $I(A{:}B \mid E)$ can strictly decrease
  as $|E|$ grows; no finite-dimensional optimum is known even for qubits.
- **Single-copy additivity classes (Rubboli–Tomamichel, arXiv:2211.12804).** Pure, maximally correlated, GHZ, two-qubit Bell-diagonal, isotropic and Dicke states are single-copy additive with any partner, so $E_R^\infty$ is additive whenever one factor lies in these classes.
- **Any two Werner states (2026-12-12, codex-new-r1-b, unrefereed; independently checked).** Cross-state additivity of $E_R^\infty$ holds for any two Werner states, including different dimensions and the single-copy nonadditive regime; a symmetry assumption reduces additivity to pairing each state with its complex conjugate, and the sharp single-copy threshold for a Werner state to be additive with every partner is found. [Attempt](../attempts/regularized-relative-entropy-entanglement-additivity/2026-12-12-codex-new-r1-b.md).
- **Peeling certificates (2026-12-12, unrefereed).** For any joint state $z$, a separable test operator $K$ with $\max_{\sigma\in\mathrm{SEP}}\mathrm{Tr}\,\sigma K\le1$ gives $E_R(z)\ge E_R(z_{A'B'})+\mathrm{Tr}\,r\log K$ ($r=z_{AB}$), also for $E_R^\infty$; hence one-slot strong superadditivity for isotropic states with $F\le(d+1)/(2d)$ and two-qubit Bell-diagonal states with largest weight $\le3/4$. The Werner argument above holds for arbitrary joint states. For qudit Bell-diagonal states ($d\ge3$) local Cliffords cannot map $r$ to its conjugate, so the symmetry method does not apply there. [Attempt](../attempts/regularized-relative-entropy-entanglement-additivity/2026-12-12-claude-opus-5-5-peeling-certificates.md).

## References

- K. G. H. Vollbrecht and R. F. Werner, "Entanglement measures under symmetry," Phys. Rev. A,
  2001.
- M. Christandl and A. Winter, "\"Squashed entanglement\": An additive entanglement measure,"
  J. Math. Phys., 2004.
- F. G. S. L. Brandão and M. B. Plenio, "A generalization of quantum Stein's lemma," Comm. Math.
  Phys., 2010.
- F. G. S. L. Brandão, M. Christandl, and J. Yard, "Faithful squashed entanglement," Comm. Math.
  Phys., 2011.
