---
id: holevo-additivity-qubit-channels
title: Additivity of the Holevo Capacity for All Qubit Channels
summary: Is the classical capacity of every single-qubit quantum channel given by its one-shot Holevo quantity, so that entangled inputs across channel uses never help? This is proved for unital, entanglement-breaking and amplitude-damping-type qubit channels, but general non-unital qubit channels remain open.
status: attempted
category: quantum-info
posed_by: Folklore (qubit case of the additivity conjecture, after Hastings 2009)
posed_year: 2009
tags: [quantum-information, classical-capacity, holevo-capacity, additivity, qubit-channels, minimum-output-entropy]
lean_status: pending
---

## Statement

Let $\mathcal{N} : \mathcal{B}(\mathbb{C}^2) \to \mathcal{B}(\mathbb{C}^2)$ be a completely positive trace-preserving (CPTP) map on a single qubit. Its **Holevo capacity** is
$$\chi(\mathcal{N}) = \max_{\{p_i, \rho_i\}} \Bigl[ S\Bigl(\sum_i p_i\, \mathcal{N}(\rho_i)\Bigr) - \sum_i p_i\, S\bigl(\mathcal{N}(\rho_i)\bigr) \Bigr],$$
where the maximum is over finite ensembles of input states and $S$ is the von Neumann entropy (in bits). By the Holevo–Schumacher–Westmoreland theorem its classical capacity is the regularization
$$C(\mathcal{N}) = \lim_{n \to \infty} \frac{1}{n}\, \chi\bigl(\mathcal{N}^{\otimes n}\bigr).$$

**Problem.** Prove or disprove: for every qubit channel $\mathcal{N}$ ($d_{\mathrm{in}} = d_{\mathrm{out}} = 2$), $\chi(\mathcal{N}^{\otimes n}) = n\,\chi(\mathcal{N})$ for all $n \ge 1$, so that $C(\mathcal{N}) = \chi(\mathcal{N})$.

A proof for all qubit channels, or an explicit qubit channel $\mathcal{N}$ and an $n$ with $\chi(\mathcal{N}^{\otimes n}) > n\,\chi(\mathcal{N})$, resolves the problem. A closely related formulation asks for additivity of the minimum output entropy $S_{\min}(\mathcal{N}) = \min_\rho S(\mathcal{N}(\rho))$, i.e. $S_{\min}(\mathcal{N}_1 \otimes \mathcal{N}_2) = S_{\min}(\mathcal{N}_1) + S_{\min}(\mathcal{N}_2)$, over qubit channels.

## Background

For nearly a decade the additivity conjecture asserted that the Holevo capacity is additive for all quantum channels, which would make the classical capacity a single-letter formula. Shor (2004) showed that additivity of $\chi$, of the minimum output entropy and of the entanglement of formation are globally equivalent, and Hastings (2009) disproved the conjecture with random-unitary channels in very large dimension. Whether non-additivity is a high-dimensional phenomenon or already occurs in the smallest non-trivial setting, a single qubit in and out, is the question here.

Qubit channels form a 12-real-parameter family (affine contractions of the Bloch ball: a linear distortion plus a translation). The unital ones (no translation) are fully understood, as are several non-unital families, but there is neither a proof for general non-unital qubit channels nor a counterexample.

The catalog entry `classical-capacity-additivity-threshold` asks a different question: whether minimum-output-entropy additivity can fail for a *pair* of channels with qubit (or small) *output* dimension and arbitrary input dimension. The present entry asks only about qubit-to-qubit channels, and about additivity of $\chi$ for tensor powers of a single channel.

**Related questions.** (i) Strong additivity: $\chi(\mathcal{N} \otimes \mathcal{M}) = \chi(\mathcal{N}) + \chi(\mathcal{M})$ for a qubit channel $\mathcal{N}$ and every finite-dimensional channel $\mathcal{M}$. (ii) Additivity for specific non-unital, non-GADC families, such as tilted affine contractions of the Bloch ball.

## What is known

- **General failure of additivity.** Additivity fails for some channels in high dimension (Hastings 2009); see the catalog entry `classical-capacity-additivity-threshold` for the dimension reductions since then.
- **Equivalence of additivity questions.** Global additivity of $\chi$, of $S_{\min}$ and of the entanglement of formation are equivalent (Shor 2004).
- **Unital qubit channels.** Additivity holds for all unital qubit channels (King 2002).
- **Entanglement-breaking channels.** Additivity holds for all entanglement-breaking channels (Shor 2002).
- **Amplitude-damping channels.** Additivity is stated to hold for all amplitude-damping channels (claim from the curated source, which gives no specific reference). The catalog entry `classical-capacity-additivity-threshold` records Tang–Zhu–Bai–Wang (arXiv:2609.28592, 2026, unrefereed) proving additivity against every finite-dimensional partner for every qubit-to-qubit channel that maps some pure input to a pure output, a class that includes amplitude damping and all qubit channels of Kraus rank at most 2.
- **Generalized amplitude-damping channels (GADC).** Fang (2026, arXiv:2609.14621, preprint pending peer review) proves strong additivity of the classical capacity for every qubit GADC, with any finite-dimensional partner channel, together with the exact single-letter classical capacity and strong-converse exponent.
- **Open gap.** Arbitrary non-unital qubit channels outside the GADC, unital and entanglement-breaking families (general 12-parameter qubit CPTP maps with asymmetric Bloch-ball shifts and rotations) have neither been proved additive nor yielded a counterexample (curated source, 2026).
- **Pitfalls.** Unital qubit channels (King 2002) and GADCs (Fang 2026) are solved; an attack must target genuinely non-unital, non-GADC qubit channels, e.g. tilted affine contractions of the Bloch sphere.

## References

- C. King, "Additivity for unital qubit channels," *J. Math. Phys.*, 2002.
- P. W. Shor, "Equivalence of additivity questions in quantum information theory," *Commun. Math. Phys.*, 2004.
- M. B. Hastings, "Superadditivity of communication capacity using entangled inputs," *Nature Phys.*, 2009.
- K. Fang, "Classical capacity of generalized amplitude-damping channels," arXiv:2609.14621, 2026 (preprint, pending peer review).
