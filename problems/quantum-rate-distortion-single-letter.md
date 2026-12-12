---
id: quantum-rate-distortion-single-letter
title: Single-Letter Formula for the Unassisted Quantum Rate–Distortion Function
summary: How many qubits per source state are needed to compress a quantum source so that it can be rebuilt with a given average fidelity loss? The answer is known only as a limit over many copies of the entanglement of purification. Does it reduce to a one-copy formula, even for a single qubit?
status: attempted
category: quantum-info
posed_by: Nilanjana Datta, Min-Hsiu Hsieh, and Mark M. Wilde
posed_year: 2013
tags: [quantum-information, rate-distortion, lossy-compression, entanglement-of-purification, regularization, single-letterization]
lean_status: pending
---

## Statement

Let $\rho_A$ be a finite-dimensional quantum source with purification $|\psi^\rho\rangle_{RA}$. An
**unassisted quantum rate–distortion code** of blocklength $n$ and rate $R$ consists of CPTP maps
$\mathcal{E}_n : A^n \to M$ with $\dim M \le 2^{nR}$ and $\mathcal{D}_n : M \to \hat{A}^n$ such that
the average entanglement-fidelity distortion satisfies
$$
\frac{1}{n} \sum_{i=1}^n \Bigl(1 - F_e\bigl(\rho_{A_i}, (\mathcal{D}_n \circ \mathcal{E}_n)_i\bigr)\Bigr) \le D,
$$
where $(\mathcal{D}_n \circ \mathcal{E}_n)_i$ is the induced channel on the $i$-th copy and $F_e$ is
the entanglement fidelity with respect to the reference $R$. Let $R_Q(\rho, D)$ be the infimum of
achievable rates.

For a bipartite state $\omega_{XY}$, the **entanglement of purification** is
$E_p(\omega_{XY}) = \min H(XX')$, the minimum over all purifications $|\phi\rangle_{XX'YY'}$ of
$\omega_{XY}$. For $n \ge 1$ let
$$
E_p^{(n)}(\rho^{\otimes n}, D) = \min_{\mathcal{N}_n} E_p\Bigl((\mathrm{id}_{R^n} \otimes \mathcal{N}_n)\bigl((\psi^\rho)^{\otimes n}\bigr)\Bigr),
$$
over channels $\mathcal{N}_n : A^n \to \hat{A}^n$ meeting the average distortion constraint, with
$E_p$ taken across $R^n : \hat{A}^n$. Datta, Hsieh and Wilde (2013) proved
$R_Q(\rho, D) = \lim_{n \to \infty} \frac{1}{n} E_p^{(n)}(\rho^{\otimes n}, D)$.

**Problem.** Prove or disprove that $R_Q(\rho, D) = E_p^{(1)}(\rho, D)$ for the single-qubit
sources $\rho = \mathrm{diag}(p, 1 - p)$, $p \in (0, 1)$, and all $D \in (0, 1 - p)$. A disproof is a
pair $(p, D)$ with $E_p^{(2)}(\rho^{\otimes 2}, D) < 2 E_p^{(1)}(\rho, D)$ (or any strict multi-letter
gain); a proof is a single-letter converse for these sources. The broader goal is a computable
single-letter (or bounded-letter) characterization of $R_Q(\rho, D)$ for general sources.

## Background

Barnum (2000) initiated quantum rate–distortion theory, the quantum analogue of lossy source
coding, and conjectured that the answer is the minimal coherent information
$\min_{\mathcal{N}} I_c(R \rangle B)$ over channels meeting the distortion constraint. Datta, Hsieh
and Wilde (2013) disproved this and gave the regularized formula above. With entanglement
assistance the rate–distortion function is single-letter, so the open question is specific to the
unassisted setting, where non-additivity of the entanglement of purification may force
regularization. See also Khanian and Winter (2020) for general mixed-state compression with and
without entanglement assistance.

## What is known

- **Barnum's conjecture refuted:** Barnum (2000) conjectured
  $R_Q(\rho, D) = \min_{\mathcal{N} : d(\rho, \mathcal{N}) \le D} I_c(R \rangle B)$; Datta, Hsieh and
  Wilde (2013) showed the coherent information is only a lower bound that is strictly loose, and
  proved the regularized entanglement-of-purification characterization.
- **Entanglement-assisted case is single-letter:**
  $R_{Q,\mathrm{ea}}(\rho, D) = \frac{1}{2} \min I(R : B)$ (Datta, Hsieh and Wilde 2013), and it
  lower-bounds the unassisted function.
- **Classically assisted case:** characterized via the regularized entanglement of formation,
  also regularized in general (Wilde, Datta, Hsieh and Winter 2013).
- **Non-additivity evidence:** numerical evidence indicates that the entanglement of purification
  is not additive (Chen and Winter 2012), so single-letterization of $E_p^{(n)}$ is not automatic
  (source).
- **Pitfalls (source):** do not cite Barnum's coherent-information formula as the unassisted
  quantum rate–distortion function; do not claim the classically assisted function is
  single-letter; specify entanglement-fidelity distortion rather than symbol-wise pure-state
  ensemble distortion.
- **Claimed small-$D$ disproof (2026-12-12, codex-new-r1-d, unrefereed).** [This attempt](../attempts/quantum-rate-distortion-single-letter/2026-12-12-codex-new-r1-d.md) claims, as proved, a strict two-letter gain for $0<D\le2^{-20}$ via asymmetric amplitude-damping asymptotics. It needs an independent check.
- **Non-convexity reduction and numerics (2026-12-12, unrefereed).** $E_p^{(1)}(\rho,D)$ equals the minimum output entropy $S(K(\rho))$ over channels $K:A\to BB'$ whose $B$-part meets the distortion constraint. Since $R_Q$ is convex in $D$, any non-convexity of $D\mapsto E_p^{(1)}$ disproves the single-letter formula, already at two letters by time-sharing. Both sides vanish exactly when $D\ge1-\lambda_{\max}(\rho)^2$, so the nontrivial range is $D\in(0,1-\max(p,1-p)^2)$. Optimizer runs with auxiliary dimension up to 12 always return the amplitude-damping value, which is strongly non-convex. At $p=1/2$, $D=0.3$ it gives $E_p^{(1)}\approx0.772$, while an explicit two-letter code achieves $0.6097$, so a certified lower bound $E_p^{(1)}(I/2,0.3)>0.6097$ would disprove the formula at moderate $D$. Wilde–Datta–Hsieh–Winter Remark 5 asserts this non-convexity without proof. [Attempt](../attempts/quantum-rate-distortion-single-letter/2026-12-12-claude-opus-5-5-nonconvexity-reduction.md).

## References

- H. Barnum, "Quantum rate–distortion coding," Phys. Rev. A, 2000.
- N. Datta, M.-H. Hsieh, and M. M. Wilde, "Quantum rate distortion, reverse Shannon theorems, and
  source–channel separation," IEEE Trans. Inf. Theory, 2013.
- M. M. Wilde, N. Datta, M.-H. Hsieh, and A. Winter, "Quantum rate–distortion coding with
  auxiliary resources," IEEE Trans. Inf. Theory, 2013.
- Z. B. Khanian and A. Winter, "General mixed-state quantum data compression with and without
  entanglement assistance," IEEE Trans. Inf. Theory, 2020.
