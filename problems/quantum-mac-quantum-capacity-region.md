---
id: quantum-mac-quantum-capacity-region
title: Quantum Capacity Region of the Quantum Multiple-Access Channel
summary: Two senders send quantum information through a shared quantum channel to one receiver. Which pairs of rates are achievable? The answer is known only as a limit over ever more channel uses, which cannot be computed. A computable formula, or tight outer bounds, are open, as is the quantum interference channel.
status: attempted
category: quantum-info
posed_by: Jon Yard, Patrick Hayden, and Igor Devetak
posed_year: 2008
tags: [quantum-information, quantum-capacity, multiple-access-channel, interference-channel, regularization, coherent-information]
lean_status: pending
---

## Statement

A **two-sender quantum multiple-access channel** (QMAC) is a quantum channel (CPTP map)
$\mathcal{N} : \mathcal{L}(\mathcal{H}_{A_1} \otimes \mathcal{H}_{A_2}) \to \mathcal{L}(\mathcal{H}_B)$
on finite-dimensional systems, used memorylessly. Sender $i$ wants to transmit quantum
information at rate $Q_i$ qubits per channel use (entanglement transmission with a reference
system $R_i$, vanishing error) to the single receiver $B$; the senders do not cooperate. Let
$\mathcal{C}_Q(\mathcal{N}) \subseteq \mathbb{R}_{\ge 0}^2$ be the closure of the set of achievable
rate pairs.

For product input states $\phi_{R_1 A_1} \otimes \phi_{R_2 A_2}$ and
$\sigma = (\mathrm{id}_{R_1 R_2} \otimes \mathcal{N})(\phi_{R_1 A_1} \otimes \phi_{R_2 A_2})$,
let $\mathcal{Q}^{(1)}(\mathcal{N})$ be the closed convex hull of the union over such inputs of the
rate pairs with
$$
Q_1 \le I(R_1 \rangle B R_2)_\sigma, \qquad Q_2 \le I(R_2 \rangle B R_1)_\sigma, \qquad
Q_1 + Q_2 \le I(R_1 R_2 \rangle B)_\sigma ,
$$
where $I(X \rangle Y) = H(Y) - H(XY)$ is the coherent information. Yard, Hayden and Devetak (2008)
proved the regularized characterization
$$
\mathcal{C}_Q(\mathcal{N}) = \overline{\bigcup_{k \ge 1} \tfrac{1}{k}\, \mathcal{Q}^{(1)}(\mathcal{N}^{\otimes k})}.
$$

**Problem.** Give a computable characterization of $\mathcal{C}_Q(\mathcal{N})$: a description
from which, for every QMAC $\mathcal{N}$ and every $\varepsilon > 0$, the region can be computed to
accuracy $\varepsilon$ in finite time; or, failing that, a single-letter (or bounded-letter)
formula valid for an explicit nontrivial class of QMACs that are not reducible to single-user
channels, together with matching computable outer bounds.

## Background

For classical messages over a quantum MAC, Winter (2001) proved a single-letter capacity region
that matches the classical Ahlswede–Liao region, and the entanglement-assisted QMAC was
single-letterized by Hsieh, Devetak and Winter (2008). For quantum messages only the regularized
formula above is known. This is the multi-user counterpart of the single-user problem in the
catalog entry `quantum-capacity-single-letter`; the related broadcast problem is
`quantum-broadcast-capacity`.

Since a QMAC may ignore one of its inputs, every single-user channel is a degenerate QMAC, so
the superadditivity of coherent information for single-user channels (DiVincenzo, Shor and
Smolin 1998) already shows that $\mathcal{Q}^{(1)}(\mathcal{N})$ can be strictly smaller than
$\mathcal{C}_Q(\mathcal{N})$. The question is therefore about computability and genuinely
two-user structure, not about whether regularization is ever needed.

**Related questions (from the source).**
(i) For the QMAC, derive tight computable outer bounds (for example Rains- or PPT-type
multi-user bounds), and decide whether entanglement across the two senders' multiple channel
uses gives strict superadditivity for non-degradable two-qubit QMACs that are not reducible to a
single-user channel.
(ii) For the **quantum interference channel** $\mathcal{N} : A_1 A_2 \to B_1 B_2$ with two
senders and two separate receivers, characterize the capacity region for classical messages and
for quantum messages; for quantum messages even a clean quantum analogue of the Han–Kobayashi
region (splitting coherent information into common and private quantum parts) lacks a general
single-letter characterization or tight outer bound.

## What is known

- **Classical messages over a QMAC:** single-letter capacity region matching the classical
  Ahlswede–Liao region (Winter 2001).
- **Quantum messages over a QMAC:** the regularized characterization stated above (Yard, Hayden
  and Devetak 2008).
- **Entanglement-assisted QMAC:** single-letter capacity region (Hsieh, Devetak and Winter 2008).
- **Classical messages over the quantum interference channel:** Fawzi, Hayden, Savov, Sen and
  Wilde (2012) proved achievability of the Han–Kobayashi region conditionally on a
  simultaneous-decoding conjecture, which Sen (2012) resolved for two senders with a
  non-commutative union bound (later extended to three or more senders via tilted-operator and
  sequential decoding). Matching outer bounds remain open even for classical Gaussian and
  discrete memoryless interference channels (see `gaussian-interference-channel`,
  `dm-interference-channel-capacity`).
- **Superadditivity is unavoidable in general:** coherent information of single-user channels is
  superadditive (DiVincenzo, Shor and Smolin 1998), and single-user channels embed as degenerate
  QMACs, so the one-letter region is not the capacity region in general.
- **Pitfall (source):** unlike the classical MAC, quantum simultaneous decoding meets
  non-commuting typical projectors. It needs Sen's non-commutative union bound or
  convex-split/position-based decoding, which does not automatically extend to quantum message
  splitting because of no-cloning.
- **Degradable sum rate (Chou 2022).** Chou (arXiv:2201.11899, IEEE T-IT 2022) gives a single-letter *sum rate* for degradable QMACs (private classical and quantum); individual rates are not addressed. Yard–Hayden–Devetak §9 already gives sum-rate additivity for degradable channels.
- **Locally symmetric degradable QMACs (2026-12-12, codex-new-r1-a, unrefereed).** The full single-letter region holds for degradable QMACs with local symmetries (including arbitrary joint leakage from a product basis), though one degradable example needs unbounded block length for an exact intercept; a nondegradable two-qubit family has a strict simultaneous-rate gain over every finite cutoff, conditional on a prior single-user estimate. [Attempt](../attempts/quantum-mac-quantum-capacity-region/2026-12-12-codex-new-r1-a.md).
- **One-sided product inputs (2026-12-12, unrefereed).** For every degradable QMAC, if either sender's $n$-use input is a product state, the three Yard–Hayden–Devetak bounds at length $n$ are at most the sums of one-use bounds, so the computable region $\mathcal R^*$ (pentagons over the convex hull of one-use triples) is reached without the local symmetry above; any capacity beyond $\mathcal R^*$ needs both senders to entangle across uses. A two-use search over four degradable families found no gap, and it is conjectured that every degradable QMAC region equals $\mathcal R^*$. The best length-$n$ intercept is not monotone in $n$. [Attempt](../attempts/quantum-mac-quantum-capacity-region/2026-12-12-claude-opus-5-5-one-sided-product-degradable.md).

## References

- A. Winter, "The capacity of the quantum multiple-access channel," IEEE Trans. Inf. Theory, 2001.
- M.-H. Hsieh, I. Devetak, and A. Winter, "Entanglement-assisted capacity of quantum
  multiple-access channels," IEEE Trans. Inf. Theory, 2008.
- J. Yard, P. Hayden, and I. Devetak, "Capacity theorems for quantum multiple-access channels:
  Classical–quantum and quantum–quantum capacity regions," IEEE Trans. Inf. Theory, 2008.
- O. Fawzi, P. Hayden, I. Savov, P. Sen, and M. M. Wilde, "Classical communication over a quantum
  interference channel," IEEE Trans. Inf. Theory, 2012.
- P. Sen, "Achieving the Han–Kobayashi inner bound for the quantum interference channel," IEEE
  ISIT, 2012.
- D. P. DiVincenzo, P. W. Shor, and J. A. Smolin, "Quantum-channel capacity of very noisy
  channels," Phys. Rev. A, 1998.
