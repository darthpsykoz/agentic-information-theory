---
id: thermal-loss-two-way-capacity
title: Two-Way Assisted Quantum and Secret-Key Capacities of the Bosonic Thermal-Loss Channel
summary: With free two-way classical communication, the rate of qubits or secret key over a lossy optical channel is known exactly when the environment is at zero temperature. With thermal noise the exact rates are unknown, and so is the noise level at which secret key stops being possible.
status: attempted
category: quantum-info
posed_by: Stefano Pirandola, Riccardo Laurenza, Carlo Ottaviani, and Leonardo Banchi
posed_year: 2017
tags: [quantum-information, two-way-capacity, secret-key-capacity, bosonic-channels, qkd]
lean_status: pending
---

## Statement

Fix a transmissivity $\eta \in (0, 1)$ and a thermal photon number $N_B > 0$. The single-mode
**thermal-loss channel** $\mathcal{E}_{\eta, N_B}$ mixes the input mode $\hat{a}$ with an
environment mode $\hat{e}$ in a thermal state of mean photon number $N_B$ on a beam splitter:
$$\hat{b} = \sqrt{\eta}\,\hat{a} + \sqrt{1 - \eta}\,\hat{e} .$$
Let $Q_2(\mathcal{E})$ be the **two-way assisted quantum capacity** (the maximal rate of
entanglement or qubits over adaptive protocols in which each channel use may be interleaved with
unlimited local operations and two-way classical communication, LOCC) and $K(\mathcal{E})$ the
corresponding **secret-key capacity**, both without an input energy constraint, in bits per
channel use. Let $g(x) = (x+1)\log_2(x+1) - x\log_2 x$.

**Determine $K(\mathcal{E}_{\eta, N_B})$ and $Q_2(\mathcal{E}_{\eta, N_B})$ in the
non-trivial regime $\eta \in (0,1)$, $0 < N_B < \eta/(1-\eta)$.** An exact value at a
single such point counts as an answer, as does deciding whether $Q_2(\mathcal{E}_{\eta, N_B}) =
K(\mathcal{E}_{\eta, N_B})$ there.

## Background

Two-way assisted capacities set the ultimate rate of point-to-point quantum key distribution and
entanglement distribution over optical links: no repeaterless protocol can beat them. For the
pure-loss channel the PLOB bound gives an exact closed form, $-\log_2(1-\eta)$, which became the
standard benchmark for quantum repeaters. Real channels are thermal, however, and for any
$N_B > 0$ the matching argument breaks down. This is distinct from the unassisted quantum
capacity of the same channel, which is a separate item of the source list.

**Related questions.** (a) The same capacities under an input energy constraint $\bar{n}$.
(b) The exact zero-capacity curve $N_B^{(2)}(\eta)$ where $K$ vanishes, and in particular whether
$K > 0$ all the way up to the entanglement-breaking boundary $N_B = \eta/(1-\eta)$.

## What is known

- **Pure loss (Pirandola–Laurenza–Ottaviani–Banchi 2017):** $Q_2(\mathcal{E}_{\eta, 0}) =
  K(\mathcal{E}_{\eta, 0}) = -\log_2(1-\eta)$, proved by teleportation simulation and the relative
  entropy of entanglement. Achievability matches the reverse coherent information
  (García-Patrón–Pirandola–Lloyd–Shapiro 2009).
- **Entanglement-breaking region:** for $N_B \ge \eta/(1-\eta)$ the channel is entanglement
  breaking and $Q_2 = K = 0$ (source list).
- **Lower bound (reverse coherent information; García-Patrón et al. 2009):**
  $Q_2(\mathcal{E}_{\eta, N_B}) \ge \max\{0,\ -\log_2(1-\eta) - g(N_B)\}$, slightly beaten near the
  threshold by non-Gaussian and two-way distillation protocols (source list).
- **Upper bound (PLOB 2017):** $K(\mathcal{E}_{\eta, N_B}) \le -\log_2\bigl((1-\eta)\eta^{N_B}\bigr) - g(N_B)$
  for $N_B < \eta/(1-\eta)$, tightened in some regimes via thermal-state decompositions
  and data-processing bounds (Wilde–Tomamichel–Berta 2017; Noh–Pirandola–Jiang 2020). Two-way
  bounds for qubit channels appear in 2026 preprints by Pirandola (arXiv:2611.29650,
  arXiv:2612.01368).
- **Gap:** for every $0 < N_B < \eta/(1-\eta)$ the lower and upper bounds differ by up to
  $N_B \log_2(1/\eta)$ bits; the exact curve where $K$ vanishes is open.
- **Pitfall.** The unassisted capacity $Q(\mathcal{E}_{\eta, N_B})$ vanishes for $\eta \le 1/2$
  even at $N_B = 0$, but the two-way capacities stay positive for arbitrarily small $\eta > 0$ when
  $N_B$ is small enough. Do not conflate the exact pure-loss theorem ($N_B = 0$) with the open
  thermal case ($N_B > 0$).

## References

- R. García-Patrón, S. Pirandola, S. Lloyd, and J. H. Shapiro, "Reverse coherent information,"
  Phys. Rev. Lett., 2009.
- S. Pirandola, R. Laurenza, C. Ottaviani, and L. Banchi, "Fundamental limits of repeaterless
  quantum communications," Nat. Commun., 2017.
- M. M. Wilde, M. Tomamichel, and M. Berta, "Converse bounds for private communication over
  quantum channels," IEEE Trans. Inf. Theory, 2017.
- K. Noh, S. Pirandola, and L. Jiang, "Enhanced energy-constrained quantum communication over
  bosonic Gaussian channels," Nat. Commun., 2020.
