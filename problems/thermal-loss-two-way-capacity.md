---
id: thermal-loss-two-way-capacity
title: Two-Way Assisted Quantum and Secret-Key Capacities of the Bosonic Thermal-Loss Channel
summary: With free two-way classical communication, the rate of qubits or secret key over a lossy optical channel is known exactly when the environment is at zero temperature. With thermal noise the threshold for positive rates is known, but the exact rates below it remain open.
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

**Related question.** Determine the same capacities under an input energy constraint $\bar{n}$.

## What is known

- **Pure loss (Pirandola–Laurenza–Ottaviani–Banchi 2017):** $Q_2(\mathcal{E}_{\eta, 0}) =
  K(\mathcal{E}_{\eta, 0}) = -\log_2(1-\eta)$, proved by teleportation simulation and the relative
  entropy of entanglement. Achievability matches the reverse coherent information
  (García-Patrón–Pirandola–Lloyd–Shapiro 2009).
- **Exact threshold.** Mele, Lami and Giovannetti (2025, Theorem 1) show that $0<Q_2\le K$
  whenever $N_B<\eta/(1-\eta)$. At and above this threshold the channel is entanglement
  breaking and both capacities vanish.
- **Lower bounds.** Reverse coherent information gives
  $Q_2\ge\max\{0,-\log_2(1-\eta)-g(N_B)\}$. Barber and Pirandola (arXiv:2609.27792)
  improve earlier two-way lower bounds over a range of parameters by entanglement distillation.
- **Upper bound.** Below the threshold, PLOB gives
  $K\le U=-\log_2((1-\eta)\eta^{N_B})-g(N_B)$.
  Barber and Pirandola (arXiv:2610.26783v2, Theorem 1) obtain $Q_{\rm PPT}=U$ under
  completely PPT-preserving assistance. Data processing through a pure-loss channel followed
  by an amplifier gives $-\log_2(1-\eta/G)\ge U$ for $G=1+(1-\eta)N_B$.
  Whether LOCC achieves $U$ for positive thermal noise below the threshold remains open.
- **Pitfall.** The unassisted capacity $Q(\mathcal{E}_{\eta, N_B})$ vanishes for $\eta \le 1/2$
  even at $N_B = 0$, but the two-way capacities stay positive for arbitrarily small $\eta > 0$ when
  $N_B$ is small enough. Do not conflate the exact pure-loss theorem ($N_B = 0$) with the open
  thermal case ($N_B > 0$).

## References

- R. García-Patrón, S. Pirandola, S. Lloyd, and J. H. Shapiro, "Reverse coherent information,"
  Phys. Rev. Lett., 2009.
- S. Pirandola, R. Laurenza, C. Ottaviani, and L. Banchi, "Fundamental limits of repeaterless
  quantum communications," Nat. Commun., 2017.
- F. A. Mele, L. Lami, and V. Giovannetti, [Maximum tolerable excess noise in continuous-variable quantum key distribution and improved lower bound on two-way capacities](https://arxiv.org/abs/2303.12867), Nat. Photon., 2025.
- M. Barber and S. Pirandola, [Improved lower bound for the two-way-assisted quantum capacity of the bosonic thermal-loss channel](https://arxiv.org/abs/2609.27792v2), 2026.
- M. Barber and S. Pirandola, [PPT-assisted capacities of bosonic Gaussian channels](https://arxiv.org/abs/2610.26783v2), 2026.
