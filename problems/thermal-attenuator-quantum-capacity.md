---
id: thermal-attenuator-quantum-capacity
title: Quantum Capacity of the Bosonic Gaussian Thermal Attenuator Channel
summary: A lossy optical link that also leaks in thermal noise is modelled by the thermal attenuator. Its quantum capacity is known exactly only with no thermal noise. With any thermal noise, both the capacity and the noise level at which it drops to zero are unknown.
status: attempted
category: quantum-info
posed_by: Michael Wolf, David Pérez-García and Geza Giedke; Stefano Pirandola and coauthors
posed_year: 2007
tags: [quantum-information, quantum-capacity, bosonic-channels, gaussian-channels, degradability]
lean_status: pending
---

## Statement

Fix a transmissivity $\eta \in (1/2, 1)$ and a thermal photon number $N_B > 0$. The single-mode
phase-insensitive **thermal attenuator** $\mathcal{E}_{\eta, N_B}$ mixes the input mode $\hat{a}$ with
an environment mode $\hat{e}$, in a thermal state of mean photon number $N_B$, on a beam splitter:
$$\hat{b} = \sqrt{\eta}\,\hat{a} + \sqrt{1 - \eta}\,\hat{e}.$$
Its unassisted quantum capacity is the regularized coherent information
$$Q(\mathcal{E}_{\eta, N_B}) = \lim_{n \to \infty} \frac{1}{n} \sup_{\rho} I_c\bigl(\rho, \mathcal{E}_{\eta, N_B}^{\otimes n}\bigr)$$
(Lloyd–Shor–Devetak), with logarithms in base 2 and no input energy constraint. Let
$g(x) = (x+1)\log_2(x+1) - x\log_2 x$ be the entropy of a thermal state with mean photon number $x$.

**Problem.** Determine $Q(\mathcal{E}_{\eta, N_B})$ for any $\eta \in (1/2, 1)$ and $N_B > 0$, and
determine the zero-capacity boundary
$$N_B^*(\eta) = \inf\{ N_B > 0 : Q(\mathcal{E}_{\eta, N_B}) = 0 \}.$$
An exact formula for $Q$ at a single point with $N_B > 0$, or the exact curve $N_B^*(\eta)$, counts as an
answer.

## Background

The thermal attenuator is the standard model of an optical fibre or free-space link with loss and
background noise, and it is the most important channel of continuous-variable quantum Shannon theory.
Without thermal noise ($N_B = 0$) the channel is degradable for $\eta > 1/2$ and its quantum capacity
has a closed form. Any thermal noise destroys degradability, and no exact value has been found since.
The quantum capacity governs how much entanglement or quantum information can be sent through such a
link without two-way classical assistance.

The catalog entry `gaussian-thermal-amplifier-quantum-capacity` asks the same question for the thermal
amplifier (gain instead of loss), and `quantum-capacity-depolarizing` uses a thermal attenuator as an
emergent channel in recent lower bounds on the depolarizing threshold.

**Related questions.** (i) Determine $Q$ under an input mean-photon-number constraint $\bar{n}$.
(ii) Decide whether $Q(\mathcal{E}_{\eta, N_B}) > 0$ holds strictly beyond the point where the Gaussian
coherent-information bound $Q_{\mathrm{G}}$ vanishes.

## What is known

- **Pure loss.** At $N_B = 0$, $\mathcal{E}_{\eta, 0}$ is degradable for $\eta > 1/2$ and anti-degradable
  for $\eta \le 1/2$, so $Q(\mathcal{E}_{\eta, 0}) = \max\{0, \log_2\frac{\eta}{1-\eta}\}$
  (Wolf–Pérez-García–Giedke 2007).
- **Gaussian lower bound.** For $N_B > 0$ the channel is not degradable. The Gaussian coherent
  information gives $Q \ge Q_{\mathrm{G}} = \max\{0, \log_2\frac{\eta}{1-\eta} - g(N_B)\}$, slightly beaten
  near the threshold by GKP, cat and other non-Gaussian codes (Noh–Albert–Jiang 2019).
- **Upper bounds.** The best upper bounds come from extended or approximate degradability
  (Rosati–Mari–Giovannetti 2018; Sharma–Wilde–Adhikari–Takeoka 2018; Fanizza et al. 2021),
  data-processing decompositions, and the two-way PLOB bound
  $-\log_2\bigl((1-\eta)\eta^{N_B}\bigr) - g(N_B)$ (Pirandola–Laurenza–Ottaviani–Banchi 2017).
- **Open gap.** For every $\eta \in (1/2, 1)$ and $N_B > 0$ a strict gap remains between $Q_{\mathrm{G}}$
  (with its non-Gaussian refinements) and the best upper bounds (Rosati–Mari–Giovannetti 2018;
  Fanizza et al. 2021). Whether $Q > 0$ beyond the zero of $Q_{\mathrm{G}}$, and the exact curve
  $N_B^*(\eta)$, are open.
- **Pitfalls.** The classical capacity of thermal channels is solved through the Gaussian minimum output
  entropy conjecture (Mari–Giovannetti–Holevo 2014), but Gaussian inputs are not globally optimal for the
  quantum capacity near the zero-capacity threshold, so assuming single-letter Gaussian optimality is
  invalid in converse arguments.

## References

- M. M. Wolf, D. Pérez-García, and G. Giedke, "Quantum capacities of bosonic channels," Phys. Rev.
  Lett., 2007.
- A. Mari, V. Giovannetti, and A. S. Holevo, "Quantum state majorization at the output of bosonic
  Gaussian channels," Nat. Commun., 2014.
- S. Pirandola, R. Laurenza, C. Ottaviani, and L. Banchi, "Fundamental limits of repeaterless quantum
  communications," Nat. Commun., 2017.
- M. Rosati, A. Mari, and V. Giovannetti, "Narrow bounds for the quantum capacity of thermal
  attenuators," Nat. Commun., 2018.
- K. Sharma, M. M. Wilde, S. Adhikari, and M. Takeoka, "Bounding the energy-constrained quantum and
  private capacities of phase-insensitive bosonic Gaussian channels," New J. Phys., 2018.
- K. Noh, V. V. Albert, and L. Jiang, "Quantum capacity bounds of Gaussian thermal loss channels and
  achievable rates with GKP codes," IEEE Trans. Inf. Theory, 2019.
- M. Fanizza, F. Kianvash, and V. Giovannetti, "Estimating quantum and private capacities of Gaussian
  channels via degradable extensions," arXiv:2103.09569, 2021.
