---
id: gaussian-thermal-amplifier-quantum-capacity
title: Quantum Capacity of the Bosonic Gaussian Thermal Amplifier Channel
summary: A phase-insensitive optical amplifier with gain G adds noise from a thermal environment. Its quantum capacity is known exactly only when the environment is at zero temperature. With any thermal noise, both the capacity and the noise level at which it vanishes are unknown.
status: attempted
category: quantum-info
posed_by: Filippo Caruso and Vittorio Giovannetti; Michael Wolf, David Pérez-García, and Geza Giedke
posed_year: 2007
tags: [quantum-information, quantum-capacity, bosonic-channels, gaussian-channels, degradability]
lean_status: pending
---

## Statement

Fix a gain $G > 1$ and a thermal photon number $N_B > 0$. The single-mode phase-insensitive
**thermal amplifier** $\mathcal{A}_{G, N_B}$ acts on a bosonic mode $\hat{a}$ by two-mode squeezing
with an environment mode $\hat{e}$ in a thermal state of mean photon number $N_B$:
$$\hat{b} = \sqrt{G}\,\hat{a} + \sqrt{G - 1}\,\hat{e}^\dagger .$$
Its (unassisted) quantum capacity is the regularized coherent information
$$Q(\mathcal{A}_{G, N_B}) = \lim_{n \to \infty} \frac{1}{n} \sup_{\rho} I_c\bigl(\rho, \mathcal{A}_{G, N_B}^{\otimes n}\bigr)$$
(Lloyd–Shor–Devetak), with logarithms in base 2. Let $g(x) = (x+1)\log_2(x+1) - x\log_2 x$ be
the entropy of a thermal state with mean photon number $x$.

**Determine $Q(\mathcal{A}_{G, N_B})$ for any $G > 1$, $N_B > 0$, and determine the zero-capacity
boundary**
$$N_B^*(G) = \inf\{ N_B > 0 : Q(\mathcal{A}_{G, N_B}) = 0 \}.$$
An exact formula for $Q$ at a single point with $N_B > 0$, or the exact curve $N_B^*(G)$, counts as
an answer.

## Background

Phase-insensitive Gaussian channels (thermal attenuators, thermal amplifiers and additive
classical noise) model optical fibres, free-space links and linear amplifiers, and they are the
canonical channels of continuous-variable quantum Shannon theory. For the quantum-limited
amplifier ($N_B = 0$) the channel is degradable and its quantum capacity has a closed form. Any
thermal noise destroys degradability, and since then no exact value has been found.

The thermal attenuator poses the same question for loss rather than gain and is a separate item
of the source list. The thermal amplifier differs: it never becomes anti-degradable at
$N_B = 0$, so its capacity is positive for every gain, and the threshold $N_B^*(G)$ is set purely
by the competition between gain and thermal noise.

## What is known

- **Quantum-limited amplifier (Caruso–Giovannetti 2006; Wolf–Pérez-García–Giedke 2007):**
  $\mathcal{A}_{G, 0}$ is degradable and $Q(\mathcal{A}_{G, 0}) = \log_2 \frac{G}{G-1}$, which is
  strictly positive for every $G > 1$.
- **Non-degradability:** for every $N_B > 0$, $\mathcal{A}_{G, N_B}$ is not degradable (source list).
- **Lower bound (Gaussian coherent information):**
  $Q(\mathcal{A}_{G, N_B}) \ge \max\{0,\ \log_2 \frac{G}{G-1} - g(N_B)\}$ (source list), with
  non-Gaussian and GKP-code improvements near the positivity threshold (Noh–Albert–Jiang 2019).
- **Upper bounds:** from extended or approximate degradability, from data-processing
  decompositions $\mathcal{A}_{G, N_B} = \mathcal{A}_{G', 0} \circ \mathcal{E}_{\eta, 0}$ into a
  pure-loss channel followed by a quantum-limited amplifier, and from PLOB / Rains-type
  bounds (Pirandola–Laurenza–Ottaviani–Banchi 2017; Noh–Albert–Jiang 2019;
  Fanizza–Kianvash–Giovannetti 2021).
- **Gap:** for every $G > 1$, $N_B > 0$ a strict gap remains between the best lower and upper
  bounds, and the threshold $N_B^*(G)$ is unknown.
- **Pitfall.** The pure-loss attenuator is anti-degradable (zero capacity) for transmissivity
  $\eta \le 1/2$, but the pure amplifier has $Q = \log_2(G/(G-1)) > 0$ for all $G > 1$. For
  $N_B > 0$, non-Gaussian inputs can beat the Gaussian coherent information near the positivity
  threshold, so Gaussian optimization alone does not settle $N_B^*(G)$.

## References

- F. Caruso and V. Giovannetti, "Degradability of bosonic Gaussian channels," Phys. Rev. A, 2006.
- S. Pirandola, R. Laurenza, C. Ottaviani, and L. Banchi, "Fundamental limits of repeaterless
  quantum communications," Nat. Commun., 2017.
- K. Noh, V. V. Albert, and L. Jiang, "Quantum capacity bounds of Gaussian thermal loss channels
  and achievable rates with Gottesman–Kitaev–Preskill codes," IEEE Trans. Inf. Theory, 2019.
- M. Fanizza, F. Kianvash, and V. Giovannetti, "Estimating quantum and private capacities of
  Gaussian channels via degradable extensions," arXiv:2103.09569, 2021.
