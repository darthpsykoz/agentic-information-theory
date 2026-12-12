---
id: compound-miso-bc-finite-state
title: Capacity Region and Degrees of Freedom of the Finite-State Compound MISO Broadcast Channel
summary: A multi-antenna transmitter serves two users without knowing which of finitely many channel states each user sees, so its rates must work for every combination. Interference alignment gives 4/3 degrees of freedom for any finite number of states, but the exact finite-SNR capacity region is unknown even for two states per user.
status: open
category: network-info-theory
posed_by: Hanan Weingarten, Shlomo Shamai, and Gerhard Kramer
posed_year: 2007
tags: [network-information-theory, broadcast-channel, compound-channel, mimo, degrees-of-freedom, interference-alignment]
lean_status: pending
---

## Statement

An $M$-antenna transmitter sends independent messages $M_1, M_2$ to two single-antenna receivers.
Receiver $k \in \{1, 2\}$ observes
$$Y_{k,i} = h_k^{\mathsf T} X_i + Z_{k,i},$$
where $X_i \in \mathbb{R}^M$ (or $\mathbb{C}^M$) satisfies $\frac1n \sum_{i=1}^n \mathbb{E}\|X_i\|^2 \le P$,
the noises $Z_{k,i}$ are i.i.d. $\mathcal{N}(0,1)$, and the channel vector $h_k$ is fixed for the whole
block but is one of finitely many values in a known set $\mathcal{S}_k$, $|\mathcal{S}_k| = J_k$. The
transmitter does not know $(h_1, h_2)$ (no CSIT); receiver $k$ knows $h_k$ (perfect CSIR). A rate
pair $(R_1, R_2)$ is achievable if a single code drives the average error probability to $0$
simultaneously for every $(h_1, h_2) \in \mathcal{S}_1 \times \mathcal{S}_2$. Let
$\mathcal{C}(P; \mathcal{S}_1, \mathcal{S}_2)$ be the closure of the achievable rate pairs.

**Problem.** Determine $\mathcal{C}(P; \mathcal{S}_1, \mathcal{S}_2)$ exactly. The central target is
the smallest open case: $M = 2$, $J_1 = J_2 = 2$, generic channel vectors, and finite $P$. An answer is
an exact single-letter (computable) description of the region there, or failing that a constant-gap
characterization whose gap does not depend on $J_1, J_2$.

## Background

The compound broadcast channel models a transmitter that knows only a finite list of possible channel
realizations for each user. Weingarten, Shamai and Kramer (2007) posed the compound MISO broadcast
problem. For $M = 2$ and $J_1 = J_2 = J \ge 2$ generic states they proved the outer bound
$\mathrm{DoF} \le 4/3$ and conjectured that the DoF collapses to $1$ for large $J$. This conjecture
was disproved by interference alignment, which shows that $4/3$ is achievable for every finite $J$.
The finite-state model therefore behaves very differently from the model with continuous
(finite-precision) channel uncertainty, where the DoF does collapse.

See also the catalog entries `broadcast-channel` and `wiretap-channel-compound-secrecy`.

**Related questions.** (i) The exact DoF region for $K \ge 3$ receivers with general $M$ and
arbitrary finite state counts $(J_1, \dots, J_K)$, for example $M = 2$, $K = 3$. (ii) The exact DoF
region of the general compound MIMO broadcast channel with antenna numbers $(M, N_1, N_2)$.

## What is known

- **Problem and DoF outer bound (Weingarten–Shamai–Kramer 2007).** For $M = 2$ and
  $J_1 = J_2 = J \ge 2$ generic states, $\mathrm{DoF} \le 4/3$; they conjectured $\mathrm{DoF} = 1$
  for large $J$.
- **Collapse conjecture disproved (Gou–Jafar–Wang 2011; Maddah-Ali 2010).** $\mathrm{DoF} = 4/3$ is
  achievable for every finite $J$ by real / asymptotic interference alignment.
- **Finite-precision CSIT (Davoodi–Jafar 2016).** With uncountable (finite-precision) channel
  uncertainty, the DoF collapses to $1$, as shown via Aligned Image Sets; this settled the
  Lapidoth–Shamai–Wigger conjecture.
- **Degraded case.** Degraded compound MIMO broadcast channels are solved via channel enhancement
  (as stated in the source survey).
- **Open gap.** For $K \ge 3$ receivers with general $M$ and finite $(J_1, \dots, J_K)$ (e.g.,
  $M = 2$, $K = 3$, or general MIMO $(M, N_1, N_2)$), the exact DoF region is open. Even for
  $M = 2$, $K = 2$, $J_1 = J_2 = 2$, the finite-SNR exact capacity region, and even a
  $J$-independent constant-gap characterization, is open.
- **Pitfalls.** Do not confuse the finite-state compound MISO BC ($\mathrm{DoF} = 4/3$ for all
  finite $J$; Gou–Jafar–Wang 2011) with continuous / finite-precision CSIT ($\mathrm{DoF} = 1$;
  Davoodi–Jafar 2016).

## References

- H. Weingarten, S. Shamai, and G. Kramer, "On the compound MIMO broadcast channel," Information
  Theory and Applications Workshop (ITA), 2007.
- T. Gou, S. A. Jafar, and C. Wang, "On the degrees of freedom of finite state compound wireless
  networks," IEEE Trans. Inf. Theory, 2011.
- A. G. Davoodi and S. A. Jafar, "Aligned image sets under channel uncertainty: Settling conjectures
  on the collapse of degrees of freedom under finite precision CSIT," IEEE Trans. Inf. Theory, 2016.
