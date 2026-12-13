---
id: witsenhausen-counterexample
title: Optimal Cost in Witsenhausen's Counterexample
summary: Two controllers act in sequence on a Gaussian state; the second sees it only through noise, so the first can help by signalling through its action. Nonlinear policies beat linear ones, but the optimal cost and policy are unknown (at the standard benchmark (0.2, 5), the best known cost lies between a certified lower bound of 0.151612 and upper bounds around 0.166897).
status: attempted
category: statistical-info-theory
posed_by: Hans S. Witsenhausen
posed_year: 1968
tags: [statistical-info-theory, decentralized-control, mmse, implicit-communication, witsenhausen]
lean_status: pending
---

## Statement

Let $X_0 \sim \mathcal{N}(0, \sigma^2)$ and $Z \sim \mathcal{N}(0, 1)$ be independent, and fix a
cost parameter $k > 0$. Controller 1 observes $X_0$ and applies $U_1 = \gamma_1(X_0)$, giving the
state $X_1 = X_0 + U_1$. Controller 2 observes $Y = X_1 + Z$ and applies $U_2 = \gamma_2(Y)$. The
cost of a pair of measurable policies is
$$J(\gamma_1, \gamma_2) = \mathbb{E}\bigl[k^2 U_1^2 + (X_1 - U_2)^2\bigr],$$
and the optimal cost is $J^*(k, \sigma) = \inf_{\gamma_1, \gamma_2} J(\gamma_1, \gamma_2)$.
Since the optimal second stage is $\gamma_2(y) = \mathbb{E}[X_1 \mid Y = y]$, equivalently
$$J^*(k, \sigma) = \inf_{\gamma_1}\Bigl( k^2\, \mathbb{E}\bigl[(X_1 - X_0)^2\bigr] + \mathrm{mmse}(X_1 \mid X_1 + Z) \Bigr),
\qquad X_1 = \gamma_1(X_0).$$

**Problem.** Determine $J^*(k, \sigma)$ and the structure of an optimal first-stage policy
$\gamma_1^*$. An answer is an exact value of $J^*(k, \sigma)$ together with an optimal policy at
any parameter pair where affine policies are not optimal, in particular at the canonical benchmark
$(k, \sigma) = (0.2, 5)$, or an exact description of $\gamma_1^*$ from which $J^*$ follows.

## Background

Witsenhausen (1968) built this two-stage linear–quadratic–Gaussian (LQG) problem to show that
linear policies, optimal in classical LQG control, can be strictly suboptimal once the
information structure is non-classical: controller 2 does not know what controller 1 knew. The
first controller can shape the state $X_1$ so that it is easier to estimate through the noise,
paying control cost $k^2 U_1^2$ to send an implicit message. The problem is the founding example
of decentralized control and of "control as communication."

Information theory supplies both the best lower bounds and much of the intuition. Viewing
$\gamma_1$ as an encoder and the second stage as an estimator over an additive Gaussian noise
channel links the problem to dirty-paper coding, joint source–channel coding and assisted
interference suppression. Despite this, the scalar problem is unsolved at every parameter pair
where nonlinear policies win.

**Related questions.** (i) Prove or disprove that an optimal $\gamma_1^*$ is piecewise monotone,
or quantized with finitely many jumps. (ii) Improve the certified lower bound $J^*(0.2, 5) \ge 0.151612$.
(iii) Solve the scalar problem exactly in any non-trivial regime of $(k, \sigma)$.

## What is known

- **Existence and non-linearity (Witsenhausen 1968).** Optimal policies exist, and a simple
  two-level sign quantizer strictly beats the best affine policy. At the canonical benchmark
  $(k, \sigma) = (0.2, 5)$ the best affine cost is $J_{\mathrm{aff}} \approx 0.96$.
- **Upper bounds at $(0.2, 5)$.** Multi-step and sloped quantizer policies found by numerical
  search improved on the early results of Baglietto–Parisini–Zoppoli (2001), Lee–Lau–Ho (2001)
  and Karlsson–Gattami–Oechtering–Skoglund (2011). [Tseng–Tang (CDC 2017, Table I)](https://people.ece.cornell.edu/atang/pub/17/CDC17.pdf)
  report numerical costs of $0.16692291$ for Mehmetoglu–Akyol–Rose (ISIT 2014) and $0.166897$
  for their own policy.
- **Lower bounds.** Grover, Wagner and Sahai (2010–2013) proved the first non-trivial
  information-theoretic lower bounds and constant-factor approximations over all $(k, \sigma)$, first for the
  vector (high-dimensional) problem and then in finite dimensions (Grover–Park–Sahai 2013).
  An [independent interval calculation](../attempts/witsenhausen-counterexample/2026-12-13-claude-opus-5-5-referee-cluster-chain.md)
  certifies $J^*(0.2, 5) \ge 37903/250000 = 0.151612$.
- **Open gap.** The numerical cost $0.166897$ is about $10\%$ above the certified lower bound.
  The exact optimum and optimal policy remain unknown.
- **Reformulations.** Mitter–Sahai (1999) analyzed the problem from the information and control
  viewpoint; Wu–Verdú (2011) reformulated it as an optimization over probability distributions via
  optimal transport.
- **Pitfalls.** Optimizing within piecewise-constant or affine classes yields upper bounds only,
  not global optimality. The map $X_1 \mapsto \mathrm{mmse}(X_1 \mid X_1 + Z)$ is non-convex, so
  first-order person-by-person stationarity (Euler–Lagrange) conditions have many suboptimal local
  solutions.

## References

- H. S. Witsenhausen, "A counterexample in stochastic optimum control," SIAM J. Control, 1968.
- S. K. Mitter and A. Sahai, "Information and control: Witsenhausen revisited," in Learning,
  Control and Hybrid Systems, Lecture Notes in Control and Inform. Sci., Springer, 1999.
- M. Baglietto, T. Parisini, and R. Zoppoli, "Numerical solutions to the Witsenhausen
  counterexample by approximating networks," IEEE Trans. Autom. Control, 2001.
- J. T. Lee, E. Lau, and Y.-C. Ho, "The Witsenhausen counterexample: A hierarchical search
  approach for nonconvex optimization problems," IEEE Trans. Autom. Control, 2001.
- P. Grover and A. Sahai, "Witsenhausen's counterexample as assisted interference suppression,"
  Int. J. Syst., Control Commun., 2010.
- J. Karlsson, A. Gattami, T. J. Oechtering, and M. Skoglund, "Iterative source-channel coding
  approach to Witsenhausen's counterexample," Proc. American Control Conf., 2011.
- Y. Wu and S. Verdú, "Witsenhausen's counterexample: A view from optimal transport theory,"
  Proc. IEEE Conf. Decision and Control, 2011.
- P. Grover, S. Y. Park, and A. Sahai, "Approximately optimal solutions to the finite-dimensional
  Witsenhausen counterexample," IEEE Trans. Autom. Control, 2013.
