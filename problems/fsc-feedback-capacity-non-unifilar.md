---
id: fsc-feedback-capacity-non-unifilar
title: Feedback Capacity of Non-Unifilar Finite-State Channels
summary: With output feedback, the capacity of a channel with hidden state is the value of a control problem over the sender's beliefs about that state. Closed forms are known when the state can be tracked from inputs and outputs. When it cannot, no channel with useful feedback has been solved.
status: attempted
category: channel-capacity
posed_by: Sekhar Tatikonda and Sanjoy Mitter; Haim H. Permuter, Tsachy Weissman and Andrea J. Goldsmith
posed_year: 2009
tags: [channel-capacity, feedback, finite-state-channel, directed-information, dynamic-programming, channels-with-memory]
lean_status: pending
---

## Statement

A finite-state channel (FSC) with finite input, output and state alphabets $\mathcal X, \mathcal Y, \mathcal S$
is given by a kernel $P(y_t, s_t \mid x_t, s_{t-1})$, so that
$P(y^n, s^n \mid x^n, s_0) = \prod_{t=1}^n P(y_t, s_t \mid x_t, s_{t-1})$. With noiseless causal output feedback
the input $X_t$ may depend on the message and on $Y^{t-1}$. For indecomposable FSCs the feedback
capacity is given by directed information (Massey; Tatikonda–Mitter 2009; Permuter–Weissman–Goldsmith 2009):
$$
C_{\mathrm{FB}} = \lim_{n \to \infty} \frac1n \max_{P(x^n \,\|\, y^{n-1})} I(X^n \to Y^n),
$$
and equals the optimal average reward of a Markov decision process whose state is the belief
$\pi_t = P(S_t \mid Y^t, X^t)$ (or its output-only version) on the simplex over $\mathcal S$. The FSC is
**unifilar** if $s_t = f(s_{t-1}, x_t, y_t)$ for a deterministic $f$, so that the state is a function of
$(s_0, X^t, Y^t)$.

**Problem.** Give a finite-dimensional, single-letter characterization of $C_{\mathrm{FB}}$ for general
(non-unifilar) indecomposable FSCs. The concrete target: **determine $C_{\mathrm{FB}}$ exactly, in closed form
or as the value of an explicitly solved finite-dimensional Bellman equation with a proof of optimality,
for at least one non-unifilar indecomposable FSC on which feedback provably increases capacity.**

The last condition excludes channels where feedback is known not to help, such as additive-noise
channels $Y_t = X_t \oplus E_t$ with noise independent of the message (see the correction under
What is known).

## Background

For memoryless channels feedback does not increase capacity, but for channels with memory it
generally does, and directed information replaces mutual information. Writing feedback capacity as
a dynamic program made it possible to solve several channels with memory exactly, but every closed
form so far is for unifilar channels, where the state is a deterministic function of past inputs and
outputs and the belief MDP has a small reachable state space. For non-unifilar channels the belief
state ranges over an uncountable, often fractal set, and neither closed forms nor tight analytic
bounds are known.

The catalog entry `finite-state-channel-capacity` asks the non-feedback question of whether
finite-order Markov inputs achieve FSC capacity; `gilbert-elliott-channel-capacity` asks for the
capacity of the Gilbert–Elliott channel, and `timing-channel-general-queue` asks about the feedback
gain of queue timing channels.

**Related questions.** Whether $C_{\mathrm{FB}}$ of a general indecomposable FSC admits a finite Q-graph /
Bellman characterization; tight analytic upper bounds for non-unifilar FSCs that remain valid over the
entire continuous belief simplex.

## What is known

- **Dynamic-programming formulation.** Tatikonda and Mitter (2009), Yang, Kavčić and Tatikonda (2005),
  and Permuter, Weissman and Goldsmith (2009) formulated $C_{\mathrm{FB}}$ as an average-reward MDP over the
  continuous belief state $\pi_t = P(S_t \mid Y^t, X^t)$.
- **Unifilar channels solved in closed form.** The trapdoor channel (Permuter et al. 2008), the Ising
  channel (Elishco–Permuter 2014) and the $(1,\infty)$-RLL input-constrained BEC (Sabag–Permuter–Kashyap
  2016), via Q-graph upper bounds (Sabag–Permuter–Pfister 2017).
- **Non-unifilar channels.** The belief-state MDP has uncountable or fractal support, and no closed-form
  or tight analytical solution is known (source entry).
- **Correction: Gilbert–Elliott channel.** The source proposes the symmetric two-state Gilbert–Elliott
  channel $Y_t = X_t \oplus E_t$, with hidden Markov noise $E_t$, as the canonical non-unifilar test case.
  But this is an additive-noise channel whose noise is independent of the message, and feedback does not
  increase the capacity of such channels (Alajaji 1995). Its feedback capacity is therefore
  $1 - \bar H(E)$, the same as without feedback, and the open question is the closed form of the noise
  entropy rate, which is the catalog entry `gilbert-elliott-channel-capacity`.
- **Pitfalls.** Feedback strictly increases capacity for many FSCs with memory, but not for
  additive-noise channels as above. Q-graph upper bounds require verifying strong duality over the
  *entire* continuous belief simplex; heuristic finite discretizations give only approximate upper
  bounds.

## References

- S. Yang, A. Kavčić, and S. Tatikonda, "Feedback capacity of finite-state machine channels," IEEE Trans. Inf. Theory, 2005.
- H. H. Permuter, T. Weissman, and A. J. Goldsmith, "Finite state channels with time-invariant deterministic feedback," IEEE Trans. Inf. Theory, 2009.
- O. Sabag, H. H. Permuter, and H. D. Pfister, "A single-letter upper bound on the feedback capacity of unifilar finite-state channels," IEEE Trans. Inf. Theory, 2017.
- Sharov and Roth, "Bounds and constructions for granularity-constrained / FSC feedback channels," 2016.
- F. Alajaji, "Feedback does not increase the capacity of discrete channels with additive noise," IEEE Trans. Inf. Theory, 1995.
