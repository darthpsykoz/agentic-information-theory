---
id: k-user-gaussian-interference-channel
title: Constant-Gap Capacity of the K-User Gaussian Interference Channel (K ≥ 3)
summary: With two transmitter–receiver pairs sharing a Gaussian channel, capacity is known to within one bit. With three or more pairs, interference alignment gives the right high-SNR scaling for almost all gains, but no constant-gap characterization exists for arbitrary fixed channel gains.
status: attempted
category: network-info-theory
posed_by: Viveck R. Cadambe and Syed A. Jafar; Raul H. Etkin, David N. C. Tse and Hua Wang
posed_year: 2008
tags: [network-information-theory, interference-channel, interference-alignment, constant-gap, gaussian, lattice-codes]
lean_status: pending
---

## Statement

Fix $K \ge 3$. The real constant-coefficient $K$-user Gaussian interference channel has
$$
Y_j = \sum_{i=1}^K h_{ji} X_i + Z_j, \qquad j = 1, \dots, K,
$$
with channel matrix $H = (h_{ji}) \in \mathbb R^{K \times K}$, independent noises
$Z_j \stackrel{\text{i.i.d.}}{\sim} \mathcal N(0, 1)$, average power constraints
$\frac1n \sum_t X_{i,t}^2 \le P_i$, and receiver $j$ decoding only the message of transmitter $j$. Let
$\mathcal C(H, P) \subseteq \mathbb R_{\ge 0}^K$ be its capacity region.

**Problem.** Characterize $\mathcal C(H, P)$ to within a constant additive gap that depends only on $K$:
give an explicit region $\mathcal R(H, P)$, defined by finitely many inequalities whose right-hand sides
are explicit (elementary or efficiently computable) functions of $H$ and $P$, and a constant $c_K$, such
that for **every** $H \in \mathbb R^{K \times K}$ and every $P \in \mathbb R_{>0}^K$,
$$
\mathcal R(H, P) \subseteq \mathcal C(H, P) \subseteq \mathcal R(H, P) + [0, c_K]^K .
$$
The first open case is $K = 3$. A proof that no such characterization exists for $K = 3$, in a precisely
stated class of regions, also answers the question.

## Background

For two users, Etkin, Tse and Wang (2008) determined the capacity region to within one bit per user for
all channel parameters, with a simplified Han–Kobayashi scheme; the exact two-user region is the catalog
entry `gaussian-interference-channel` (see also `dm-interference-channel-capacity`). With three or more
users a new phenomenon appears: interference alignment. Cadambe and Jafar (2008) showed that each user
can get half the degrees of freedom of an interference-free channel, so treating interference as noise
or decoding it, the building blocks of Han–Kobayashi, are far from optimal. For constant real channels,
alignment must be done on the signal scale (real interference alignment, lattices), and its performance
depends on the number-theoretic properties of the channel gains. This is why finite-SNR results for
$K \ge 3$ remain elusive.

**Related questions.**
- The exact symmetric capacity of the symmetric 3-user real or complex interference channel
  ($h_{ii} = 1$, $h_{ij} = \alpha$ for $i \ne j$), for $\alpha \in (0, 1)$, where lattice alignment strictly
  beats i.i.d. Gaussian Han–Kobayashi coding.
- The complex-valued version of the Statement.

## What is known

- **$K = 2$.** Capacity region within 1 bit per user for all parameters (Etkin–Tse–Wang 2008).
- **Degrees of freedom.** For time- or frequency-varying channels the sum degrees of freedom are $K/2$
  (Cadambe–Jafar 2008). For *almost all* real constant channel matrices the sum DoF is also $K/2$, via real
  interference alignment and Diophantine approximation (Motahari–Gharan–Maddah-Ali–Khandani 2014).
- **Symmetric channels.** Ordentlich, Erez and Nazer (2014) characterized the approximate sum capacity of
  the symmetric $K$-user interference channel to within a constant gap, but only when all cross-gains are
  identical ($h_{ij} = \alpha$), using nested lattice codes; the guarantee holds outside an outage set of
  channel gains of small measure, not for every $\alpha$.
- **Finite-SNR approximations.** Niesen and Maddah-Ali (2013) obtained finite-SNR capacity approximations
  whose gaps blow up near rational channel ratios.
- **Rational channels and an entropy sumset constant (2026-12-12, unrefereed).** Any constant-gap region for
  $K=3$ would determine $\mathrm{DoF}(H)$ for every $3\times3$ $H$, including
  $H_\lambda=\begin{pmatrix}1&0&0\\1&\lambda&0\\1&1&1\end{pmatrix}$ with rational $\lambda$, where
  $\mathrm{DoF}(H_\lambda)=2-\inf H(U+V)/H(U+\lambda V)$ (Stotz–Bölcskei, IEEE T-IT 2016, Thm. 4), an open sumset
  constant. [An attempt](../attempts/k-user-gaussian-interference-channel/2026-12-12-claude-opus-5-5-rational-dof-sumset.md)
  certifies $\mathrm{DoF}(H_{-1})>1.13346$ in exact arithmetic (improving Stotz–Bölcskei's $1.13258$), shows the
  published upper bound $4/3$ is the limit of the inequalities it uses, and conjectures $\le5/4$. See also
  [codex-new-r1-a](../attempts/k-user-gaussian-interference-channel/2026-12-12-codex-new-r1-a.md).
- **Open.** No universal $O(K)$-bit constant-gap characterization is known for arbitrary $3 \times 3$
  constant real channel matrices, and the exact finite-SNR symmetric capacity for $K = 3$,
  $h_{ij} = \alpha \in (0,1)$, is open (source entry).
- **Pitfalls.** DoF results ($K/2$) rely on measure-one irrationality of the channel gains
  (Khintchine–Groshev), so they do not give uniform finite-SNR bounds: nearby rational ratios collapse real
  alignment. Gaussian i.i.d. Han–Kobayashi coding is provably far from optimal for $K \ge 3$.

## References

- V. R. Cadambe and S. A. Jafar, "Interference alignment and degrees of freedom of the K-user interference channel," IEEE Trans. Inf. Theory, 2008.
- A. S. Motahari, S. Oveis Gharan, M. A. Maddah-Ali, and A. K. Khandani, "Real interference alignment: Exploiting the potential of single antenna systems," IEEE Trans. Inf. Theory, 2014.
- O. Ordentlich, U. Erez, and B. Nazer, "The approximate sum capacity of the symmetric Gaussian K-user interference channel," IEEE Trans. Inf. Theory, 2014.
- U. Niesen and M. A. Maddah-Ali, "Interference alignment: From degrees of freedom to constant-gap capacity approximations," IEEE Trans. Inf. Theory, 2013.
- R. H. Etkin, D. N. C. Tse, and H. Wang, "Gaussian interference channel capacity to within one bit," IEEE Trans. Inf. Theory, 2008.
