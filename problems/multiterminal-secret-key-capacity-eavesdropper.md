---
id: multiterminal-secret-key-capacity-eavesdropper
title: Secret Key Capacity of Three or More Terminals with Eavesdropper Side Information
summary: Several parties observe correlated data and talk over a public channel to agree on a shared secret key, while an eavesdropper hears everything and has correlated data of her own. Without her data the key capacity is known exactly; with it, no formula is known for three or more terminals.
status: attempted
category: security-privacy
posed_by: Imre Csiszár and Prakash Narayan
posed_year: 2004
tags: [information-theoretic-security, secret-key-agreement, multiterminal, public-discussion, omniscience, single-letterization]
lean_status: pending
---

## Statement

Let $m \ge 3$, and let $P_{X_1 \cdots X_m Z}$ be a joint distribution on finite alphabets
$\mathcal{X}_1 \times \cdots \times \mathcal{X}_m \times \mathcal{Z}$. Terminal $i \in [m]$
observes $X_i^n$, and a passive eavesdropper observes $Z^n$, where
$(X_1^n, \dots, X_m^n, Z^n)$ are $n$ i.i.d. draws from $P_{X_1 \cdots X_m Z}$. The terminals
communicate interactively over an authenticated, noiseless public channel of unlimited rate;
the eavesdropper sees the whole transcript $F$. Fix a set $A \subseteq [m]$ with $|A| \ge 2$
that must agree on a key; the terminals in $[m] \setminus A$ act as helpers. A rate $R$ is
achievable if there are protocols and a random variable $K$ on a set $\mathcal{K}_n$ such that
every terminal $i \in A$ computes $K_i$ from $(X_i^n, F)$ (and private randomness) with
$\Pr[K_i \ne K \text{ for some } i \in A] \to 0$, and
$$
I(K; Z^n, F) \to 0, \qquad \log |\mathcal{K}_n| - H(K) \to 0, \qquad
\liminf_{n \to \infty} \tfrac{1}{n} \log |\mathcal{K}_n| \ge R .
$$
The supremum of achievable rates is the **secret key capacity**
$C_{\mathrm{SK}}(A; X_1, \dots, X_m \,\|\, Z)$.

**Problem.** Determine a single-letter (or otherwise computable) characterization of
$C_{\mathrm{SK}}(A; X_1, \dots, X_m \,\|\, Z)$ for $m \ge 3$ and nontrivial eavesdropper side
information $Z$. An answer is a formula proved equal to the capacity for all finite-alphabet
sources, or an algorithm that computes the capacity to any given precision.

## Background

Secret key agreement by public discussion was introduced by Maurer (1993) and by Ahlswede and
Csiszár (1993) for two terminals. Csiszár and Narayan (2004) extended it to $m$ terminals and
showed that, when the eavesdropper has no side information ($Z$ constant), the key capacity is
governed by *communication for omniscience*: the terminals in $A$ reveal all sources to each
other with the least public communication, and the key is what remains secret. Their formula
is the benchmark that any characterization with nontrivial $Z$ must reduce to.

For two terminals with an eavesdropper the capacity is itself open; that problem is the catalog
entry `secret-key-capacity-public-discussion`, and `intrinsic-vs-secret-key-gap` treats the gap
to the intrinsic information. A full answer here would contain the two-terminal case (take the
other terminals' sources constant). The multiterminal problem adds helpers and multi-party
interaction, and the known inner and outer bounds diverge already for three terminals.

**Related questions.** (i) Three-terminal pairwise-independent-network (PIN) or Markov-tree
sources with wiretapped edges, as the simplest nontrivial class. (ii) With $Z$ constant but the
public discussion limited to rate $R_{\mathrm{pub}} < R_{\mathrm{CO}}$, characterize the
rate-limited key capacity $C_{\mathrm{SK}}(R_{\mathrm{pub}})$ for $m \ge 3$, where interactive
and non-interactive discussion differ.

## What is known

- **No eavesdropper side information:** Csiszár and Narayan (2004, 2008) solved the case
  $Z$ constant for all $m \ge 2$ and arbitrary helper sets via the minimum rate of
  communication for omniscience: $C_{\mathrm{SK}} = H(X_1, \dots, X_m) - R_{\mathrm{CO}}$.
  When all terminals share the key ($A = [m]$) this equals the partition-based multiterminal
  mutual information
  $\min_{\mathcal{P}} \frac{1}{|\mathcal{P}| - 1} \big[\sum_{B \in \mathcal{P}} H(X_B) - H(X_{[m]})\big]$,
  the minimum over partitions $\mathcal{P}$ of $[m]$ into at least two blocks (Chan and Zheng
  2010).
- **Two terminals with an eavesdropper:** open even for $m = 2$ (see
  `secret-key-capacity-public-discussion`).
- **Bounds for $m \ge 3$ with $Z$ nontrivial, or with rate-limited discussion:** Gohari and
  Anantharam (2010), Chan and Zheng (2014) and Tyagi (2013) derived inner and outer bounds, and
  these diverge strictly.
- **Pitfalls.** Do not cite Csiszár and Narayan (2004, 2008) as solving the case with
  eavesdropper side information or with rate-limited public discussion. Their formula holds only
  for $Z$ constant and unlimited public discussion.

## References

- I. Csiszár and P. Narayan, "Secrecy capacities for multiple terminals," IEEE Trans. Inf.
  Theory, 2004.
- I. Csiszár and P. Narayan, "Secrecy capacities for multiterminal channel models," IEEE Trans.
  Inf. Theory, 2008.
- A. A. Gohari and V. Anantharam, "Information-theoretic key agreement of multiple terminals —
  Parts I and II," IEEE Trans. Inf. Theory, 2010.
- C. Chan and L. Zheng, "Mutual dependence for secret key agreement," CISS, 2010.
