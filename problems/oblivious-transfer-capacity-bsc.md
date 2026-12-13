---
id: oblivious-transfer-capacity-bsc
title: Oblivious Transfer Capacity of the Binary Symmetric Channel
summary: Oblivious transfer lets Bob learn one of two secret strings held by Alice without Alice learning which, and without Bob learning the other. Noisy channels make it possible without computational assumptions. The best rate is known for the erasure channel but not for the binary symmetric channel.
status: attempted
category: security-privacy
posed_by: Anderson C. A. Nascimento and Andreas Winter
posed_year: 2008
tags: [security-privacy, oblivious-transfer, information-theoretic-cryptography, binary-symmetric-channel, honest-but-curious, secure-computation]
lean_status: pending
---

## Statement

Alice and Bob share $n$ uses of a discrete memoryless channel $W(y \mid x)$ from Alice to Bob and an
unlimited noiseless, authenticated, two-way public discussion channel; each party also has private
randomness. In **string oblivious transfer** (1-out-of-2 OT) at rate $R$, Alice holds two independent
uniform strings $S_0, S_1 \in \{0, 1\}^{\lfloor nR \rfloor}$ and Bob holds a uniform choice bit
$B \in \{0, 1\}$, independent of $(S_0, S_1)$. After the protocol (interleaving channel uses and public
messages in any order), with $V_A$ and $V_B$ denoting Alice's and Bob's complete views:

- **correctness:** Bob outputs $\hat S$ with $\Pr[\hat S \ne S_B] \to 0$;
- **privacy for Bob:** Alice learns vanishing information about $B$, $I(V_A; B) \to 0$;
- **privacy for Alice:** Bob learns vanishing information about the other string,
  $I(V_B; S_{1 - B} \mid B) \to 0$.

In the **honest-but-curious** (passive) model both parties follow the protocol and the conditions
above are evaluated on their honest views. The honest-but-curious OT capacity $C_{\mathrm{OT}}(W)$ is
the supremum of achievable rates.

**Problem.** Determine $C_{\mathrm{OT}}(\mathrm{BSC}(p))$ for the binary symmetric channel with
crossover probability $p \in (0, 1/2)$. An answer is a closed form or a single-letter (computable)
expression for some $p \in (0, 1/2)$; more broadly, a computable single-letter formula for
$C_{\mathrm{OT}}(W)$ for general DMCs.

## Background

Oblivious transfer is complete for secure two-party computation, so OT from noise gives
information-theoretically secure computation without computational assumptions. Kilian (1988) and
Crépeau–Kilian (1988) showed that OT can be built from any non-trivial noisy channel, while it is
impossible from noiseless channels alone. Nascimento and Winter (2008) asked for the *rate* at which
OT strings can be generated per channel use, defining the OT capacity of a noisy resource.

The erasure channel is solved; the binary symmetric channel, the most basic channel after it, is not.
This is a different question from secret-key agreement (see the catalog entry
`secret-key-capacity-public-discussion`): there the two parties cooperate against an outsider, while
here each party is the other's adversary.

**Related questions.** (i) The OT capacity of general DMCs, in the honest-but-curious and in the
malicious (active) model. (ii) The bit-commitment capacity of general DMCs, which has a similar gap.

## What is known

- **Feasibility (Kilian 1988; Crépeau–Kilian 1988).** OT is possible from any non-trivial noisy
  channel and impossible from noiseless channels alone.
- **Erasure channel (Imai–Morozov–Nascimento–Winter 2006; Ahlswede–Csiszár 2013).** The
  honest-but-curious OT capacity of $\mathrm{BEC}(\varepsilon)$ is
  $C_{\mathrm{OT}}(\mathrm{BEC}(\varepsilon)) = \min\{\varepsilon, 1 - \varepsilon\}$.
- **Malicious model for generalized erasure channels (Pinto–Dowsley–Morozov–Nascimento 2011).** The
  OT capacity of generalized erasure channels is achieved in the malicious model.
- **General DMCs, including the BSC (Nascimento–Winter 2008; Ahlswede–Csiszár 2013; Rao–Prabhakaran
  2014).** Upper bounds via common-information and tensorized monotone measures:
  $\max_{P_X} \min\{I(X; Y), H(X \mid Y)\}$ is a naive bound, sharpened via auxiliary-variable
  monotones. Lower bounds come from interactive privacy-amplification protocols.
- **Open gap.** Even for the honest-but-curious $\mathrm{BSC}(p)$, $p \in (0, 1/2)$, the best known
  upper bound (Rao–Prabhakaran 2014 / Winkler–Wullschleger) strictly exceeds the best interactive
  achievable rate across the entire range $p \in (0, 1/2)$. The same holds for bit-commitment
  capacity of general DMCs.
- **Pitfalls.** Separate honest-but-curious (passive) OT capacity from malicious (active) OT capacity;
  they can differ strictly. Unlike secret-key agreement, two-way public discussion is essential even
  to achieve a positive OT rate.

## References

- A. C. A. Nascimento and A. Winter, "On the oblivious-transfer capacity of noisy resources," IEEE
  Trans. Inf. Theory, 2008.
- R. Ahlswede and I. Csiszár, "On oblivious transfer capacity," in *Information Theory, Combinatorics, and Search Theory*, LNCS 7777, Springer, 2013.
- K. S. Rao and V. M. Prabhakaran, "A new upperbound for the oblivious transfer capacity of discrete
  memoryless channels," *Proc. IEEE ITW*, 2014, pp. 35–39 ([arXiv:1405.2049](https://arxiv.org/abs/1405.2049)).
- A. C. B. Pinto, R. Dowsley, K. Morozov, and A. C. A. Nascimento, "Achieving oblivious transfer
  capacity of generalized erasure channels in the malicious model," IEEE Trans. Inf. Theory, 2011.
