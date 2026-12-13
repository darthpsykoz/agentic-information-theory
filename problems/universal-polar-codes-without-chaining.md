---
id: universal-polar-codes-without-chaining
title: Universal Polar Codes Without Chaining
summary: Polar codes reach capacity on any known binary symmetric channel, but the bits they use depend on the channel. Can one fixed polar code with a single kernel and one blocklength reach capacity on both the binary symmetric and the erasure channel of the same capacity, without chaining blocks together?
status: attempted
category: coding-theory
posed_by: S. Hamed Hassani and Rüdiger Urbanke
posed_year: 2014
tags: [coding-theory, polar-codes, universal-codes, compound-channel, successive-cancellation]
lean_status: pending
---

## Statement

Let $G \in \mathrm{GL}_\ell(\mathbb{F}_2)$ be an invertible binary kernel, $\ell \ge 2$. For $m \ge 1$ and $N = \ell^m$, a polar code with kernel $G$ and
information set $A \subseteq \{0, \dots, N - 1\}$ maps $u \in \mathbb{F}_2^N$ with $u_i = 0$ for $i \notin A$ to $x = u G^{\otimes m}$, and is decoded by
Arıkan's successive cancellation (SC) decoder for the channel in use: bits are decided in order, frozen bits are set to $0$, and
$\hat u_t$ is the more likely value of $u_t$ given $y$ and $\hat u_{<t}$ under the bit-channel likelihood, which sums over all later bits.
Let $P_{\mathrm{SC}}(G, m, A; W)$ be the block error probability on a binary memoryless symmetric (BMS) channel $W$ with uniform
inputs on the unfrozen bits.

For $C \in (0, 1)$ let $W_1 = \mathrm{BSC}(h^{-1}(1 - C))$ and $W_2 = \mathrm{BEC}(1 - C)$, two BMS channels of capacity $C$, where $h$ is the binary
entropy function. The **SC compound rate** of $G$ is the supremum of $R \ge 0$ for which there are information sets $A_m$, chosen
without knowledge of which channel is in use, with $|A_m| \ge R\,\ell^m$ and
$$\max\{P_{\mathrm{SC}}(G, m, A_m; W_1),\ P_{\mathrm{SC}}(G, m, A_m; W_2)\} \to 0 \quad (m \to \infty).$$

**Problem.** Hassani's 2013 EPFL thesis (§5.5) already sketches a positive large-kernel answer to the qualitative question of whether finite kernels $G \in \mathrm{GL}_\ell(\mathbb{F}_2)$ can make the SC compound rate on $\{W_1, W_2\}$ arbitrarily close to $C$. The sharp open questions are:
1. Determine the optimal compound rate gap $C - R_{\mathrm{SC}}(\ell, C)$ as a function of the kernel size $\ell$ (where $R_{\mathrm{SC}}(\ell, C)$ is the maximum SC compound rate over all $\ell \times \ell$ kernels $G$).
2. Determine the optimal compound finite-blocklength scaling exponent $\mu_{\mathrm{comp}}$ (i.e., $R = C - \Theta(N^{-1/\mu_{\mathrm{comp}}})$) achievable by a single-blocklength non-chained polar transform with $O(N \log N)$ decoding across $\{W_1, W_2\}$ (or across all BMS channels of capacity $C$).

## Background

Arıkan's polar codes (2009) achieve the capacity of any known BMS channel with $O(N \log N)$ complexity, but the information set
$\mathcal{A}(W)$ is tailored to $W$, and for the standard $2 \times 2$ kernel the good bit channels of a BSC and a BEC of the same capacity
are not nested. In practice the channel is rarely known exactly, so universality matters. The known universal polar
constructions chain several blocks together, which inflates the blocklength and degrades finite-length scaling. Whether
a single kernel and a single blocklength can suffice is the question here.

The scaling exponent of polar codes on a known BSC with a fixed finite kernel is the catalog entry
`polar-code-scaling-exponent`, which is solved; this entry asks about the compound setting and about channels outside the
BMS class.

**Related questions.**
- The same question for every BMS channel of capacity $C$ simultaneously, and for any non-chained polar-like transform with
  $O(N \log N)$ decoding, with the optimal scaling exponent $\mu \to 2$ ($R = C - \Theta(N^{-1/\mu})$).
- Determine the optimal scaling exponent $\mu$ of polar codes on asymmetric DMCs (Honda–Yamamoto polar codes), on multiple-access
  channels, and on deletion and ISI channels.

## What is known

- **Non-universality of Arıkan's kernel.** Hassani and Urbanke (2014) and Şaşoğlu and Wang (2016) showed that standard Arıkan
  $G_2^{\otimes n}$ polarization is not universal across BMS channels of equal capacity: the frozen sets of the BSC and the BEC are
  incomparable (source entry).
- **Chained constructions.** The same works constructed universal polar codes by chaining multiple blocks, at the cost of a large
  blocklength blowup and worse finite-length scaling (source entry).
- **Known-channel scaling.** For a known BMS channel, large kernels approach the optimal scaling exponent $\mu = 2$; see
  `polar-code-scaling-exponent` for the BEC (Fazeli, Hassani, Mondelli and Vardy 2021), general BMS channels with varying kernels
  (Guruswami, Riazanov and Ye 2020), and the fixed-kernel BSC case. The source also cites Mondelli, Hassani and Urbanke (2016)
  here.
- **Asymmetric and memory channels.** Honda and Yamamoto (2013) proved that polar codes achieve the capacity of asymmetric DMCs,
  and Şaşoğlu and Tal (2019) proved polarization for processes with memory, covering finite-state and deletion channels per the
  source, but without tight scaling exponents (source entry).
- **Large-kernel compound polarization.** Hassani's EPFL Ph.D. thesis (2013, §5.5) already sketches how large kernels approach compound capacity without chaining; the open quantitative problem is the exact best-kernel gap versus kernel size $\ell$ and the compound scaling exponent in blocklength $N$.
- **Open.** The best-kernel compound rate gap versus $\ell$, a single-blocklength universal polar code with $O(N \log N)$ decoding and $\mu \to 2$ across all BMS channels of capacity $C$,
  and the value of $\mu$ for Honda–Yamamoto and deletion-channel polar codes.
- **Pitfalls.** Do not re-pose the BSC finite-kernel scaling exponent, which is solved. Standard $2 \times 2$ Arıkan codes are provably
  non-universal without chaining or modified kernels (source entry).

## References

- E. Arıkan, "Channel polarization: A method for constructing capacity-achieving codes for symmetric binary-input memoryless channels," IEEE Trans. Inf. Theory, 2009.
- J. Honda and H. Yamamoto, "Polar coding without alphabet extension for asymmetric models," IEEE Trans. Inf. Theory, 2013.
- S. H. Hassani and R. Urbanke, "Universal polar codes," Proc. IEEE ISIT, 2014.
- E. Şaşoğlu and L. Wang, "Universal polarization," IEEE Trans. Inf. Theory, 2016.
- E. Şaşoğlu and I. Tal, "Polar coding for processes with memory," IEEE Trans. Inf. Theory, 2019.
- A. Fazeli, H. Hassani, M. Mondelli, and A. Vardy, "Binary linear codes with optimal scaling: Polar codes with large kernels," IEEE Trans. Inf. Theory, 2021.
- V. Guruswami, A. Riazanov, and M. Ye, "Arıkan meets Shannon: Polar codes with near-optimal convergence to channel capacity," Proc. ACM STOC, 2020.
