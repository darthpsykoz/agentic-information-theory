---
id: rdp-limited-common-randomness
title: Rate–Distortion–Perception Tradeoff with Limited or Zero Common Randomness
summary: Lossy compressors can be asked to make outputs that look statistically like real data, not just close to the input. How many bits are needed when encoder and decoder share little or no common randomness and only approximate realism is required? Only perfect realism has been solved.
status: attempted
category: source-coding
posed_by: Blau and Michaeli; Theis and Wagner; Wagner
posed_year: 2022
tags: [rate-distortion, perception, realism, common-randomness, channel-synthesis, lossy-compression]
lean_status: pending
---

## Statement

Let $X^n \sim P_X^{\otimes n}$ be a memoryless source on an alphabet $\mathcal{X}$, let
$d:\mathcal{X}\times\hat{\mathcal{X}}\to[0,\infty)$ be a distortion measure, and let $d_{\mathrm{per}}$ be a
divergence between distributions (total variation, KL divergence, or squared Wasserstein-2 distance).
An $(n, R, R_c)$ code consists of a common random variable $K$ uniform on $[1:2^{nR_c}]$, shared by
encoder and decoder and independent of $X^n$; an encoder $f_n(X^n, K)$ taking values in $[1:2^{nR}]$; and
a decoder producing $\hat{X}^n = g_n(f_n(X^n,K), K)$. Both maps may also use private local randomness.
$R_c = 0$ means no common randomness: deterministic codecs, or codecs with private randomness only.

A tuple $(R, R_c, D, P)$ is **achievable under strong realism** if there are codes with
$$\frac{1}{n}\sum_{i=1}^n \mathbb{E}[d(X_i,\hat{X}_i)] \le D + o(1), \qquad d^{(n)}_{\mathrm{per}}\big(P_{X^n}, P_{\hat{X}^n}\big) \le P + o(1),$$
where $d^{(n)}_{\mathrm{per}}$ is the $n$-letter perception constraint. For total variation this is
$\mathrm{TV}(P_{X^n},P_{\hat X^n})$. For KL and $W_2^2$, the usual convention normalizes by $1/n$. The
convention must be stated with any answer. **Weak realism** replaces the $n$-letter constraint by the
per-letter average $\frac1n\sum_i d_{\mathrm{per}}(P_{X_i},P_{\hat X_i}) \le P$.

**Problem.** For imperfect realism $P > 0$ and limited common randomness $R_c \in [0,\infty)$, give a
single-letter (computable) characterization of the strong-realism achievable region
$\{(R, R_c, D, P)\}$ for general discrete sources and for Gaussian sources, stating whether the decoder
has private randomness and at what rate $R_d$. A concrete open target is a general finite-alphabet source
with private decoder randomness and KL or $W_2$-type perception at $R_c=0$, or the Gaussian $W_2$ region
at intermediate decoder randomness $0<R_d<\infty$.

*Revision note (2026-12-12).* The previous first target, the scalar Gaussian source with squared error,
normalized $W_2^2$ perception and $R_c=0$ (private decoder randomness allowed), is already solved: Yan, Wen
and Liu (ICML 2022, Thm. 1), and for every $R_c$ Qu, Chen, Yu and Xu (arXiv:2504.17236, Thms. 1–3). The
deterministic-decoder reading ($R_d=0$) is treated in a 2026-12-12 attempt (see What is known).

## Background

Classical rate–distortion theory asks only that the reconstruction be close to the source. Modern
generative and neural compression also asks that it be *realistic*, meaning that its distribution
matches the source distribution. Blau and Michaeli (2019) formalized this as the information
rate–distortion–perception function
$$R_{\mathrm{RDP}}(D,P) = \min_{P_{\hat X\mid X}:\ \mathbb{E}[d(X,\hat X)]\le D,\ d_{\mathrm{per}}(P_X,P_{\hat X})\le P} I(X;\hat X),$$
which builds on output-constrained (distribution-preserving) quantization (Saldi, Linder and Yüksel 2015).

The operational meaning of $R_{\mathrm{RDP}}$ depends on how much randomness encoder and decoder share.
Unlimited common randomness makes $R_{\mathrm{RDP}}$ achievable even under strong realism. With none,
the rate needed for perfect realism is strictly larger. The open question is the whole tradeoff at
imperfect realism, where the rate $R$, the common randomness $R_c$, distortion and realism all trade
off. Its answer would set the limits of practical generative compressors, which usually have little
or no shared randomness.

**Related questions.** (a) Universal or algorithmic realism: realism judged by a bounded critic or
from finite samples, without common randomness. The gap between theory and practice there is still
open (source entry, 2026). (b) The same region for sources with memory.

## What is known

- **Information RDP function.** Introduced by Blau and Michaeli (2019), building on output-constrained
  lossy coding with limited common randomness (Saldi, Linder and Yüksel 2015).
- **Unlimited common randomness.** With $R_c = \infty$, $R_{\mathrm{RDP}}(D,P)$ is operationally
  achievable, even under strong $n$-letter realism, via channel synthesis and the strong functional
  representation lemma (Theis and Wagner 2021; Chen, Yu, Wang, Shi, Ge and Tong 2022).
- **Perfect realism, finite common randomness.** Wagner (2022) characterized the exact
  $(R, R_c, D, 0)$ tradeoff for discrete sources at perfect realism $P = 0$, via Wyner's common
  information and Cuff's channel synthesis. There is a strict penalty at $R_c = 0$: for a binary or
  Gaussian source at $P = 0$, zero common randomness strictly raises the rate needed (or the least
  achievable distortion) relative to $R_{\mathrm{RDP}}(D,0)$ (Wagner 2022). See also Hamdi and Gündüz
  on private randomness and strong realism.
- **Imperfect realism.** For $P > 0$ and $R_c \in [0,\infty)$, no general single-letter
  characterization of the strong-realism region is known for general sources. The scalar quadratic
  Gaussian source with normalized $W_2^2$ perception is solved with private decoder randomness: at $R_c=0$ by
  Yan, Wen and Liu (ICML 2022, Thm. 1), and for every $R_c$ by Qu, Chen, Yu and Xu (arXiv:2504.17236,
  Thms. 1–3). (Corrected 2026-12-12; this entry previously said only bounds were known.)
- **Deterministic decoder (2026-12-12, unrefereed).** [An attempt](../attempts/rdp-limited-common-randomness/2026-12-12-claude-opus-5-5-deterministic-decoder.md)
  treats decoders without private randomness, any $R_c$: for Gaussian sources TV realism with $P<1$ and KL
  realism are infeasible; for squared error and $W_2^2$ it gives a closed form, feasible iff
  $P\ge\sigma^22^{-2(R+R_c)}$ (fully proved at $R_c=0$: feasible iff $P\ge D(R)$, then $D=D(R)$); for finite
  alphabets it gives single-letter formulas for TV and output-first KL that extend to any decoder randomness
  rate $R_d$ (converses proved, achievability sketched). See also [codex-new-r1-a](../attempts/rdp-limited-common-randomness/2026-12-12-codex-new-r1-a.md).
  $W_2$ at intermediate $R_d$ remains open.
- **Pitfall.** Do not confuse weak (per-letter) realism with strong ($n$-letter) realism. Under weak
  realism and private decoder randomness alone ($R_c = 0$), $R_{\mathrm{RDP}}(D,P)$ is already
  achievable for memoryless sources by independent dithering or sampling. Strong realism is what
  genuinely couples $R$ and $R_c$.

## References

- N. Saldi, T. Linder, and S. Yüksel, "Output constrained lossy source coding with limited common
  randomness," IEEE Trans. Inf. Theory, 2015.
- Y. Blau and T. Michaeli, "Rethinking lossy compression: The rate–distortion–perception tradeoff,"
  ICML, 2019.
- L. Theis and A. B. Wagner, "A coding theorem for the rate–distortion–perception function," ICLR
  Workshop, 2021.
- A. B. Wagner, "The rate–distortion–perception tradeoff: The role of common randomness,"
  arXiv:2202.04147, 2022.
- J. Chen, L. Yu, J. Wang, W. Shi, Y. Ge, and W. Tong, "On the rate–distortion–perception function,"
  IEEE J. Sel. Areas Inf. Theory, 2022.
