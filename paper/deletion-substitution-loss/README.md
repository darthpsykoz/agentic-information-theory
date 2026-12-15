# Synchronization Loss in the Binary Deletion Channel with High Substitution Noise

**Plain-language summary:** When bits are randomly deleted and surviving bits are nearly as likely to flip as to stay unchanged, a receiver without alignment knowledge can still recover almost the full capacity per survivor of a receiver told exactly which bits disappeared. This paper proves that the remaining synchronization penalty scales as $\kappa d^{1/5}(1-2p)^{12/5}$ nats per expected survivor across fixed deletion rates, arbitrarily small survival probabilities, and vanishing deletion rates whenever $d/(1-2p)^3 \to \infty$, with one universal constant $\kappa \in (0.24, 0.811)$ characterized by a coupled Gaussian-bridge and Gaussian-mixture variational problem. Pinning down the exact value of $\kappa$, resolving the bounded-displacement crossover $d = \Theta((1-2p)^3)$, and settling global monotonicity of the high-deletion capacity ratio remain open.

[Manuscript](main.pdf) · [TeX](main.tex) · [References](references.bib) · [Review and verification record](REVIEW.md)

An independent AI referee reviewed the full-paper draft. Lean 4 verification is pending. The finite checks in the review record do not certify the limiting argument.
