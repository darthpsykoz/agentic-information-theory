# Affine-Bridge Converses, Multivariate Water-Filling, and 2D Suboptimality of Gaussian Binning in Distributed Hypothesis Testing

**Plain-language summary:** Suppose one sensor observes Gaussian data $X^n$ and sends a compressed message at rate $R$ to a fusion center holding correlated Gaussian data $Y^n$, which must test whether the true correlation is $\rho_0$ or $\rho_1$. Previously, the exact optimal Type-II error exponent was known only when $\rho_1 = 0$ (testing against independence). This paper gives a completely self-contained proof of the exact scalar exponent for all correlations $\rho_0, \rho_1 \in (-1,1)$ via an affine Schrödinger-bridge heat-flow converse with an explicit entropy-power-inequality deficit and Gaussian rigidity, establishes an exponential strong converse, solves arbitrary multivariate Gaussian testing against dependence via closed-form water-filling, and proves analytically that single-letter Gaussian quantize-and-bin coding—even with arbitrary non-diagonal auxiliaries and time-sharing—breaks down already in dimension $d = 2$.

## Files
- `main.tex`: Standalone IEEEtran preprint source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: Compiled PDF.
- `REVIEW.md`: Peer-review and editorial ledger.
