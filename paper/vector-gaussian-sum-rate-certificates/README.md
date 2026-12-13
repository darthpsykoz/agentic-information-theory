# Sum-Rate Optimality of Gaussian Berger–Tung Coding for Vector–Scalar Gaussian Sources via Explicit Dual Certificates

**Plain-language summary:** Two sensors observe correlated Gaussian signals and compress them separately; a central decoder must reconstruct both, each within a prescribed error covariance. A classical scheme (Berger–Tung coding with Gaussian quantizers) is known to be optimal when both signals are scalars, but for vector signals its optimality was known only in special regimes. This paper proves that whenever one of the two signals is a scalar, the Gaussian scheme achieves the smallest possible total rate for every correlation structure and every pair of accuracy targets, including a regime that was explicitly left open. It also proves the same for vector signals whose correlation has rank one, when one sensor's target is strict enough. The proofs build an explicit dual certificate for a known convex lower bound. Numerical evidence indicates that certificates of this kind can fail when both signals are two-dimensional and fully correlated.

- [Manuscript](main.pdf)
- [Editorial review and theorem verification](REVIEW.md)
- [Supplementary verification code](code/)
