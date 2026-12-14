# Partial Sphere Coverings and a Constant-Order Improvement of Shannon's Cone Bound for the Gaussian Channel

**Plain-language summary:** How many messages can be sent reliably in n uses of a noisy Gaussian channel? The answer is known up to a fixed additive constant: capacity times n, minus a square-root correction for the error target, plus half the logarithm of n. The constant itself is still open. For codes whose codewords all have the same energy, the best upper bound on that constant has been Shannon's 1959 "cone bound". It pretends that the decoding regions of a code are perfect, non-overlapping circular cones, which is impossible in three or more dimensions. This paper shows that the pretence costs a definite amount. At every signal-to-noise ratio and error target, optimal codes fall short of Shannon's bound by at least 0.0529 nats (about 0.076 bits) once the blocklength is large. The proof writes the gap between a code and the cone bound exactly as the area that the circular caps around the codewords fail to cover. A new geometric fact then shows that congruent caps of a fixed angle, with total area t, always leave at least a fraction e^{-2t} of a high-dimensional sphere uncovered, however they are arranged. Randomly placed caps leave a fraction e^{-t}, and for that value the same accounting gives Euler's constant, about 0.577 nats. That is exactly what random codes lose. So the remaining uncertainty in the constant reduces to one question about covering a sphere with caps. The results are asymptotic in the blocklength. The paper makes no claim at any finite blocklength.

## Files

- `main.tex`: standalone IEEEtran manuscript source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: compiled PDF.
- `labels.json`: generated label numbers (from `scripts/check_papers.py --compile`).
- `REVIEW.md`: peer-review ledger, paper-to-verification map and primary-source log.
- `code/`: certified computations of the printed constants (see `code/README.md`):
  - `delta_certificate.py`: Arb ball-arithmetic enclosures of t0, Delta and every other printed constant, plus the calibration identity (requires python-flint);
  - `delta_rational_certificate.py`: an independent exact-rational certificate of 0.0528 < Delta < 0.0530 (standard library only);
  - `referee_pass2_certificate.py`: a third, independent interval-arithmetic certificate of every printed constant (mpmath);
  - `referee_cone_symbolic.py`: exact symbolic check of the algebra in the proof of the cone-bound expansion (Appendix D);
  - `referee_cone_expansion_check.py`: numerical sanity check of that expansion from the exact law of the cone statistic.
