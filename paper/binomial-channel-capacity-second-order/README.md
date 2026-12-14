# Poisson Boundary Layers and the Second-Order Term of the Binomial Channel Capacity

**Plain-language summary:** Suppose a coin with unknown bias is flipped n times. How much can the flips reveal about the bias? The best answer over all ways of choosing the bias at random is the capacity of the "binomial channel". The same number measures the unavoidable cost of compressing coin-flip data without knowing the bias. Since the 1990s it has been known that this capacity grows like half the logarithm of nπ/(2e), with an error that vanishes as n grows. This paper finds the next term. The capacity equals that expression plus κ divided by the square root of n, up to smaller terms, with κ ≈ 1.2891 nats. The correction comes entirely from coins that are almost always heads or almost always tails, with bias within a few multiples of 1/n of 0 or 1. There the binomial channel behaves like a Poisson channel. The value of κ is defined by an optimization problem over measures on that Poisson scale. Rigorous computer arithmetic, rounded outward, pins κ between 1.289114545 and 1.289114818. The paper also describes the best way to pick the bias near the extremes. For large n there is a point mass at bias exactly 0 whose weight is about 1.247/√n. The next possible bias is about 2.44/n, and there is no other bias in between.

## Files

- `main.tex`: standalone IEEEtran manuscript source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: compiled PDF.
- `labels.json`: generated label numbers (from `scripts/check_papers.py --compile`).
- `REVIEW.md`: review ledger, paper-to-verification map and primary-source log.
- `code/`: verification scripts and recorded outputs (see `code/README.md`):
  - `poisson_certify.py` with `witness_m68_K14.json`: the interval-arithmetic certificate for the constants B, κ, x_1 and w_0 (Proposition 3, Theorem 1).
  - `independent_certify_arb.py`: a second, independently written certificate of the same constants in Arb ball arithmetic.
  - `finite_n_table.py` with `finite_n_priors.json`: the floating-point illustration in Table II (not a proof).
