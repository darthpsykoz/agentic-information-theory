# Square-Root Stability of the No-Excess-Rate Bound for Binary Multiple Descriptions

**Plain-language summary:** A stream of fair coin flips is split into two descriptions. Each description alone should let a receiver guess the flips fairly well, and both together should recover them almost perfectly. When the two descriptions together use exactly the minimum total rate, the best possible quality of each single description has been known since the 1980s. This note asks how much single-description quality improves if the total rate is raised by a small amount σ above that minimum. It proves that the improvement is at most of order the square root of σ times a logarithmic factor, for every allowed level of central error. A known coding scheme of Zhang and Berger achieves order square root of σ, so the improvement scales like the square root of σ, up to that logarithm. The proof splits the dependence between the two descriptions across many scales. A refinement improves the constant in front of the bound by about 13%, but the logarithmic factor remains. For the lossless case the note also shows that, close to the minimum total rate, the older El Gamal–Cover scheme needs twice as much extra rate as the Zhang–Berger scheme for the same gain. Whether the logarithm can be removed, and whether Zhang–Berger is optimal, remain open.

## Files

- `main.tex`, `references.bib`, `main.pdf`: standalone IEEEtran manuscript (Note).
- `labels.json`: generated label numbers (from `scripts/check_papers.py --compile`).
- `REVIEW.md`: review ledger, paper-to-verification map and primary-source log.
- `code/`: interval and exact verification scripts with recorded outputs (see `code/README.md`).
