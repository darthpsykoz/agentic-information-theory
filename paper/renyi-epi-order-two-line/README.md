# The Order-Two Rényi Entropy Power Inequality on the Line: Extremizers and the Sharp Constant

**Plain-language summary:** Adding two independent random quantities makes the result more spread out. For Shannon entropy this is made exact by the entropy power inequality, and its extreme cases are the Gaussian (bell-curve) laws. For the collision (order-two Rényi) entropy, the analogous inequality holds only with a correction factor smaller than one. The best factor valid in every dimension is known. On the real line, however, both the best factor and the laws that attain it were unknown. This paper determines them. The worst case is attained, and it is always a pair of identically shaped laws with the same width, placed anywhere on the line. Their common shape is a single compactly supported bump. It is the unique symmetric single-peaked density whose self-convolution is as concentrated as possible relative to its own concentration, and it is not a Gaussian or any of the usual candidate shapes. The best factor equals one half divided by the square of that maximal concentration. We compute this factor to 92 certified decimal places, 0.954174469321769…, and give a simple iteration that converges rapidly to the extremal shape. The proof places every candidate optimum close to an explicit polynomial approximation. It then shows that, near that approximation, the problem behaves like a strictly concave maximization, and that unequal widths can always be detected and improved. A classical theorem on equality in rearrangement inequalities finishes the argument. All numerical steps are certified with exact rational and interval arithmetic. Whether the constant has a closed form is still open.

## Files

- `main.tex`: standalone IEEEtran manuscript source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: compiled PDF.
- `labels.json`: generated label numbers (from `scripts/check_papers.py --compile`).
- `REVIEW.md`: peer-review ledger, paper-to-verification map and primary-source log.
- `code/`: certified verification scripts, the trial data, and recorded outputs (see `code/README.md`).
