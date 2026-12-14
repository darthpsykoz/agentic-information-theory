# The Sharp Reverse Entropy Power Inequality for Log-Concave Random Variables on the Line

**Plain-language summary:** Adding two independent random quantities always makes the result more spread out. Shannon's entropy power inequality makes this precise: the "entropy power" of a sum, an entropy-based measure of spread, is at least the sum of the two entropy powers. A reverse inequality, bounding the spread of a sum from above, cannot hold in general. It does hold, up to a constant factor, when both quantities have log-concave densities, a broad class of single-peaked laws that includes the Gaussian, exponential, uniform and Laplace distributions. The best factor was unknown even for real numbers; the previous bound was about 2.31. This paper proves that the factor is exactly 2. The only pairs that reach it are two exponential variables of the same scale pointing in opposite directions, whose difference has a Laplace ("double exponential") law. As a consequence, the entropy of the sum exceeds the larger of the two entropies by at most log 2. The key new tool compares the entropy of a log-concave variable with its Gini mean difference, the average distance between two independent copies. This mean distance never exceeds that of an exponential variable with the same entropy. The proof then tracks the Gini mean difference and the collision probability of the sum through the tails of the symmetrized inputs. A final inequality between two numbers is checked exactly with rational arithmetic. The paper also shows that pairs coming close to the factor 2 must look like the extremal pair, and that with three or more summands the factor 2 can be exceeded.

## Files

- `main.tex`: standalone IEEEtran manuscript source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: compiled PDF.
- `labels.json`: generated label numbers (from `scripts/check_papers.py --compile`).
- `REVIEW.md`: peer-review ledger, paper-to-verification map and primary-source log.
- `code/`: exact-arithmetic verification scripts with recorded outputs (see `code/README.md`):
  - `reverse_epi_certificate.py`, `referee_certificate.py`, `referee2_certificate.py`: three independent certificates of the polynomial inequality (Lemma 10);
  - `scalar_constants_check.py`: exact checks of all scalar constants in the proofs;
  - `three_summand_bound.py`: certified enclosure of the three-summand constant (Proposition 3);
  - `referee3_three_summand.py`: high-precision (non-certified) quadrature for the three-summand remark.
