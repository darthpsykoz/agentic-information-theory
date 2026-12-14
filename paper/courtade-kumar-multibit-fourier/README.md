# A Density-Free Level-One Inequality and High-Noise Optimality of Coordinate Projections for Two- and Three-Bit Quantizers

**Plain-language summary:** A string of random bits is sent through a channel that flips each bit with probability p. Before transmission, we may record only k bits computed from the string, and we want those k bits to say as much as possible about what comes out of the channel. Keeping k of the original bits is the obvious choice. For a single bit it is known to be optimal, and for seven or more bits cleverer code-based rules beat it. Whether it is optimal for two to six bits is open. This paper proves that, when the channel is very noisy (p within 1/128 of one half for two bits, and within 1/8192 for three bits), no two-bit or three-bit rule beats keeping the original bits. This holds however long the input string is, and the only rules that tie are, up to relabeling, splittings of the input space into equal "subcubes". The main tool is a new inequality for subsets of the Boolean cube. It bounds how strongly a set leans toward a direction (its level-one Fourier weight) by a simple function of its size, a² + a/4, with equality only for sets fixed by two or three coordinates. The inequality also gives a new lower bound on the average distance between codewords of a binary code. The paper further shows that this line of argument cannot go beyond four bits, and that no Gaussian partition into at most sixteen cells helps at four bits in the noisy limit.

## Files

- `main.tex`: standalone IEEEtran manuscript source (Note).
- `references.bib`: BibTeX bibliography.
- `main.pdf`: compiled PDF.
- `labels.json`: generated label numbers (from `scripts/check_papers.py --compile`).
- `REVIEW.md`: peer-review ledger, paper-to-verification map, primary-source log and the verification record of the source claims.
- `code/`: rigorous interval and exact-arithmetic verification scripts (see `code/README.md`):
  - `ivl.py`: a small decimal interval-arithmetic library with directed rounding (standard library only);
  - `single_set_certificate.py`: the box certificates of Appendix A and every scalar constant in the proofs of Theorems 1–3 and Lemma 10;
  - `sanity_checks.py`: exhaustive exact check of Theorem 1 for n ≤ 4 and hill-climbing checks for n ≤ 8;
  - `gaussian_bound.py`: certified values for Proposition 1 and Remark 2;
  - `nr_seven_bit.py`: exact rational computation of the seven-bit example in Remark 3.
  - `referee_exhaustive.c`, `referee_boxes_float.py`: independent Pass-2 referee checks (exhaustive test of Theorem 1 over all subsets for n ≤ 5; re-implementation of the Appendix A box bounds).
