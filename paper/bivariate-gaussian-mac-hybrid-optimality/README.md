# Exact Minimum Distortion for Sending a Bivariate Gaussian over a Gaussian MAC at High SNR

**Plain-language summary:** Two sensors measure two correlated Gaussian quantities, for example the same signal at two nearby places. They send their measurements over a shared noisy radio channel to one receiver, which wants a good estimate of both. Since 2010 it has been known that, when the channel is noisy enough, the best strategy is the simplest: each sensor transmits its reading, suitably scaled, without any coding. The two transmissions then add up coherently at the receiver. Above that noise threshold, nobody knew the smallest achievable estimation error. The best known schemes and the best known impossibility bound disagreed, for example at a correlation of one half and a signal-to-noise ratio of 5. This paper determines the smallest achievable error exactly for all sufficiently high signal-to-noise ratios. The answer has a simple closed form. At the standard example it equals one over the square root of 22, plus 1/132. The impossibility bound comes from a new trade-off: the transmitters cannot both make their signals add up coherently and leave room to describe how their two readings differ. The matching scheme is surprising. Although the problem is perfectly symmetric, the optimal code is not. Both sensors send the same scaled copy of their reading, but each adds a digitally quantized description of a different resolution and power, and the sensors swap roles half of the time. The perfectly symmetric version of the best earlier scheme is slightly worse. A band of intermediate signal-to-noise ratios remains unsolved.

## Files

- `main.tex`: standalone IEEEtran manuscript source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: compiled PDF.
- `REVIEW.md`: peer-review ledger, verification map and reproduction commands.
- `code/`: supplementary verification code. Run from inside `code/` with Python 3 and `sympy`, `mpmath`, `numpy`, `scipy`. Each script's saved output is in `<script>_output.txt`.
  - `symbolic_constants.py`: exact checks of the closed forms printed in the paper (constants, posterior diagonal, reduced power identity, received power, the threshold formula, the benchmark value). About 5 s.
  - `symbolic_scheme_quartic.py`: exact checks of the quartic perfect-square identity, the discriminant and the $q_1+q_2$ and $q_1q_2$ closed forms, plus a cubic-sign route for the individual rate conditions. About 40 s.
  - `symbolic_scheme_independent.py`: an independent exact check that recomputes the scheme from its raw joint covariance in the algebra $\mathbb{Q}(\rho,u)[c,g]/(c^2-c_0^2,\,g^2-\Sigma g+\gamma)$. It covers power, received power, sum-rate equality, distortion and the closed forms of $n_1+n_2$ and $n_1n_2$ with sign reports. About 2.5 min. It writes `symbolic_scheme_independent_output.txt` itself.
  - `numeric_scheme_mpmath.py`: 50-digit evaluation of the scheme from raw covariances, at the benchmark and on 507 grid points. Under 1 s.
  - `numeric_scheme_logdet.py`: 60-digit evaluation of all six mutual informations from log-determinants, at the benchmark and on 512 points. About 2 s. It writes its own output file.
  - `numeric_gaussian_family_search.py`: floating-point multi-start search over general asymmetric linear Gaussian hybrid codes. It never goes below the outer bound. Evidence only. About 2 min.
  - `numeric_open_band.py`: floating-point exploration of the open band (Section V). Evidence only. A few minutes.
  - `prior_art_numerics.py`: floating-point evaluation of the published bounds and schemes of Lapidoth–Tinguely (Table I), the thresholds (Table II), and the uncoded-versus-symmetric comparison near the uncoded threshold. About 1 min.
