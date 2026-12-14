# Coset-Leader Generating Functions and Gilbert--Varshamov Barriers for Concatenated Stabilizer and CSS Quantum Codes

**Plain-language summary:** A central open problem in quantum coding theory is whether degeneracy—the phenomenon in which distinct low-weight Pauli errors act identically on a quantum code—allows binary qubit stabilizer or Calderbank--Shor--Steane (CSS) codes to surpass the quantum Gilbert--Varshamov (QGV) rate $1 - H_2(\delta) - \delta\log_2 3$ or the CSS Gilbert--Varshamov (CSS-GV) rate $1 - 2H_2(\delta)$. This preprint develops a coset-leader generating-function framework that directly controls the minimum-weight logical Pauli cosets of arbitrary binary stabilizer and CSS codes, proving finite-length Pauli Cauchy--Schwarz ratio bounds, full pivot-Fourier bounds retaining the exact stabilizer weight enumerator, an isotropic MacWilliams perfect-square duality bound, and finite-length random-subcode lower bounds implied by the Quantum Singleton and Rains shadow converses. Combining these bounds with exact rational certifications and second-moment analyses over $\mathrm{Sp}(2m, \mathbb{F}_2)$ and $\mathrm{GL}(m, \mathbb{F}_2)$, we prove two concatenation barriers: concatenating any direct sum of arbitrary sublinear-length inner stabilizer blocks with a uniformly random outer stabilizer code fails to beat $R_{\mathrm{QGV}}(\delta)$ with probability $1 - 2^{-\Omega(N)}$ throughout $0 < \delta \le 16/125 = 0.128$, and concatenating any direct sum of $X/Z$-symmetric sublinear-length inner CSS blocks with a uniformly random outer CSS code of arbitrary stabilizer split fails to beat $R_{\mathrm{CSS-GV}}(\delta)$ with probability $1 - 2^{-\Omega(N)}$ throughout $0 < \delta \le 1/13 \approx 0.0769$.

## Directory Contents

- `main.tex` — standalone IEEEtran preprint source.
- `references.bib` — complete BibTeX bibliography.
- `README.md` — directory overview and plain-language summary.
- `REVIEW.md` — peer-review, primary-source, and verification ledger.
