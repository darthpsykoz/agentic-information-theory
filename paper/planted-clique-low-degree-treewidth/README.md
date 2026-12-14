# Sharp Low-Degree and Treewidth Moment-Separation Thresholds for Sub-Root Planted Clique

**Plain-language summary:** In the planted clique problem, a random graph on $n$ vertices may conceal a completely connected clique of $k$ vertices; exhaustive search detects cliques as small as $2\log_2 n$, yet all known fast algorithms require $k$ near $\sqrt{n}$. In the computationally hard sub-root regime $k = \lfloor n^{1/2-\varepsilon}\rfloor$ (setting $a = \ln(n/k^2)$ and $b = a/\ln 2$), this preprint establishes sharp moment-separation phase transitions for two central classes of graph statistics: polynomials of bounded degree $D$ and arbitrary-degree Walsh--Fourier statistics supported on subgraphs of bounded treewidth $w$. For bounded-degree polynomials, we locate the degree threshold $D_*$ to $O(1)$ precision---matching the exact width of the transition window itself---proving $D_* = c(a + \ln a + \kappa_0)^2 + \kappa_1\ln a + O(1)$ with certified constants ($c \approx 1.5805$, step ratio $\rho \approx 3.1410$) and showing that two-sided strong separation matches the projected chi-square divergence throughout the crossover window. For treewidth-bounded statistics of arbitrary degree, we prove that fixed treewidth fails for every $\varepsilon > 0$ and pinch the threshold inside a $5\log_2 b$ window---impossibility below $b - \log_2 b - \omega(1)$ via chordal tree-decomposition encoding and vanishing-error detection above $b + 4\log_2 b + \omega(1)$ via minimal $w$-hub graphs on $w(w+1)/2$ vertices---while proving that the $+4\log_2 b$ overhead is intrinsic to hub-graph constructions.

## Directory Contents

- `main.tex` — standalone IEEEtran preprint source.
- `references.bib` — complete BibTeX bibliography (17 verified primary sources).
- `main.pdf` — compiled PDF preprint.
- `code/verify_constants.py` — reproducible 60-digit constant certification, exact integer inequality verification, finite-$a$ crossing table, and hub-graph optimality checks.
- `REVIEW.md` — peer-review, primary-source, and verification ledger.
