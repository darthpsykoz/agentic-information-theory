# Exact Second- and Third-Order Asymptotics, Keyless Phase Transitions, and Average-Error Capacity of Covert Communication

**Plain-language summary:** Covert communication hides the very presence of a transmission from an eavesdropping warden, which restricts reliable communication over $n$ channel uses to roughly $\sqrt{n}$ bits (the square-root law). This preprint establishes the exact finite-blocklength corrections to the square-root law across Kullback--Leibler divergence, total variation, and fixed-false-alarm missed-detection covertness criteria. We determine the exact $n^{1/4}$ dispersion for general finite-input discrete memoryless channels via a linear program over first-order-optimal input compositions—settling in particular Tahmasbi and Bloch's missed-detection conjecture—and refine binary-input asymptotics to the exact third-order term $\frac{1}{4}\mathbf{1}_{V>0}\log n + O(1)$. At the critical equal-divergence boundary where first-order secret-key requirements vanish, we uncover sharp phase transitions: attaining optimal dispersion still requires $\Theta(n^{1/4}\sqrt{\log n})$ key nats, whereas strictly keyless communication suffers a positive detection floor, a reduced first-order throughput with a positive $n^{1/4}\log n$ correction above the floor, and a critical $\sqrt{n/\log n}$ scaling law at the total-variation floor. Finally, under average decoding error and KL covertness, we determine the exact first-order covert capacity via a one-dimensional Gaussian-mixture divergence equation.

## Directory Contents

- `main.tex` — standalone IEEEtran preprint source.
- `references.bib` — complete BibTeX bibliography.
- `main.pdf` — compiled PDF preprint.
- `REVIEW.md` — peer-review, primary-source, and verification ledger.
