# Finite Optimal Constellations, Dual Characterization, and Exact Asymptotics of One-Bit Quantized MIMO Channels

**Plain-language summary:** When a multi-antenna wireless receiver uses one-bit analog-to-digital converters that record only the sign of each noisy antenna output, standard MIMO diagonalization breaks down because sign quantization does not commute with receiver rotations. For every real $2 \times 2$ channel at arbitrary power $P > 0$, this paper reduces capacity to a compact two-scalar convex dual problem and proves via diagonal Hessian negativity and the classical real-analytic Curve Selection Lemma that every optimal input distribution has finite discrete support (reconstructible from a five-row linear system). For two identical rows, it proves an exact high-power limit of $\log_2(17/8) \approx 1.0875$ bits via a ternary constellation placing probability $2/17$ at the origin, strictly exceeding the naive one-bit orthant count. Above the explicit threshold $P \ge 12\,\operatorname{tr}((HH^\top)^{-1})$ for any invertible $2 \times 2$ channel, the unique optimizer has exactly four points—certified to twenty decimal digits on a $P = 16$ benchmark by exact rational interval arithmetic. Finally, for arbitrary dimensions, the paper determines the sharp high-SNR capacity deficit and margin shifts for full-row-rank channels and proves unique antipodal-pair optimality with an analytic signaling direction at low SNR.

## Files
- `main.tex`: Standalone IEEEtran preprint source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: Compiled PDF.
- `REVIEW.md`: Peer-review and editorial ledger.
