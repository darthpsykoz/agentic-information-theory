# Capacity Deficits, Hard-Pair Reductions, and Certified Finite-Trace Bounds for Coded Binary Trace Reconstruction

**Plain-language summary:** In DNA data storage and synchronization channels, a stored binary codeword is read multiple times through a random deletion channel, and the decoder must recover the codeword from $T$ noisy copies (traces). How many traces $T^*(q,\varepsilon)$ are required to sustain a high code rate $R = 1 - \varepsilon$? This paper develops a direct Shannon-theoretic capacity-deficit framework for the $T$-trace binary deletion channel $\mathrm{Del}_q^{\otimes T}$, proving an unconditional partition and hard-pair capacity bound alongside an exponential Arimoto strong converse. By coupling this framework with sharp binary-channel total-variation and Hellinger inequalities, we obtain a unified Bhattacharyya/Hellinger reduction that transfers any worst-case trace-reconstruction hard pair directly into a coded trace lower bound—cleanly recovering the $\tilde{\Omega}_q(\log^{5/2}(1/\varepsilon))$ lower bound from published worst-case pairs and showing conditionally that any superpolynomial single-trace separation rules out polylogarithmic coded trace complexity. For small fixed $T$, we establish an exact $(T+2)$-term closed-form capacity bound for blocklength $m=2$ that strictly beats the simultaneous-erasure ceiling $1 - q^T$ for every $T \ge 1$ and $q \in (0,1)$, together with 40-digit certified Topsøe dual upper bounds at $q = 1/2$: $C_2(1/2) \le 0.415518$, $C_3(1/2) \le 0.575443$, and $C_4(1/2) \le 0.703948$ bits.

## Files
- `main.tex`: Standalone IEEEtran preprint source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: Compiled PDF.
- `REVIEW.md`: Peer-review and editorial ledger.
