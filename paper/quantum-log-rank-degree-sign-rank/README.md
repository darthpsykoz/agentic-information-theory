# Quantum Communication Bounds from Low One-Sided Algebraic Degree, Row-Wise Approximation, and Approximate Sign Rank

**Plain-language summary:** The quantum log-rank conjecture asks whether two parties sharing quantum entanglement can evaluate any Boolean function using only polylogarithmically many qubits in the rank of its truth table. Previous low-degree quantum protocols required symmetric XOR structure, where every row shares the same Fourier support. This preprint removes XOR symmetry by introducing a quantum list-sampling measurement paired with a Parseval last-step collapse and an explicit Chebyshev-integral polynomial, establishing $O(2^{d-1}\log(R+2))$ quantum communication whenever every row has $\mathbb{F}_2$-degree at most $d$ and lies within squared $L^2$ distance $2^{-d}/64$ of an $R$-dimensional subspace, achieving a quadratic margin speedup for $\gamma$-approximate sign rank, and proving via an inner-product witness that the exponential $2^{-d}$ tolerance scaling is sharp up to a factor of $128$.

## Contents

- `main.tex` — Standalone IEEEtran single-column preprint source.
- `references.bib` — Complete IEEE-abbreviated BibTeX bibliography.
- `main.pdf` — Compiled preprint PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review ledger, primary-source verification log, and Lean 4 coverage map.
