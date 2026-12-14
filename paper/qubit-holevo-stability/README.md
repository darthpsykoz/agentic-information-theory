# Quantitative Product-State Stability for the Holevo Capacity of Qubit Channels

**Plain-language summary:** Even when a quantum channel has additive classical capacity (meaning unentangled product inputs can reach the maximum transmission rate), additivity alone does not tell us whether entangled inputs can tie for optimal or how much capacity is lost when entangled signals are used. This note establishes quantitative product-state stability bounds for single-qubit channels, cleanly separating completely unconditional results from results conditional on Peixue Wu's unrefereed Schur-weighted block entropy inequality (`arXiv:2610.40585`, Theorem 3.1). Unconditionally, we prove three reusable analytic tools (a binary-quartic rank-one off-diagonal normal form with a depolarizing reserve, a two-sided Pauli-dephasing resolvent bound uniform in the partner dimension, and $\frac{1}{\ln 2}$-strong concavity of qubit Bloch-ball entropy), a classical counterexample proving that the single-site determinant penalty cannot be summed over sites, and a self-contained pure-product stability theorem for all non-unitary singular-Choi qubit dephasing channels. Conditionally on Wu's block entropy inequality, we derive a sharpened partner-independent stability constant $k_*(\lambda) = 2\lambda^2/(3 - 4\lambda + 2\lambda^2)$ (up to $7/3$ times sharper than the one-sided baseline) forcing every positive-weight signal in any optimal tensor-power ensemble of a nonconstant interior-Choi qubit channel to be a pure product state.

## Files

- `main.tex` — Standalone *IEEEtran* Note Preprint LaTeX source.
- `references.bib` — Complete IEEE-abbreviated BibTeX bibliography.
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review ledger, primary-source verification log, and Paper-to-Lean coverage map.
- Companion numerical verification script: `attempts/holevo-additivity-qubit-channels/code/verify_qubit_additivity_audit.py`.
