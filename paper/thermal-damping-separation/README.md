# Separating One-Use Coherent Information from Quantum Capacity under Thermal Damping

**Plain-language summary:** A qubit relaxing into a warm bath can still carry quantum information after thermal noise makes every single-use test of coherent information fail. For every nonzero bath excited-state population $0 < p \le 1/2$, we prove an explicit damping interval of width greater than $0.033p(1-p)$ where one-use coherent information vanishes yet multi-use coding achieves positive quantum capacity, together with a complete proof of one-use diagonal optimality. Independently, warming the bath strictly lowers the noise cutoff at every fixed block length, while the exact cutoff with unrestricted coding remains open.

[Draft PDF](main.pdf) · [LaTeX source](main.tex) · [Bibliography](references.bib) · [Review and verification ledger](REVIEW.md)

An independent AI referee reviewed this draft. Formal verification remains pending. The [exact arithmetic checker](../../attempts/generalized-amplitude-damping-quantum-capacity/code/verify_gadc_audit.py) reproduces the constants in Appendix C with standard Python 3.8 or later. It does not prove the analytic bounds.
