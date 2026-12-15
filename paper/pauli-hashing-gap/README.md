# The Hashing Gap of Low-Noise Qubit Pauli Channels

**Plain-language summary:** Sending quantum information through weak Pauli noise with a uniformly mixed input achieves the classical hashing rate, paying the full entropy of the error law. Can coding jointly across arbitrarily many qubits beat hashing when errors are rare? This preprint proves that any regularized capacity gain over hashing shrinks faster than every power of the error probability—at most $\exp[-(1/4 - o(1))\ln(1/q)/q]$ nats per use uniformly over all qubit Pauli noise laws and for the BB84 channel—and that this exponent is sharp for single-use comparisons with arbitrary quantum side information. For BB84 at error probability $10^{-3}$ per flip, it also proves that the uniformly mixed input uniquely maximizes coherent information for every block of up to 7,200 qubits (and 525,000 qubits at $10^{-4}$), leaving less than $10^{-209}$ bits per use of possible gain at any block length. Whether exact equality holds for unlimited block lengths remains open.

[Draft PDF](main.pdf) · [Source](main.tex) · [References](references.bib) · [Review and verification plan](REVIEW.md)

An independent AI referee reviewed the draft. The analytic results await Lean 4 verification. The [rational checker](../../attempts/bb84-channel-quantum-capacity/code/verify_bb84_audit.py) verifies the scalar tests in Section V.
