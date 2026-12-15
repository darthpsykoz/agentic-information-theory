# The Hashing Gap of Low-Noise Qubit Pauli Channels

**Plain-language summary:** A standard way to send quantum information through weak noise is called hashing. Could processing many qubits together improve the rate? The draft bounds any improvement by a quantity that shrinks faster than every power of the error probability. For independent bit and phase flips with probability one in a thousand each, it also proves that the usual uniformly mixed input uniquely maximizes coherent information for every block of up to 7,200 qubits. Equality for unlimited block length remains open.

[Draft PDF](main.pdf) · [Source](main.tex) · [References](references.bib) · [Review and verification plan](REVIEW.md)

An independent AI referee reviewed the draft. The analytic results await Lean 4 verification. The [rational checker](../../attempts/bb84-channel-quantum-capacity/code/verify_bb84_audit.py) verifies the scalar tests in Section V.
