# High-Noise Capacity of the No-Consecutive-Ones Constrained Erasure and Binary Symmetric Channels

**Plain-language summary:** In magnetic and optical recording, and in some communication systems, the transmitted bit sequence may never contain two ones in a row. When such a constrained sequence is sent over a noisy channel that erases bits (the erasure channel) or flips them (the binary symmetric channel), nobody knows a formula for the capacity, the best possible rate of reliable communication. This paper settles how the capacity behaves when the channel is extremely noisy. Without the constraint, a channel that delivers a fraction t of useful signal has capacity proportional to t. The constraint then costs only an amount proportional to t to the power 5/3, with an explicit constant (about 0.316 for erasures and 0.286 for bit flips, in nats). The 5/3 law comes from a trade-off. Every pair of adjacent zeros, which the constraint makes unavoidable, makes the input slightly predictable. But if such pairs are rare, the input alternates 0101... for long stretches, and a receiver can predict the next output from distant past outputs. The best inputs are independent alternating stretches of length about t to the power -1/3. The paper shows that any nearly optimal input must look like this, so simple Markov inputs with short memory lose about 30% more. Inputs whose memory is a large multiple of t to the power -1/3 recover the capacity. Finally, on the erasure channel, feedback from the receiver removes essentially the whole cost of the constraint at high noise.

## Files

- `main.tex`: standalone IEEEtran manuscript source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: compiled PDF.
- `labels.json`: generated label numbers (from `scripts/check_papers.py --compile`).
- `REVIEW.md`: review ledger, paper-to-verification map, primary-source log.
- `code/`: certified (ball/exact arithmetic) evaluation of every printed constant, plus non-certified numerical illustrations; see `code/README.md`.
