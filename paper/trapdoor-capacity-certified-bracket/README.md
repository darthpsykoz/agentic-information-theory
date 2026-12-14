# Certified Bounds on the Capacity of the Trapdoor Channel Without Feedback

**Plain-language summary:** In Blackwell's trapdoor channel, introduced in 1961, a box always holds one ball labelled 0 or 1. The sender drops in a new labelled ball, and one of the two balls in the box, chosen by a coin flip, falls out and is what the receiver sees. With feedback, the capacity of this channel is known exactly: it is the logarithm of the golden ratio, about 0.694 bits per use. Without feedback it has been unknown for 65 years, and the best published bounds placed it between 0.572 and 0.585 bits per use. This note shows that it lies between 0.5748757951 and 0.5749650010 bits per use, a window about 145 times narrower. Two simple facts make the upper bound computable. Given the inputs, the chance that the box holds a 1 halves its distance to the latest input at every use, whatever comes out. And if we pretend that the ball at the start of each 16-use window is unknown and arbitrary, the classical "compare the outputs to a test model" bound becomes a finite puzzle on 65,536 states, which a single table of numbers can certify in exact integer arithmetic. The lower bound comes from an explicit input whose next bit depends on the previous seven bits, evaluated with arithmetic that always rounds in the safe direction. A concurrent unreviewed computation, released a few weeks earlier and built on closely related ideas, reports a slightly higher ceiling and a higher floor. The exact capacity remains open.

## Files

- `main.tex` — standalone IEEEtran manuscript source.
- `references.bib` — BibTeX bibliography.
- `main.pdf` — compiled PDF.
- `REVIEW.md` — peer-review ledger, paper-to-verification map, primary-source log, and exact run commands.
- `code/` — certificate data and verification scripts (see `code/README.md` for exact commands):
  - `cert_k16.npz` — the window-16 dual certificate proposal (logits and potential) behind Theorem 1.
  - `referee_verify_upper.py` — integer-only verifier for Theorem 1 (integer Kraft enclosure, exact big-integer expected code lengths, exact rational maximum); `--own-h` recomputes the potential independently.
  - `certify_dual.py` (+ `window_dual.py`) — second, independently written verifier for Theorem 1 (decimal Kraft check, int64 exact recursion).
  - `referee_certify_lower.py` + `inputs.json` — outward-rounded Birch-type lower bound for the Markov inputs of orders 3–7 (Theorem 2, Table III).
  - `certify_lb.py` (+ `markov_lb.py`, `load_inputs.py`) — the original float64 lower-bound evaluation with an a-priori error budget (cross-check only; not the certificate).
  - `referee_test_upper_bruteforce.py`, `referee_test_lower_bruteforce.py` — brute-force exact checks of the two recursions.
