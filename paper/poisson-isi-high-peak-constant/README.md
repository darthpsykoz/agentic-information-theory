# The High-Peak-Power Capacity of the Two-Tap Poisson Channel with Intersymbol Interference

**Plain-language summary:** In optical links that count photons, and in molecular links that count molecules, the receiver sees a random Poisson count whose average follows the transmitted intensity. When the medium or the detector is slow, part of each pulse spills into the next time slot. The count then depends on the current input and on the previous one. This is intersymbol interference. Even for the simplest version, with two taps, nobody knows the capacity at any finite power. This note pins it down at high peak power, up to a term that vanishes as the power grows. Capacity grows like half the logarithm of the peak, plus a constant. The constant is given by the top eigenvalue of an explicit integral operator, and we compute it to six decimals with a computer calculation whose rounding errors are all controlled. A near-optimal transmitter sends a correlated random sequence, a Markov chain built from the operator's top eigenfunction. The matching upper bound comes from a receiver-side model that tracks the previous input by undoing the interference step by step and restarts this tracking periodically. A surprise is that the delayed tap always hurts. The two-tap channel is strictly worse at high power than the channel that keeps only its stronger tap: by about 0.54 nats when the taps are equal. In channels with Gaussian noise the opposite holds. The reason is that the interfering light adds its own shot noise but carries almost no useful information at high power.

## Files

- `main.tex` — standalone IEEEtran manuscript source.
- `references.bib` — BibTeX bibliography.
- `main.pdf` — compiled PDF.
- `REVIEW.md` — peer-review ledger, verification map and reproduction commands.
- `code/` — supplementary verification code. Run each script from inside `code/` with a Python that has `numpy` and `mpmath`, for example `python3 -I certify_table.py 8000 3`.
  - `certify_table.py` — prints the certified table of Proposition 2: Perron root, constant, and losses D1 and D2, all rounded outward. It uses the directed-rounding Collatz–Wielandt enclosure in `referee_rho_enclosure.py`. Output is in `certify_table_N8000_output.txt`; the run takes about 30–70 s.
  - `referee_rho_enclosure.py` — the directed-rounding (IEEE `nextafter`) enclosure of the Perron root, which is the certified computation of Appendix D. Run it standalone with `python3 -I referee_rho_enclosure.py 8000 3`.
  - `rho_cert.py` — an independent enclosure in mpmath interval arithmetic (80 bits), the cross-check in Appendix D. Run `python3 -I rho_cert.py 800`; output is in `rho_cert_N800_output.txt`, and the run takes about 1–2 min.
  - `markov_lb.py` — floating-point (not certified) Markov-genie rates at finite peak (Remark 3). Output is in `markov_lb_output.txt`.
  - `iid_constant.py` — floating-point (not certified) comparison of the best i.i.d. constant with the Markov constant (Remark 3). Output is in `iid_constant_output.txt`.
  - `referee_checks.py` — floating-point sanity checks (not certified) of the Poisson entropy bound, of the variance-stabilization quantity beta, of the slow decay of the normalizer (Remark 1), and of the symmetry of the Perron root. Output is in `referee_checks_output.txt`.
