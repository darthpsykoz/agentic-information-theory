# Improved Upper Bound on the Capacity of Random Multiple Access with Ternary Feedback

**Plain-language summary:** Many devices share one radio channel that is divided into time slots. If exactly one device transmits in a slot, its packet gets through; if two or more transmit at once, the packets collide and are lost. After each slot everyone hears only whether the slot was empty, a success, or a collision. New packets keep arriving at random. The question is how fast packets can arrive before any coordination scheme falls behind for good. The best known scheme handles about 0.4878 packets per slot, and since 1987 it has been known that no scheme can handle more than 0.5683. This paper lowers that ceiling to 0.551, the first improvement in nearly forty years. The proof imagines a helpful "genie" that tells the devices slightly more than the channel does: it counts packets region by region, stopping as soon as it has found two. This keeps the devices' knowledge in a simple form. We then attach to each unresolved region a carefully chosen "credit" that depends on its size. We show that, in every slot and whatever the devices do, the expected number of successes plus the change in total credit is at most 0.551. Adding this up over time bounds the long-run throughput of every possible scheme. The credits are explicit polynomials, and the infinitely many inequalities they must satisfy are checked by a computer using arithmetic that rigorously accounts for every rounding error. We also give evidence that this kind of genie cannot push the ceiling much below about 0.548.

## Files

- `main.tex` — standalone IEEEtran manuscript source.
- `references.bib` — BibTeX bibliography.
- `main.pdf` — compiled PDF.
- `REVIEW.md` — editorial ledger, paper-to-verification map, primary-source log and reproduction commands.
- `code/` — supplementary verification code (run from inside `code/`):
  - `certify_ball.py` — **primary certifier** for Theorem 2 (Arb ball arithmetic via python-flint; trusts no floating-point transcendental). Outputs: `certify_ball.main0551.out.txt` (PASS, c = 551/1000), `certify_ball.deg5_0553.out.txt` (PASS, the simpler certificate of Remark 4), `certify_ball.neg_psi2.out.txt` and `certify_ball.neg_c05505.out.txt` (negative controls, FAIL as intended).
  - `certify_float.py` — **second, independently written certifier** (numpy interval arithmetic with outward one-ulp widening; trusts numpy `exp`/`expm1`/`log` to 1e-13 relative). Output: `certify_float.out.txt`.
  - `consistency_test.py` — checks that a first-principles one-step drift lies inside the enclosures of `certify_float.py` at 4000 random points. Output: `consistency_test.out.txt`.
  - `genie_monte_carlo.py` — literal-Poisson-point simulation of the genie scan (feedback determination, drift means, random drift maxima). Output: `genie_monte_carlo.out.txt`.
  - `slack_scan.py` — pointwise floating-point evaluation of the slack of (F), (G1), (G2) for Remark 2 (not part of the proof). Output: `slack_scan.out.txt`.
  - `drift_search.py` — hill-climbing search for the largest exact one-slot drift without the shadow function (Section VI). Output: `drift_search.main.out.txt`.
  - `design_lp.py` — sampled linear program used to design the certificate and the beta scan of Remark 5. Output: `design_lp.out.txt`.
  - `leak_lp.py` — nonparametric stage-graph linear program behind Table IV. Output: `leak_lp.out.txt`.

## Reproduction

Python 3.14.3 on macOS arm64 was used. Dependencies: `python-flint` 0.9.0 (primary certifier), `numpy` 2.4.4, `scipy` 1.17.1 (LPs only).

```
cd code
python3 certify_ball.py main0551       # ~30 s; ends "ALL CONDITIONS CERTIFIED (main0551) ... C_RA <= 551/1000"
python3 certify_ball.py deg5_0553      # ~2 s;  ends "ALL CONDITIONS CERTIFIED (deg5_0553) ... C_RA <= 553/1000"
python3 certify_ball.py neg_psi2       # fails (AssertionError in (F) near x = 80), as intended
python3 certify_ball.py neg_c05505     # fails (AssertionError in (F) near x = 11.01), as intended
python3 certify_float.py               # ~11 s; ends "ALL CONDITIONS CERTIFIED ... C_RA <= 0.551"
python3 consistency_test.py            # ~3 s;  "OK: first-principles drift lies inside the certifier enclosure ..."
python3 genie_monte_carlo.py           # ~12 s; 0 feedback mismatches; max exact drift 0.551000 = c
python3 drift_search.py 7 main 1500    # a few minutes; "max drift found 0.55044 vs c 0.551"
python3 slack_scan.py                  # ~1 min; Remark 2 slack locations (F: x~0.109, G1: a~0.0275 b~6.1, G2: d->0 r~10.5)
python3 design_lp.py                   # ~1 min; beta scan 0.550788 ... 0.551712 and the certificate coefficients
python3 leak_lp.py                     # ~1 min; Table IV values
```

Only `certify_ball.py` (and, independently, `certify_float.py`) are part of the proof; the other scripts produce the numerical evidence labelled as such in the paper.
