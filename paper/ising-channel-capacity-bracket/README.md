# Certified Bounds on the Capacity of the Ising Channel and a Correction to a Published Lower Bound

**Plain-language summary:** In the binary Ising channel, a toy model of magnetic recording introduced by Berger and Bonomi in 1990, an input bit gets through unchanged when it equals the previous bit and is replaced by a coin flip otherwise. Its capacity with feedback is known exactly, but its capacity without feedback is not. This note shows that the capacity without feedback lies between 0.5441143 and 0.5448162 bits per channel use, a window of width about 0.0007. The upper bound comes from comparing the channel's outputs with an order-10 Markov "test" model. Because the channel's memory is just the previous input bit, the bound becomes a longest-average-cycle problem on a finite graph of input patterns, and a single table of numbers on that graph certifies it. The lower bound comes from an explicit order-8 Markov input. Both bounds are checked in exact rational arithmetic. The bracket also corrects the literature. A published 2021 upper-bound theorem is actually slightly stronger (0.5480) than the 0.5482 reported with it. A published 2017 lower-bound theorem is false for Markov inputs of order three or more. An explicit order-3 input makes its formula give 0.5655, more than the true capacity. As a result, the value 0.5451 often quoted as a lower bound is invalid. The faulty step uses a conditional independence that holds only for first-order inputs, so the first-order case of that theorem is still correct.

## Files

- `main.tex` — standalone IEEEtran manuscript source.
- `references.bib` — BibTeX bibliography.
- `main.pdf` — compiled PDF.
- `REVIEW.md` — peer-review ledger and verification map.
- `code/` — certified verification scripts and certificate data (see `REVIEW.md` for exact commands and runtimes):
  - `referee_verify_exact.py` — exact rational certificate checker for the upper bound (Theorem 1).
  - `verify_upper.py` (+ `ising_core.py`) — second, independent directed-rounding Decimal checker; `run_lp_dual.py` — cutting-plane LP that produced the kernels.
  - `referee_markov.py` — exact Birch lower bound (Theorem 2) and floating-point Birch brackets; `markov_input.py` — kernel search and float Birch brackets.
  - `hspks_thm8_check.py` — exact feasibility and objective enclosure for Theorem 8 of Huleihel et al. (Proposition 1); `slsqp_thm8.py` — floating-point minimization of the same objective.
  - `referee_sr_counterexample.py` — exact evaluation of the Sharov–Roth quantity for explicit chains (Proposition 2).
  - `isw_first_order.py` — floating-point evaluation of the first-order Markov lower bound of Iyengar–Siegel–Wolf (prior-art value 0.5111 quoted in Section I).
  - `referee_bruteforce.py`, `check_bruteforce.py` — brute-force checks of the de Bruijn walk decomposition.
  - `referee2_upper_indep.py`, `referee2_lower_indep.py`, `referee2_sr_indep.py` — Round-2 referee re-implementations (upper certificate with Decimal-ln trusted base; float Birch bound; float SR quantity).
  - `cert/` — kernels: `Lq_m{3..10}.npy` (test kernels), `K8sym.npy` (order-8 input), `K_sr_*.npy` (auxiliary inputs).
