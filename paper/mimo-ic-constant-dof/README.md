# A Convex-Hull Formula for the Degrees of Freedom of the K-User MIMO Interference Channel with Constant Coefficients

**Plain-language summary:** In a wireless network where K transmitter-receiver pairs share the air, each with M transmit and N receive antennas, every receiver hears interference from all the other transmitters. The degrees of freedom count how many interference-free data streams the network supports when the signal is very strong. If the channels change over time, it has long been known that interference alignment lets every user keep half of its streams. When the channels are fixed, earlier work of Wang, Sun and Jafar and of Liu and Yang found the answer in closed form for many antenna configurations, but only after a normalization that lets the antenna numbers grow, or for antenna ratios produced by their proof constructions. This paper gives the answer for every number of users and every antenna configuration, for almost every fixed channel, with no normalization. Each transmitter picks a subspace of its signal space so that, at every other receiver, the interference it causes fits into a small subspace. The answer is read off the lower convex envelope of all the dimension pairs that such alignment can achieve. The upper bound uses an entropy inequality of Anantharam, Jog and Nair that unifies the Brascamp-Lieb and entropy power inequalities. The scheme is linear zero-forcing at the corners of the envelope and self-similar, fractal-like signaling along its edges, analyzed with Hochman's theorem on self-similar measures. One consequence is that splitting every antenna into a separate single-antenna user is optimal whenever M/N + N/M is at most K - 1, for every K; this includes configurations no earlier method covered, such as four users with 11 and 21 antennas. Another is that values previously known only after normalization, such as 400/29 streams per user for four users with 19 transmit and 50 receive antennas, are the exact values for the channel itself.

## Main results

1. **Theorem 1 (main).** For every K >= 2 and all M, N, the sum DoF equals K d for almost every constant complex channel, where d = max{x : x + f(x) <= N} and f is the lower convex envelope of the generically attainable (input, interference) dimension pairs. The upper bound holds whenever the cross links avoid a proper algebraic set.
2. **Corollary 1.** d = MN/(M+N) whenever M/N + N/M <= K - 1. This is the whole Wang-Sun-Jafar "Regime 2", for every K; earlier genie-chain/genie-tree results covered only explicit or recursively generated ratio sets (Table II counts what was left).
3. **Corollaries 2-4.** The formula recovers the two-user result. In certified ranges it gives the three-user Wang-Gou-Jafar values and the Regime-1 Wang-Sun-Jafar / Liu-Yang values without spatial extension.
4. **Proposition 3.** Attainability is decided by the rank of an explicit Jacobian, which yields two-sided certificates in exact arithmetic (Table III).

## Files

- `main.tex`: standalone IEEEtran manuscript source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: compiled PDF.
- `REVIEW.md`: review ledger, paper-to-Lean map and source log.
- `code/certify_hull.py`: exact-arithmetic certification of Table III and Corollaries 3-4 (`--ly`, `--window` compare with the Liu-Yang quantity bound).
- `code/liu_yang_q.py`: decides membership of Regime-2 antenna ratios in the Liu-Yang set Q (exact integer search) and counts the configurations covered by no earlier result (Table II).
- `code/referee_crosscheck.py`: independent Pass-2 referee recomputation.

## Status

Draft after the Pass-3 revision (positioning against Liu-Yang 2016 and Wang-Sun-Jafar 2016 completed; citation crawl done). Lean formalization is pending. See `REVIEW.md`.

## Build

`tectonic -X compile main.tex`
