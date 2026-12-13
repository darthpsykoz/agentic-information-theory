# A Convex-Hull Formula for the Degrees of Freedom of the K-User MIMO Interference Channel with Constant Coefficients

**Plain-language summary:** In a wireless network where K transmitter-receiver pairs share the air, each with M transmit and N receive antennas, every receiver hears interference from all the other transmitters. The degrees of freedom count how many interference-free data streams the network supports when the signal is very strong. If the channels change over time, it has long been known that interference alignment lets every user keep half of its streams. When the channels are fixed, the exact answer had been known only for two or three users or for special antenna ratios; for four or more users, earlier work determined it only after a normalization that lets the antenna numbers grow, or for part of the range of antenna ratios. This paper gives the answer for every number of users and every antenna configuration, for almost every fixed channel. Each transmitter picks a subspace of its signal space so that, at every other receiver, the interference it causes fits into a small subspace. The answer is read off the lower convex envelope of all the dimension pairs that such alignment can achieve. The upper bound uses an entropy inequality of Anantharam, Jog and Nair that unifies the Brascamp-Lieb and entropy power inequalities. The scheme is linear zero-forcing at the corners of the envelope and self-similar, fractal-like signaling along its edges, analyzed with Hochman's theorem on self-similar measures. One consequence is that splitting every antenna into a separate single-antenna user is optimal whenever M/N + N/M is at most K - 1, which settles a conjecture of Wang, Sun and Jafar in that regime. Other consequences are exact values that were previously known only after that normalization, for example 400/29 streams per user for four users with 19 transmit and 50 receive antennas.

## Main results

1. **Theorem 1 (main).** For every K >= 2 and all M, N, the sum DoF equals K d for almost every constant complex channel, where d = max{x : x + f(x) <= N} and f is the lower convex envelope of the generically attainable (input, interference) dimension pairs. The upper bound holds whenever the cross links avoid a proper algebraic set.
2. **Corollary 1.** d = MN/(M+N) whenever M/N + N/M <= K - 1. This is the whole Wang-Sun-Jafar "Regime 2", for every K.
3. **Corollaries 2-4.** The formula recovers the two-user result. In certified ranges it gives the three-user Wang-Gou-Jafar values and the Wang-Sun-Jafar small-ratio values without spatial extension.
4. **Proposition 3.** Attainability is decided by the rank of an explicit Jacobian, which yields two-sided certificates in exact arithmetic (Table II).

## Files

- `main.tex`: standalone IEEEtran manuscript source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: compiled PDF.
- `REVIEW.md`: review ledger, paper-to-Lean map and source log.
- `code/certify_hull.py`: exact-arithmetic certification of Table II and Corollaries 3-4.

## Status

Draft, after a Pass-2 fresh-context referee round (major revision: prior-art positioning against Liu-Yang 2016 genie trees added). Lean formalization is pending. See `REVIEW.md`.

## Build

`tectonic -X compile main.tex`
