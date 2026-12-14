# Verification code

Run from this directory with Python 3 (tested with Python 3.14.3, numpy 2.4.4).

| Script | Paper item | Dependencies | Runtime | Status |
|---|---|---|---|---|
| `verify_two_state_exact.py` | Lemma 1 (all algebraic identities, nonnegativity iff d <= D_c, fair flip emissions, rank-one observed edge matrices, BSC output = Markov law, joint factorization behind eq. (sphere)); closed forms of D_c; printed value D_c(1/4) = 0.0286 | Python 3 stdlib (`fractions`) | ~10 s | exact rational arithmetic, certified for the listed parameters (sqrt(rho) in {1/3, 1/2, 3/5, 2/3, 4/5}, d in {D_c/2, D_c}, all words with n <= 8) |
| `mc_random_coding.py` | Table II (Section VIII, simulation) | numpy | ~3 min | Monte Carlo, **not a proof**; seed 20261214, 4 batches of 4000 source words |
| `referee_independent_checks.py` | Second-pass referee: Lemma 1 (a)-(d), lag-j correlations and the D_c threshold at new rational parameters (sqrt(rho) in {1/4, 2/5, 3/4, 5/7, 7/8}, d in {D_c/3, 2D_c/3, D_c}, n <= 6); integer enclosure of D_c(1/4); float spot checks of Lemma 2(a),(b); three Table II rows recomputed with another seed and a different algorithm (direct ball recursion, no sphere identity) | numpy | ~2 min | Part 1-2 exact; Part 3 floating-point spot check; Part 4 Monte Carlo, **not a proof**. Output: `referee_independent_checks_output.txt` |

The general identities of Lemma 1 are proved by hand in the paper (they are polynomial identities in
sqrt(rho) and d); the script is a consistency check. No other printed constant in the paper is numerical:
all constants in Theorems 1-3, Proposition 1 and the lemmas are explicit formulas or existence statements.

Recorded outputs: `verify_two_state_exact_output.txt` and `mc_random_coding_output.txt`
(the latter is the source of Table II; numbers are printed to three decimals exactly as in the table).
