# Verification code

Run from this directory. Python 3.14 was used, with python-flint 0.9.0 and mpmath 1.3.0 installed in a scratch virtual environment (`pip install python-flint mpmath`).

| Script | Paper item | Dependencies | Runtime | Status |
|---|---|---|---|---|
| `certify_constants.py` | Tables I–II; Theorems 1 and 3 (all printed digits of J, J_s, a_*, c_*, lambda_*, a_s, c_s, ratios, c_s − c_*); proof of Theorem 1 (2J > c_*); Corollary 1 (ln2/2, cubic constant < 0.2935); Corollary 3 (kappa_32(1) < 0.3762 BEC, = 44273/126750 < 0.3493 BSC, K_1 < 22); Lemma 8 cross-check (0 < J_N − J < 1/(2N+1) for ten values of N); App. E | python-flint (arb), stdlib `fractions` | < 1 s | **certified**: 256-bit ball arithmetic, exact rationals for the BSC construction constant; every asserted comparison is rigorous |
| `numerics_illustrations.py` | Sec. VII-C (first-order BEC values of (C_0 − C_1)/t^{5/3}); Remark 3 (memory-budget thresholds b ≈ 20.74 / 20.32 and b = 34 optima) | mpmath | ~60 s | **numerical, NOT certified** (floating-point quadrature and golden-section search); not used in any proof |
| `referee_certify.py` | Independent re-certification (written from the paper's statements, not from `certify_constants.py`) of every printed constant in Tables I-II, Theorems 1 and 3, Corollaries 1 and 3, Lemma 8 and the integer range claims in the proof of Lemma 10 (v in [qL/4, 3qL/4], T <= q(M+L), 2w >= L/(8q)) for 1 <= N <= 60 and every admissible L <= 4000. J and J_s are re-derived from their power series; the BEC J_32 is computed without the antiderivative Phi_D | python-flint (arb), stdlib `fractions` | < 1 s | **certified**: 256-bit ball arithmetic and exact integers/rationals |
| `referee_numerics.py` | Independent floating-point re-computation of the non-certified Sec. VII-C values and Remark 3 thresholds | mpmath, scipy | ~10 s | **numerical, NOT certified**; reproduces all printed values |

Recorded outputs: `certify_constants.out`, `numerics_illustrations.out`, `referee_certify.out`, `referee_numerics.out`.

The closed forms behind the certified values are proved in the paper (Lemma 3(c) and App. A). For the BEC renewal constant J_32, the script uses the antiderivative Phi_D of D together with the series sum_n delta^{2n}/((4n+1)2n(2n−1)), delta = 1/65. It truncates the series after 60 terms and includes a rigorous tail bound.
