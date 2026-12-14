# Verification code

All scripts use the Python 3 standard library only (`decimal`, `fractions`, `itertools`, `math`).
Run each from any directory with `python3 -I <script>`; each script raises `AssertionError` if a certified claim fails.
Runtimes were measured on an Apple-silicon laptop.

## `ivl.py`

A small interval-arithmetic library on `decimal.Decimal` with 70 significant digits.
Addition, multiplication and division round outward. `exp` and `ln` use Decimal's correctly rounded functions and are then widened by `1e-45`.
`sin` and `cos` use Taylor series with an explicit remainder bound, and `pi` is enclosed.
Every interval printed in the paper is an outward-rounded enclosure produced by this library.

## `single_set_certificate.py` (about 20 s)

Certifies the finite computations behind Theorem 1, Lemma 8, Theorems 2 and 3 and Lemma 10. Output labels map to the paper as follows.

| Output label | Paper location |
|---|---|
| `Region IIIa` | Appendix A, "Certified computation on [2.22, 4.74]" (400 + 400 + 28 boxes) |
| `Region IIIb k_- in {0,1,3}` / `k_- = 2` | Appendix A, "The range v in [2.1, 2.22]" (240 v-boxes, at most 3 x 100 v_r-boxes each) |
| `Region II` | Proof of Theorem 1, case 2 < v < 2.1 (constants e, x, kappa, d, d(1+2 ln(2/d))) |
| `Region IV` | Proof of Theorem 1, case v >= 4.74, and Theorem 3 case (i) |
| `Case 3(iv)` | Theorem 3 case (iv) |
| `window` | Theorem 3 case (iii) |
| `remainder coefficient` | c(a) < 10 for a >= 1/20 and c(a) < 6 for a >= 1/10 (Lemma 9(b)) |
| `local comparison j<=2` / `j=3` | Gamma_j bounds in Theorem 2 (< 0.42) and Lemma 10 (< 0.76) |
| final block | remaining constants of Theorem 2 and Lemma 10 |

Recorded output:

```
Region IIIa  [2.22,2.986]: min M >= 1.536628e-06
Region IIIa  [3.014,4.74]: min M >= 1.525909e-06
Region IIIa  [2.986,3.014]: all non-zero candidates of Delta positive: True
CERTIFIED IIIa: M > 1.5e-6 > 20/4096^2 off the window, Delta >= 0 on the window
Region IIIb  k_- in {0,1,3}: Delta >= 0, M >= 5.904503e-03
Region IIIb  k_- = 2: min M >= 3.434303e-5
CERTIFIED IIIb: M > 1e-5
Region II: e <= 0.021645 (+2delta: 0.021647), 2pi^2 e <= 0.42730, c <= 1.30446
Region II: d <= 0.024943
Region II: d(1+2ln(2/d)) <= 0.243657 < 1/4
Case 3(iv), d <= 0.005: aD/(r^2 d) <= 0.439842 < 1/2
Case 3(iv), d in (0.005, d_max]: a(v-1) <= 1/4 - 1.2686e-04
Region IV at v=4.74: 1/4 - 3(v-1)/(2v^2) = 3.0711e-04
window: a in [0.124130, 0.125881] subset of [1/8-1/1024, 1/8+1/1024]
remainder coefficient at a = 1/20: 9.4027 < 10
remainder coefficient at a = 1/10: 5.4145 < 6
CERTIFIED: Region II, Region IV and Case 2/3 constants
local comparison j<=2: 0.4192 < 0.42
local comparison j=3: 0.7547 < 0.76
CERTIFIED: constants of the two-bit and near-balanced three-bit arguments
```

## `sanity_checks.py` (about 2 s)

Independent exact-rational checks, not needed for the proofs.
It enumerates all nonempty subsets of the cube for n <= 4 and checks W(A) <= a^2 + a/4. The equality cases are exactly the codimension-two and codimension-three subcubes (counts 0, 4, 20, 56).
It runs hill climbing for n = 5, ..., 8, which finds maximum a(v-1) = 1/4 exactly.
It also checks the noiseless counterexample a = 3/16 of Remark 1.

## `gaussian_bound.py` (under 1 s)

Encloses s = Q^{-1}(1/M) by bisection with a rigorous alternating-series evaluation of the Gaussian tail. It then encloses M g(1/M) with g(mu) = phi(s)^2 / mu.
For M = 16 it gives 3.872013 < 3.8721, the tangent slope g'(1/16) >= 2.1655 and the tangent value at 1/2 >= 1.1894 > 1/pi (Proposition 1).
For M = 32 it gives 5.072454 > 5 (Remark 2).

## `nr_seven_bit.py` (under 1 s)

Builds the Nordstrom–Robinson code as the Gray image of the octacode and checks its weight distribution. It shortens and punctures the code to a (14, 128, 5) code and forms the nearest-codeword quantizer, with ties broken toward the smallest index in sorted order.
It computes B exactly as a rational number, 620557597358746804348866732545/88396641372298783362027757568 = 7.0201490433..., and checks the window inequality B > 7(1 + rho^2/(6(1-rho^2))) at rho = 13/100 (Remark 3).

## Pass-2 referee checks (independent of the scripts above)

- `referee_exhaustive.c`: exhaustive integer check of Theorem 1 over **all** subsets for n <= 5 (2^32 sets for n = 5, about 18 s in C).
  Output: `n=5 equality=120 violations=0` (120 = 40 codimension-two + 80 codimension-three subcubes); n = 2, 3, 4 give 4, 20, 56 equality cases and no violations.
- `referee_boxes_float.py`: a re-implementation of the Appendix A box bounds written from the paper text (not from `single_set_certificate.py`), in double precision with 1e-12 conservative padding on every elementary value (the margins are 1e-6 to 1e-5, far above double-precision error). Output:
  `IIIa nb=400: left 1.536627e-06 right 1.525908e-06 window-positive True`; `IIIb k=2 grid 240x100: min M 3.434303e-05`; the 400x200 grid gives 4.61e-05, while a 60x120 grid is too coarse (negative lower bound), so the grid refinement is necessary.
