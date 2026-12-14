# Verification code

These scripts reproduce every finite computation in the paper. Run them from this directory.

**Dependencies.** Python 3 (tested with 3.14.3), `sympy` 1.14.0 and `mpmath` 1.3.0. No other packages are needed; `python-flint` is not used.

| Script | Paper item | Runtime | Status |
|---|---|---|---|
| `certify_trial.py` | Lemma 7(a)–(e); constant 0.42 in Lemma 11; Proposition 1, eq. (10); Theorem 2 (enclosure and outward rounding); the bound c* ≤ 1/(2J(v)²) < 0.954175 used in Appendix A | about 10 s | exact rational arithmetic, plus `mpmath.iv` intervals for π and trigonometric values; certified |
| `certify_scale_localization.py` | Lemma 7(f)–(g); the scalar constants of Lemma 9, Lemma 11, Lemma 12, Proposition 2 and Theorem 3 | about 25 s | exact rational arithmetic; polynomial sign conditions decided with sympy Sturm root counting; certified |
| `certify_imbalance.py` | Lemma 8 (Appendix A): 946 boxes on [1.05, 1.17] and 188 boxes on [1.17, 4.6] | about 1 s | exact rational decisions with `mpmath.iv` constants; certified |
| `referee2_trial.py` | Pass-2 referee, independent: Lemma 7(a)–(e), J(v), residual (exact Taylor-shift bound on 512 pieces: 1.1360e-47), trace remainder, cap constants, ‖W−v‖, Theorem 2 endpoints and 92 places | about 1 s | python-flint (`fmpq_poly`, `fmpz_poly.complex_roots`, `arb`, `acb.integral`); certified |
| `referee2_scales.py` | Pass-2 referee, independent: Lemma 7(f)–(g) and all scalar chains of Lemmas 9, 11, 12, Prop. 2, Thm. 3 | about 2 s | exact Taylor-shift bounds on subintervals + `arb`; certified |
| `referee2_imbalance.py` | Pass-2 referee, independent: Lemma 8 by adaptive bisection (1051 boxes) | about 25 s | `arb` constants, exact rational decisions; certified |
| `search_trial.py` | how the trial density was found (Appendix B) | about 20 s for `N = 21` | floating-point Newton search; **NOT a certificate** |
| `trial_degree42.txt` | the coefficients n_0, …, n_21 of the trial polynomial (integers over 10^60) | — | data |

Lemma and equation numbers refer to the compiled PDF; `labels.json` in the parent directory gives the mapping.

## Commands and recorded outputs (2026-12-14)

```
$ python3 -I certify_trial.py
max Bernstein coeff of p' on [0,1]                      0.0
r                                                       0.6293964539632583
J(v)                                                    0.72388754800357217322167350989820032428773914670992670459151124390671297723536422424847762674092726901242509988
   (note: this print converts the exact rational at 50 digits; only its first ~50 digits are meaningful.
    The exact value is 0.7238875480035721732216735098982003242877391467099259887165929796905893906...)
rigorous sup|residual| on support (Bernstein, depth 3)  1.1469743568376518e-47
scanned max|residual| (diagnostic)                      1.13430191861807628...e-47
||v+xv'||                                               1.106013569859482
trace remainder                                         0.009706294368823774
||u - v||_2 <                                           1.4e-46
j - J(v) <= 4 L EPS^2/kappa =                           1.8892857142857144e-93
certified decimal places (floor agreement)              92
certified digits                                        0.95417446932176931336638884615398602205754143258301781243332284997936878538759931430950412509
outward-rounded lower end (94 places)                   0.9541744693217693133663888461539860220575414325830178124333228499793687853875993143095041250923
outward-rounded upper end (94 places)                   0.9541744693217693133663888461539860220575414325830178124333228499793687853875993143095041250974
width of enclosure                                      4.980630482724854e-93
cap constant c+(Pb+q/b)/2                               0.7033577909713209
||W-v|| upper                                           0.0029705543494130842
ALL ASSERTIONS PASSED

$ python3 -I certify_scale_localization.py
||D||^2 = 0.5899619884828783
min over w' of slope - (.589 + .3(w'-1)) = 0.00010684714524377713
max over w' of projection error = 0.025179712826948756
max gap on e in [0,1/40] = 0.0008534973238816353
max support-length bound over e grid = 1.7774052217365377
cos(2 pi .73/2.06) in [-0.60976918673405422275930965535055619, -0.60976918673405422275930965534927429]
(f*g*g)(.73) <= 0.3193680677025226
e^2 margin 0.084  a^2+b^2 coeff 0.12475  cross 0.108
multiplier bound 2382.265487559423 ; transfer costs negligible
||F - v|| < 0.0897322701701003
iteration contraction factor <= 0.19109097979872225
ALL ASSERTIONS PASSED

$ python3 -I certify_imbalance.py
certified boxes: near 946  far 188
Imbalance exclusion t in [1.05, 4.6] CERTIFIED (with witness 0.954187)

$ python3 -I search_trial.py 21      (writes trial_degree42.txt; output identical to the shipped file)
iter 3: max|eq| = 1.1163e-84  sup|R| ~ 1.1343e-47  J = 0.72388754800357217322167350989820032428773914670993
```

## What the certificates establish

They establish only the finite statements listed in Lemma 7 and Lemma 8, the scalar constants used in the proofs, and the decimal decision of Theorem 2. The analytic arguments (attainment, the Euler–Lagrange equations, localization, the trace estimate, the scale test, and the rearrangement step through Burchard's theorem) are proved in the paper. They are not machine-checked, and a Lean 4 formalization is pending.

The floating-point lines labelled "diagnostic", the grid maximum of the support-length bound, and the float prints of exact quantities play no role in the decisions. Every `assert` is an exact rational comparison, a comparison of exact rationals with interval endpoints, or a Sturm root count.

## Pass-2 referee re-certification (2026-12-14)

Run with python-flint 0.9.0 (`python3 -I referee2_trial.py`, `referee2_scales.py`, `referee2_imbalance.py`). These share no code with the `certify_*.py` scripts and use different decision procedures. Key outputs: sup|residual| ≤ 1.13604e-47; trace remainder 0.0097063; cap constant 0.70335779097 (margin 2.1e-7); max gap 0.00085350 < 0.00086; slope margin ≥ 1.0685e-4; projection error ≤ 0.0251797; ‖D‖² = 0.589962; multiplier sup |yD'(y/s)|/s² ≤ 1.561 (the paper's 2400 is valid but loose); contraction ≤ 0.191091; κ margin 0.4236 > 0.42; imbalance excluded on [1.05, 4.6] with 1051 adaptive boxes (1043 using Step 6); printed 94-place endpoints of Theorem 2 are outward and 92 places certified.
