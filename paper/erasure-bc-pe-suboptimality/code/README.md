# Verification code

Scripts reproducing every certified number and the computer-assisted steps of the paper. Run them from
this directory. Receiver `i` in `pe_dual_certificate.py` and `uncoded_first_converse.py` (0-based) is
receiver `i+1` in the paper; `rstar_symbolic.py` uses the paper's labels.

| Script | Paper item | Dependencies | Runtime | Status |
|---|---|---|---|---|
| `pe_dual_certificate.py` | Theorem 1 (dual feasibility on 95 laws, K = 4, 5, 6, plus a negative control), Table II, Remark 2 (K = 5), closed form of Theorem 2 | Python 3 stdlib (`fractions`) | < 1 s | exact rational, certified; table values outward-rounded |
| `rstar_symbolic.py` | Lemma 3 (positivity of R*, a_pi.R* <= 1 for all 24 pi), identity (6) of Theorem 1, gap formula (10) of Theorem 2, closed form of r_3 | python-flint (FLINT exact integer polynomials) | < 1 s | exact symbolic, certified (coefficient-sign test after the substitution of Appendix B) |
| `uncoded_first_converse.py` | Corollary 2 (values of Psi(R*)) | Python 3 stdlib | < 1 s | exact rational, outward-rounded |
| `pe_lp_float_check.py` | Remarks 2-3 (certificate equals LP optimum; no gap along 200 random directions) | numpy, scipy (HiGHS) | ~8 s | floating point, NOT certified |

Rounding: upper bounds on `t` are rounded up (`ROUND_CEILING`) and lower bounds on deficiencies and on
Psi are rounded down (`ROUND_FLOOR`) from exact rationals. The printed `alpha.R*` values are float
diagnostics only (`alpha` in the code is the vector gamma of the paper).

Theorem 1 itself is proved in the paper for all reception laws; the 95-law check is an independent
test of the transcription of Wang's constraints (6)-(11) and of the multipliers, not the proof.

## Recorded outputs (2026-12-14, Python 3.14)

```
$ python3 -I pe_dual_certificate.py
[A] Closed-form dual certificate: exact column-by-column dual feasibility
  PASSED on 95 reception laws (K = 4, 5, 6; independent, random correlated, exclusive)
[B] Critical vertex R* on the outer boundary and certified PE deficiencies (Table II)
  indep (1/5, 2/5, 3/5, 4/5)                       alpha.R* = 1.0007140972   t <= 0.9992865   deficiency >= 0.0713 %
  indep (1/5, 2/5, 2/5, 2/5)                       alpha.R* = 1.0002646022   t <= 0.9997355   deficiency >= 0.0264 %
  indep (17/20, 9/10, 93/100, 97/100)              alpha.R* = 1.0023949071   t <= 0.9976109   deficiency >= 0.2389 %
  indep (1/4, 9/10, 97/100, 98/100)                alpha.R* = 1.0019902116   t <= 0.9980138   deficiency >= 0.1986 %
  indep (4/5, 99/100, 499/500, 499/500)            alpha.R* = 1.0028875030   t <= 0.9971209   deficiency >= 0.2879 %
  indep (23/25, 197/200, 989/1000, 991/1000)       alpha.R* = 1.0109737501   t <= 0.9891454   deficiency >= 1.0854 %
  indep (0.99993049, 0.99998668, 0.99999141, 0.99999142) alpha.R* = 1.0130058574   t <= 0.9871612   deficiency >= 1.2838 %
  exclusive reception q = (16,3,2,2)/23            alpha.R* = 1.0130113598   t <= 0.9871558   deficiency >= 1.2844 %
  closed-form gap formula of Theorem 2 reproduces every certified value exactly
[C] K = 5: eps = (1/5, 2/5, 3/5, 4/5, 9/10)
  (R*,0) in outer bound; strictly positive point at mixing weight 1/10^4 has alpha.R = 1.00066028 > 1, deficiency >= 0.0659 %
ALL EXACT CHECKS PASSED

$ python3 -I uncoded_first_converse.py
eps = ['1/4', '9/10', '97/100', '49/50']: Psi(R*) = 1.0007697158 (rounded down);  uncoded-first threshold 1/Psi <= 0.999231;  deficiency >= 0.0769 %
eps = ['1/2', '19/20', '49/50', '99/100']: Psi(R*) = 1.0002812469 (rounded down);  uncoded-first threshold 1/Psi <= 0.999719;  deficiency >= 0.0281 %
eps = ['4/5', '99/100', '499/500', '499/500']: Psi(R*) = 1.0013712267 (rounded down);  uncoded-first threshold 1/Psi <= 0.998631;  deficiency >= 0.1369 %
eps = ['1/5', '2/5', '3/5', '4/5']: Psi(R*) = 0.9983231857 (rounded down);  uncoded-first threshold 1/Psi <= 1.001680;  deficiency >= -0.1680 %
Psi(R*) > 1 at eps = (1/4, 9/10, 97/100, 98/100) and (4/5, 99/100, 499/500, 499/500): EXACT

$ python3 -I rstar_symbolic.py      # python-flint 0.9.0 (scratch venv); excerpt, the full output lists all 24 permutations
r3 = e1 e2 (1-e3)^2 Q / (e3 p12^2), Q = p12 p123 + e2 (1-e1) p13: EXACT
(i)   r satisfies a_piA.r = a_piB.r = a_piC.r = a_piD.r: EXACT
(i)   r_1 > 0 on the region  [nonlinear factors: ['deg 2: 14 terms']]
(i)   r_2 > 0 on the region  [nonlinear factors: ['deg 2: 12 terms']]
(i)   r_3 > 0 on the region  [nonlinear factors: ['deg 5: 121 terms', 'deg 2: 14 terms']]
(i)   r_4 > 0 on the region  [nonlinear factors: ['deg 16: 4708 terms', 'deg 2: 12 terms', 'deg 3: 34 terms', 'deg 2: 14 terms', 'deg 3: 34 terms']]
(ii)  pi = (1, 3, 4, 2): a_pi.R* <= 1 certified (strictly)  [['deg 24: 19086 terms', 'deg 2: 12 terms', 'deg 2: 14 terms', 'deg 3: 34 terms', 'deg 3: 34 terms', 'deg 4: 69 terms', 'deg 2: 14 terms', 'deg 3: 34 terms']]
(ii)  pi = (2, 1, 3, 4): tight
(ii)  pi = (3, 1, 2, 4): tight
(ii)  pi = (3, 2, 1, 4): tight
(ii)  pi = (4, 2, 1, 3): tight
(iii) gamma.R* - 1 = e1(1-e2)e3^2 e4(1-e4)(e2-e1) R*_1 / (p1234 D p13 p134): EXACT
(iii') gamma = theta a_(3,2,1,4) + (1-theta) a_(4,2,1,3) + correction: EXACT
ALL SYMBOLIC CHECKS PASSED  (0.3 s)

$ python3 -I pe_lp_float_check.py   # numpy, scipy 1.18.1 (HiGHS); floating point, NOT a proof
eps=['1/5', '2/5', '3/5', '4/5']: HiGHS t = 0.999286412374, certified bound = 0.999286412374, diff = 1.1e-16
eps=['17/20', '9/10', '93/100', '97/100']: HiGHS t = 0.997610814743, certified bound = 0.997610814743, diff = -2.2e-16
eps=['1/4', '9/10', '97/100', '49/50']: HiGHS t = 0.998013741519, certified bound = 0.998013741519, diff = 1.1e-16
eps=['23/25', '197/200', '989/1000', '991/1000']: HiGHS t = 0.989145365907, certified bound = 0.989145365907, diff = 1.1e-16
200 random nonnegative directions at eps=(1/5,2/5,3/5,4/5): min t_relaxed/t_outer = 1.000000000000
```

## Independent Pass-2 referee checks (`referee_pass2/`, 2026-12-14)

Written from scratch by the Pass-2 referee from the published form of the constraints (Wang 2012, eqs. (8)-(11)),
without reusing the scripts above. Receivers use the paper's 1-based labels.

| Script | Paper item | Dependencies | Runtime | What it checks |
|---|---|---|---|---|
| `referee_dual_check.py` | Theorem 1 | stdlib (`fractions`) | ~2 s | Builds every primal constraint, weights it with the paper's multipliers, and checks that every variable coefficient of the weighted sum is >= 0, the R-coefficient is gamma and the right side is 1, on 245 laws (K = 4, 5, 6; independent; random correlated with 0 %, 50 %, 80 % zero masses; edge laws with p(1) = 0, p(2) = 0, p(2,3,4) = D). Negative controls (gamma_1 raised by 0.1 %, or mu_{12,2} lowered) fail as they must. |
| `referee_identities.py` | Lemma 3 (relation, closed form of r_3), identity (6), gap formula (10) | sympy | ~4 s | Solves the four facet equations symbolically and checks the identities by exact cancellation. |
| `referee_lemma3_expand.py` | Lemma 3 (the 20 non-tight permutations) | sympy | ~80 s | For each permutation, cancels a_{piA}.r - a_pi.r, homogenizes, substitutes e_i = x_1+...+x_i, 1 = x_1+...+x_5, and expands the whole numerator (no factoring; up to 21,682 terms) and each denominator factor; checks that every coefficient has one sign and that the signs agree. Output: `ALL 20 OK`; the four critical permutations are the only identically tight ones. |
| `referee_table_check.py` | Table II, Corollary 2, K = 5 remark | stdlib | < 1 s | Recomputes R*, max_pi a_pi.R* = 1, gamma.R*, Psi(R*) exactly and rounds outward; all printed values reproduced. The K = 5 point has max_pi a_pi.R < 1, so its deficiency bound can be sharpened to 0.0705 %; the printed 0.0659 % (which uses t_out >= 1) is valid. |

Run: `python3 -I referee_pass2/referee_dual_check.py`, `python3 -I referee_pass2/referee_table_check.py`,
and the two sympy scripts with any Python that has sympy installed (sympy 1.14.0 was used).
