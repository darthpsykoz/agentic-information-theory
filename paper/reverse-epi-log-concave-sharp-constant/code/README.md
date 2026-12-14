# Verification code

These scripts reproduce the exact-arithmetic computations behind the paper. Run them from this directory.

| Script | Paper item | Dependencies | Runtime | Status |
|---|---|---|---|---|
| `reverse_epi_certificate.py` | Lemma 10 (polynomial certificate), Table III | Python 3 stdlib | < 0.1 s | exact rational, certified |
| `referee_certificate.py` | Lemma 10, independent re-check (interpolation, triangle + 13 boxes) | Python 3 stdlib | 0.2 s | exact rational, certified |
| `referee2_certificate.py` | Lemma 10, third check (sympy expansion, 7-piece split) | sympy, numpy | 0.6 s | exact rational Bernstein coefficients; the float grid lines it also prints are diagnostics only |
| `scalar_constants_check.py` | every scalar constant in Secs. IV–VI and App. C | Python 3 stdlib | < 0.1 s | exact rational, certified |
| `three_summand_bound.py` | Proposition 3, enclosure of (16/3) exp(-sqrt(e) E1(1/2)) | Python 3 stdlib | < 0.1 s | exact rational with explicit remainders, certified |
| `referee3_three_summand.py` | Proposition 3 closed form (50-digit quadrature), Remark on 2.13116 | mpmath | ~50 s | high-precision floating point, NOT certified |

Lemma numbers refer to the compiled PDF (`labels.json` gives the exact mapping). Part (d) of `referee3_three_summand.py` concerns a higher-dimensional question not treated in the paper. Ignore it.

## Commands and recorded outputs (2026-12-13, Python 3.14.3; sympy 1.14.0, mpmath 1.3.0 in a scratch venv; re-run in the Pass-2 referee audit with identical results, except that `three_summand_bound.py` now prints outward-rounded endpoints)

```
$ python3 -I reverse_epi_certificate.py
x <= y <= h (9, 7) 80 8287273992513519/500000000000000000
y <= x <= h (9, 4) 50 243/10000
h <= y (4, 7) 40 8287273992513519/500000000000000000

$ python3 -I referee_certificate.py
degree of Pn in (y, x): (4, 7)
Pn(0,0) = 0
quadratic part at origin (yy, yx, xx): 8/9 -4/3 8/9 linear: 0 0
triangle y+x<=27/100: degrees (9, 11) min Bernstein coeff of Pn/u^2 = 15847720697253519/11000000000000000000 0.0014407018815685018
rest of [0,5/4]x[0,27/100]: 13 boxes, min Bernstein coeff = 29022840809946777270247/11596411699200000000000000 0.002502743224608779
CERTIFIED: Pn > 0 on [0,5/4]x[0,27/100] minus origin;  0.2s

$ <venv>/bin/python -I referee2_certificate.py
constant, linear terms: 0 0 0
quadratic part  a*y^2 + b*y*x + c*x^2 : [8/9, -4/3, 8/9]  disc b^2-4ac = -112/81
tri x<=y<=1/5                deg=(9, 7) min Bernstein coeff = 0.0105489
tri y<=x<=1/5                deg=(9, 4) min Bernstein coeff = 0.0133333
y in[0,1/5], x in[1/5,k]     deg=(4, 7) min Bernstein coeff = 0.0141739
y in[1/5,1/2], x in[0,k]     deg=(4, 7) min Bernstein coeff = 0.00882753
y in[1/2,3/4], x in[0,k]     deg=(4, 7) min Bernstein coeff = 0.0459549
y in[3/4,1], x in[0,k]       deg=(4, 7) min Bernstein coeff = 0.102139
y in[1,5/4], x in[0,k]       deg=(4, 7) min Bernstein coeff = 0.165311
ALL BERNSTEIN COEFFICIENTS POSITIVE: True
min over grid of gap(3)/(y^2+x^2): 0.006590919186685069      (float diagnostic, not part of the certificate)
min over grid of P/(y^2+x^2): 0.1146669643455085             (float diagnostic)
max RHS slope in log s (L^2-1)/(4L) = 145/816 0.17769607843137256

$ python3 -I scalar_constants_check.py
e in [ 2.7182815255731922 , 2.718287037037037 ],  1-2/e < 0.2647058823529412
large-ratio bound at r = 9/4: e^2/4 * 17689/16393 < 1.995825925699994
identities (r^2+r+1)^2 = (r+1)^2(r^2+1)+r^2 and 9(r^2-2L^2+1) = (7r-1)(r-1): ok
Gini-entropy constants: ok
max (L^2-1)/(4L) = 145/816 ; 1 - slope = 671/816 = 0.8223039215686274
box bounds: full region 46.393373842592595 < 47;  [0,k]^2 12.34453013 < 13
near-equality constants: ok (max <= 13.77 sqrt(eps), eta_X < 25 eps, b^2 - 1 < 5 eps)
ALL SCALAR CHECKS PASSED

$ python3 -I three_summand_bound.py
E1(1/2) in [0.559773594776160, 0.559773594776161]
sqrt(e) E1(1/2) in [0.922910632483730, 0.922910632483731]
c3 in [2.119257520344, 2.119257520345]  (outward-rounded)
CERTIFIED: 2.1192 < c3 < 2.1193

$ <venv>/bin/python -I referee3_three_summand.py   (excerpt)
    h(S3) quadrature = 1.924839044878025384418039555
    h(S3) closed     = 1.924839044878025384418039555
    ratio quadrature = 2.1192575203448210635  closed = 2.1192575203448210635
    best on 0.01-grid: a = 0.84, ratio = 2.13116461797
```

The exact enclosure endpoints of `three_summand_bound.py` are 2.11925752034482085... and 2.11925752034482120...; the printed interval is rounded outward (lower endpoint down, upper endpoint up).

The certificates only establish the finite polynomial and scalar steps. The analytic arguments are proved in the paper and are not machine-checked.
