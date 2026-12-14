# Verification code

These scripts certify the numerical constants printed in the paper. Run them from this directory. Neither script verifies the analytic proofs: they certify finite computations only.

| Script | Paper item | Dependencies | Runtime | Status |
|---|---|---|---|---|
| `delta_certificate.py` | Proposition 1 (the constant Delta), Appendix C, and every constant printed in Secs. I and III (t0, Delta in bits, Delta/gamma, gamma - Delta, 1 - e^-2, 1 - e^-1), and the calibration identity Delta[e^-t] = gamma (Proposition 2(a)) as a cross-check | python-flint >= 0.9 (Arb ball arithmetic) | < 1 s | rigorous interval arithmetic; certified |
| `delta_rational_certificate.py` | Appendix C, second independent route: 0.0528 < Delta < 0.0530 | Python 3 standard library | ~1.5 s | exact rational arithmetic; certified |
| `referee_pass2_certificate.py` | Pass-2 referee: third independent route for every printed constant (t0, Delta, Delta/ln 2, Delta/gamma, gamma - Delta, 1 - e^-2, the rounded values 0.797 and 0.0763) | mpmath (interval context `iv`) | < 1 s | rigorous interval arithmetic; certified |
| `referee_cone_symbolic.py` | Appendix D (cone-bound expansion): exact symbolic check of p(Bz), w_2, e and lim (j_n - L_n) = U | sympy | ~10 s | exact symbolic algebra |
| `referee_cone_expansion_check.py` | Appendix D, closing remark: j_n - L_n from the exact law of S at n = 1000, 4000, 16000 for (P, eps) = (1, 0.1), (3, 0.7), (0.5, 0.01), Richardson-extrapolated in n^{-1/2} | mpmath | ~20 s | high-precision numerics; a sanity check, not a proof |

Proposition numbers refer to the compiled PDF (`../labels.json` gives the exact mapping).

`delta_certificate.py` needs `python-flint`. It is not part of the standard library. Install it in a virtual environment, e.g. `python3 -m venv venv && venv/bin/pip install python-flint`, and run the script with that interpreter. The recorded run used python-flint 0.9.0 and Python 3.14.3.

Every printed inequality is checked by an `arb` comparison. Such a comparison is true only if the entire ball lies on the claimed side, so the printed lower bounds are rounded down and the upper bounds up.

## Commands and recorded outputs (2026-12-14)

```
$ <venv>/bin/python -I delta_certificate.py
t0 in [0.79681213002002004616152093793758012 +/- 8.95e-37]
Delta (closed form)  in [0.0529022638891214690532130909249 +/- 4.39e-32]
Delta (two pieces)   in [0.0529022638891214690532130909249 +/- 4.39e-32]
Delta (quadrature)   in [ [0.05290226388912146905321309 +/- 9.25e-28] , [0.05290226388912146905321309 +/- 9.25e-28] ]
Ein(1) - E_1(1)      in [0.577215664901532860606512090082 +/- 4.03e-31]   gamma = [0.577215664901532860606512090082 +/- 4.03e-31]
functional at e^-t   in [0.5772156649015328606065121 +/- 9.93e-27]
Delta / ln 2         in [0.076321833764634830125 +/- 4.89e-22]
Delta / gamma        in [0.091650776487755332900 +/- 2.72e-23]
1 - e^-2             in [0.86466471676338730811 +/- 4.00e-21]
1 - e^-1             in [0.63212055882855767840 +/- 4.48e-21]
ALL CERTIFIED: 0.05290 < Delta < 0.05291 (in particular Delta > 0.0529); 0.79681 < t0 < 0.79682; 0.07632 < Delta/ln2 < 0.07633; 0.0916 < Delta/gamma < 0.0917; 1-e^-2 < 0.8647; 1-e^-1 > 0.6321; 0.5243 < gamma - Delta < 0.5244

$ python3 -I delta_rational_certificate.py
Delta in [52840048461, 52964598999] x 1e-12
CERTIFIED (exact rational arithmetic): 0.0528 < Delta < 0.0530
```

Pass-2 referee runs (2026-12-14, mpmath 1.3.0, sympy, Python 3.14):

```
$ <venv>/bin/python -I referee_pass2_certificate.py
t0      = [0.7968121300200199375041166, 0.796812130020020048526419]
Delta   = [0.05290226388912075324525692, 0.05290226388912226404898281]
...
ALL PRINTED CONSTANTS CERTIFIED (mpmath interval arithmetic, outward rounding)

$ <venv>/bin/python -I referee_cone_symbolic.py
Appendix D algebra verified: lim (j_n - L_n) = U(P, eps) exactly.

$ <venv>/bin/python -I referee_cone_expansion_check.py
P=1.0 eps=0.1  ... extrapolated = 1.002405357, diff from U = -5.77e-5
P=3.0 eps=0.7  ... extrapolated = 0.7317644216, diff from U = -2.89e-5
P=0.5 eps=0.01 ... extrapolated = 2.046313558, diff from U = 0.00029
```
