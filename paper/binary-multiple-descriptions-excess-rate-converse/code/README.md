# Verification code

Run from this directory. Paper item numbers refer to the compiled `main.pdf` (see `../labels.json`).

| Script | Paper item | Dependencies | Runtime | Status |
|---|---|---|---|---|
| `certify_constants.py` | every printed constant; identities of Lemmas 7 and 9 and of Proposition 1; constants 0.2359, 0.4238, 0.0987, 45.47 in Lemma 8; Table II (both columns) | mpmath (interval arithmetic `iv`, 40 digits), stdlib `fractions` | < 2 s | exact arithmetic in Q(sqrt 2) and enumeration; mpmath interval enclosures with outward rounding (lower bounds rounded down, upper bounds up). Certified. The last line (`[float]`, the 1.33-1.37 ratio quoted in Sec. I-C) is floating point and only a diagnostic |
| `referee_pass2_checks.py` | independent Pass-2 re-check: printed constants, Lemma 8 constants (exact values and rounded composition), F(s,s)=kappa, Lemma 7 cubic identity, Lemma 9 (i) enumeration and parametrisation identities, Proposition 1 moments, Table II recomputed from scratch | mpmath (`iv`, 40 digits) | < 10 s | written independently of `certify_constants.py`; certified comparisons with outward rounding. Ends with `ALL OK` |
| `remark_numerics.py` | Remark 2 (local EGC/ZB coefficients at d = 0.1, 0.3) and Remark 3 (DSBS(s^2) symmetric split, tangent-plane check, energy) | numpy, scipy | about 2 min | floating point, multi-start local optimisation. NOT a proof; supports the two remarks only |

Recorded outputs: `certify_constants.out`, `remark_numerics.out`, `referee_pass2_checks.out` (2026-12-14, Python 3.14; mpmath 1.3.0 in the project virtual environment).

```
python3 -I certify_constants.py   > certify_constants.out   # ends with CERTIFIED
python3 -I remark_numerics.py     > remark_numerics.out
python3 -I referee_pass2_checks.py > referee_pass2_checks.out   # ends with ALL OK
```

What `certify_constants.py` certifies:

- **Exact identities** in Q(sqrt 2): `1-s^2=2s`, `k(1+s)=1`, `1-2q=s`, `2q(1-q)=s`, `(1-q)^2=1/2`, `s^2=2q^2`, `1/2-s-q^2=0`, `(1+s)/(1-s)=1+sqrt2`, `-1+4q+2qs=s`, and `1/(2K)+s^2 ln2/4 = 1/K`.
- **Polynomial identities.** The cubic transport identity of Lemma 7, checked coefficientwise. The degree-2 parametrisation identities behind (9) in Lemma 9, checked exactly on a 3x3x3 grid, which determines a polynomial of degree at most 2 in each variable. The moments of the OR law and of the ZB slice.
- **Sign and bit inequalities** of Lemmas 3, 7 and 9, by enumeration.
- **Interval enclosures** of `s`, `D_*(0)`, `q`, `b0`, `K`, `2K`, `arsinh 1`, `1/arsinh 1 = 1.1345926...`, `kappa = (1-s^2) arsinh 1`, `sqrt(kappa ln2/8) <= 0.25153` and `(1-k) sqrt(ln2) >= 0.24384`, plus the good-cell constants.
- **Table II.**
  - Upper column: Psi_0(sigma, delta)/2 at a numerically chosen delta. The maximum over Z >= 0 is evaluated exactly (the cap Z <= 1 is dropped, which only enlarges the value), in interval arithmetic.
  - Lower column: the exact excess rate `sigma(u) = 1 - h(1/2-u) + I(Y1;Y2 | slice)` of the ZB code. It is evaluated in interval arithmetic at a bisection-chosen `u` with certified `sigma(u) <= sigma`, which gives `G_0(sigma) >= 2 q u`.

Note on Lemma 8 constants: 0.4238 and 45.47 are certified at the exact values l = (1-s-1/10)^2 and varpi = (s-1/10)^2. Composing the rounded values 0.2359 and 0.0987 instead gives 0.42391 and 45.516, which are still below 1/2 and 46; the paper's text states the exact-value form.
