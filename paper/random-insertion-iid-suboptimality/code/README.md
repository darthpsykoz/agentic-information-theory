# Verification code

These scripts reproduce every printed constant and the finite cross-checks of the paper. Run them from this directory. All of them need `numpy` and `python-flint` (arb ball arithmetic); they were run with Python 3.14.3, numpy 2.5.5 and python-flint 0.9.0 in a scratch virtual environment.

| Script | Paper item | Runtime | Status |
|---|---|---|---|
| `constants_certified.py` | Table II and Corollary 1 (bound on K, delta, admissible N, log2 of the gap) | < 1 s | certified: arb ball arithmetic; upper bounds rounded up, lower bounds rounded down; tail bound of Appendix A, item 8 |
| `fair_rate_enclosure.py [MMAX]` | Proposition 1 (a_m <= I_U(1/2) <= b_m) | m <= 11: ~1 min; m = 12: ~19 min wall clock | certified: exact integer counts, logarithms in arb, outward rounding |
| `finite_checks.py` | Cross-checks of Lemmas 1-5 and the Bernstein positivity of Theorem 1(b) on small instances | ~2 s | certified: exact rationals and arb; the proofs in the paper do not depend on these checks |
| `referee_enclosure.py [MMAX [MMIN]]` | Independent second implementation of Proposition 1 (Pass-2 referee) | m <= 12: ~30 s on 10 cores | certified: explicit enumeration of all 3^m histories, exact integer statistics, arb, outward rounding; also checks sum_{m'<=m} a_m' = E_U H_m exactly |
| `referee_lemmas.py [--quick]` | Independent re-checks of Lemma 4 (E N <= 2, forest), Lemma 5 and its pairing bound, Table II (Pass-2 referee) | ~20 s with `--quick`; N = 9 adds ~15 min | certified: exact rationals and arb |
| `vm_numerics.py [MMAX]` | Numerical evidence for Conjecture 1 (V_m, m <= 13) | m <= 13: ~40 s | NOT certified (float64); estimates a limit only |

Numbers such as "Lemma 5" and "Table II" refer to the compiled PDF; `../labels.json` gives the exact mapping.

## Recorded outputs (2026-12-14)

```
$ python3 -I constants_certified.py
  p      Kbar(p) <=   tail <=     delta'(p) >=        N(p)    log2(gap) >=
 1/10      1438.83   3.3e-99      0.0000657327      43793196       -43793224
  1/4       987.03  8.6e-100      0.0001981240       9968781        -9968807
  1/2       830.04  4.4e-100      0.0001565424      10611021       -10611047
  3/4       987.03  8.6e-100      0.0000220137      89719005       -89719034
 9/10      1438.83   3.3e-99      0.0000008115    3547248717     -3547248752
(each line is followed by a line of midpoints, omitted here)

$ python3 -I fair_rate_enclosure.py 12
p = 1/2:   m    a_m >= (down)    b_m <= (up)     width
             1   0.000000        1.000001       1.000001
             2   0.249999        0.688722       0.438723
             3   0.297180        0.475603       0.178423
             4   0.315347        0.446721       0.131374
             5   0.324171        0.409871       0.085700
             6   0.329020        0.392700       0.063680
             7   0.331861        0.378741       0.046880
             8   0.333593        0.369548       0.035955
             9   0.334685        0.362575       0.027890
            10   0.335392        0.357440       0.022048
            11   0.335861        0.353486       0.017625
            12   0.336178        0.350413       0.014235

$ python3 -I finite_checks.py
[I] identity and D_Y <= D(P_X||U) checks: 36
[M,T] monotonicity/coupling checks, p=1/2, m<=6: 3128
[M,T] monotonicity/coupling checks, p=1/5, m<=5: 936
[F] forest (k<=9) and flip (k<=8) checks: 97804
[B] Bernstein checks (m+1<=5): 436
[C] p=1/5 N=3: 8 words pass; min actual/bound = 24.53
[C] p=1/5 N=6: 64 words pass; min actual/bound = 64.31
[C] p=1/2 N=3: 8 words pass; min actual/bound = 25.12
[C] p=1/2 N=6: 64 words pass; min actual/bound = 80.62
[C] p=3/4 N=3: 8 words pass; min actual/bound = 66.98
[C] p=3/4 N=6: 64 words pass; min actual/bound = 257.39
[C] p=9/10 N=3: 8 words pass; min actual/bound = 348.83
[C] p=9/10 N=6: 64 words pass; min actual/bound = 1496.71
[C] p=1/2 N=9: 256 words (x_1=0, complement symmetry) pass; min actual/bound = 129.63
[C] total words: 544
ALL CHECKS PASSED

$ python3 -I vm_numerics.py 13
 m        V_m        (ln 2) V_m    V_m - V_{m-1}   ratio of increments
 2      0.000000      0.000000
 3      0.035616      0.024687       0.035616
 4      0.270494      0.187492       0.234878     6.5947
 5      0.670075      0.464460       0.399581     1.7012
 6      1.097095      0.760448       0.427020     1.0687
 7      1.466014      1.016164       0.368919     0.8639
 8      1.748801      1.212177       0.282787     0.7665
 9      1.949598      1.351358       0.200797     0.7101
10      2.084813      1.445082       0.135215     0.6734
11      2.172403      1.505795       0.087591     0.6478
12      2.227497      1.543984       0.055094     0.6290
13      2.261362      1.567456       0.033864     0.6147
```

## Pass-2 referee outputs (2026-12-14)

```
$ python3 -I referee_enclosure.py 12
 m   a_m >= (down)   b_m <= (up)   |sum a - E H_m| rad
 ...
12   0.336178        0.350413      ok (9.7e-73)
Certified: 0.3361 <= a_12(1/2) <= I_U(1/2) <= b_12(1/2) <= 0.3505

$ python3 -I referee_enclosure.py 13 13      (about 3.7 min on 10 cores)
13   0.336395        0.347987      (sum check skipped)
Certified: 0.3363 <= a_13(1/2) <= I_U(1/2) <= b_13(1/2) <= 0.3480

$ python3 -I referee_lemmas.py            (N = 9 line requires the full run)
[L5] N=3: min actual/bound = 24.53 (p=1/5), 25.12 (1/2), 66.98 (3/4), 348.83 (9/10)
[L5] N=6: min actual/bound = 64.31 (p=1/5), 80.62 (1/2), 257.39 (3/4), 1496.71 (9/10)
[L5] N=9 p=1/2: 256 words (x_1=0) pass, min actual/bound = 129.63
[PAIR] N=3,6 at p=1/2,1/5: one-step identity, telescoping (3), strong concavity and
       sum_j E min{alpha_j,beta_j} >= G(x) p q^2/2 pass (min ratio 1.000, 1.000, 1.664, 1.319)
[L4] forest property k<=7 and E N <= 2 (brute force, k<=5, p in {1/2,1/5,4/5}) pass
[TAB] Kbar(p) = 1438.8245 (p=1/10, 9/10), 987.0272 (1/4, 3/4), 830.0375 (1/2); printed N are the
      least certified multiples of 3; log2 gaps -43793223.91, -9968806.78, -10611046.87,
      -89719033.95, -3547248751.25 (all above the printed integers)
ALL REFEREE CHECKS PASSED
```

The pairing check is the first direct test of the inequality sum_j E min{alpha_j, beta_j} >= G(x) p q^2 / 2 used inside the proof of Lemma 5; ratio 1.000 at N = 3 shows that the three-site pairing is exactly tight there.

## What the checks establish

- `constants_certified.py` certifies Kbar(p) >= K(p), using Theorem 1(a) for the inequality a - a_m <= min{h(p), hbar(u_m)}. It also certifies N delta >= 2 Kbar + 1 for the listed N and a rounded-down lower bound on log2 of the gap. The listed N is the least multiple of three for which arb certifies the inequality.
- `fair_rate_enclosure.py` evaluates the finite sums a_m and b_m exactly up to the logarithms. The enclosure a_m <= I_U(1/2) <= b_m itself is Lemma 2(iv).
- `finite_checks.py` checks ingredients on small instances only. The asymptotic statements rest on the proofs.
- `vm_numerics.py` is floating point. Geometric extrapolation of its increments (ratio about 0.61) gives V of about 2.31 to 2.32, which is an estimate and not a bound. It also asserts that H_1 does not depend on the input word for m <= 13.
