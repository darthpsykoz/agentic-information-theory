# Verification code: trapdoor channel capacity bracket

Requirements: Python 3 (tested with 3.14.3), NumPy (tested with 2.4.4). No other dependencies.
Run every command from this directory. Reference timings: Apple M4, single process.

## Upper bound (Theorem 1): C <= 574965001/10^9

```
python3 -I referee_verify_upper.py cert_k16.npz
#   certified: C_TD <= 574965001/1000000000  <= 5749650010e-10        (0.6 s)
python3 -I referee_verify_upper.py cert_k16.npz --own-h
#   certified: C_TD <= 15072362522217/26214400000000  <= 5749650011e-10 (0.9 s)
python3 -I referee_verify_upper.py cert_k16.npz --D 1000000000000 --slack 2
#   certified: C_TD <= 71870624081/125000000000  <= 5749649927e-10     (0.7 s)
python3 -E -s certify_dual.py cert_k16.npz
#   k=16: C_TD <= 574965001/1000000000 <= 5749650010e-10                (0.7 s)
python3 -I referee_test_upper_bruteforce.py
#   brute force ok
```

`certify_dual.py` imports `window_dual.py` from this directory, so it is run with `-E -s`
instead of `-I` (which would drop the script directory from the import path).

Window-2 check against the first-order test law q(0|0)=q(1|1)=2/3 (Remark 1(iii)):

```
python3 -I -c "import numpy as np; t=np.log([2/3,1/3,1/3,2/3]); np.savez('k2.npz',k=2,z=np.concatenate([t,np.zeros(4)]))"
python3 -I referee_verify_upper.py k2.npz --own-h
#   certified: C_TD <= 584962509/1000000000  <= 5849625090e-10
```

## Lower bound (Theorem 2, Table III): C >= 0.5748757951

```
python3 -I referee_certify_lower.py inputs.json 7 20   # C_TD >= 5748757951e-10  (351 s, < 1 GB)
python3 -I referee_certify_lower.py inputs.json 7 16   # C_TD >= 5748544846e-10  (24 s)
python3 -I referee_certify_lower.py inputs.json 7 12   # C_TD >= 5746319882e-10  (3 s)
python3 -I referee_certify_lower.py inputs.json 6 16   # C_TD >= 5747757863e-10  (7 s)
python3 -I referee_certify_lower.py inputs.json 5 16   # C_TD >= 5747332939e-10  (2 s)
python3 -I referee_certify_lower.py inputs.json 4 16   # C_TD >= 5743668686e-10  (1 s)
python3 -I referee_certify_lower.py inputs.json 3 18   # C_TD >= 5727041615e-10  (1 s)
python3 -E -s referee_test_lower_bruteforce.py         # certified <= exact, gap 8e-13 .. 1.3e-12
```

The only arithmetic assumption is that binary64 `+`, `*`, `/` are correctly rounded to
nearest (IEEE 754); logarithms are enclosed without the system `log2`.

Optional cross-check with the original float64 evaluation (not a certificate; it relies on an
a-priori rounding budget and on `log2` accuracy):

```
python3 -E -s load_inputs.py && python3 -E -s certify_lb.py P3.npy 18   # about 0.5727041606
```

## Notes

- The docstrings refer to the bound by the names used during development ("Claim 1",
  "attempt file"). The mathematics is Lemma 2 (upper bound) and Lemma 3 (lower bound) of the paper.
- `inputs.json` stores the transition numerators over 2^20 for orders 3–7; the context integer has
  the most recent input as bit 0. The order-7 kernel is printed in Table IV of the paper.
