# Code for `2026-12-15-varma-munif.md`

Certificates, verifiers and exploration scripts for the attempt
`attempts/witsenhausen-counterexample/2026-12-15-varma-munif.md`. Claim numbers below refer
to that file. In the scripts' docstrings, "the note" and "the paper" mean that attempt file.

Environment used: Python 3 with python-flint 0.9.0 (FLINT 3.6.0, Arb ball arithmetic),
mpmath 1.4.1, NumPy 2.5.3, SciPy; gcc for `one_sided/dp3.c`. Times are for two cores. Run
each command from the folder of the script. Files ending in `.out.txt` are the outputs of
our runs; the date of each run is given below.

## `pairs/` (Claims 1 to 3)

- `certs/cert_balanced_k0.{1,2,3,4,5}.jsonl`: one certificate per $k$ (a dyadic partition of
  $[0,2\Delta]$ and the claimed value of $V_\Delta$).
- `verify_pairs.py`: the independent verifier (100-bit balls, logistic form of the integrand).
  `python3 verify_pairs.py certs/cert_balanced_k0.2.jsonl 2` (about 4 s). Output of
  2026-12-15 for all five: `verify_pairs.out.txt`.
- `certify_pairs.py`: the builder (branch and bound, sech form, 80 bits).
  `python3 certify_pairs.py 1/5 2677/800 OUT.jsonl balanced`. Without `balanced` it builds
  the certificate for pairs with Gaussian weights mentioned under "Dead ends" (minutes, 5 MB).
- `spot_check_mpmath.py`: a third evaluation on sampled boxes with mpmath interval
  arithmetic. `python3 spot_check_mpmath.py certs/cert_balanced_k0.2.jsonl`.

## `gap/` (Claims 4 and 5)

- `gap_eps.py`: the constants $c_2$, $K$ and $\varepsilon(h)$ in ball arithmetic (imported by
  the other scripts). Values at the benchmark: `gap_eps.out.txt` (2026-12-15).
- `check_rounding.py` with `gapconst_old.py`: floating-point check of the rounding bound on
  seven test laws, not part of any proof (20 s). Output of 2026-12-15:
  `check_rounding.out.txt`.

## `pattern3/` (Claim 6)

- `cert_pattern3.json`: the certificate (pattern, grid, reference point, claimed minimum).
- `certify_packing.py`: writes the packing masses.
  `python3 certify_packing.py 5 8153/2000 4096 packing_pattern3.json 67/250 58/125 67/250`
  (8 s). The linear programme is solved in floating point; the solver is not trusted, since
  the verifier checks every inequality. The 1 MB output is not stored here.
- `verify_pattern3.py`: the independent verifier (whole grid again at 100 bits with another
  form of the integrand, its own $U$, range and $\varepsilon(h)$, and the packing check).
  `python3 verify_pattern3.py cert_pattern3.json packing_pattern3.json 2` (about 8 min).
  Output of 2026-12-04: `verify_pattern3.out.txt`.
- `certify_pattern3.py`: the builder.
  `python3 certify_pattern3.py 1/5 67/250 8153/2000 64 376 376 cert_pattern3.json` (4 min).
- `spot_check_pattern3.py`: mpmath cross-check at sampled grid points (not rigorous).

## `one_sided/` (Claim 7)

```
gcc -O3 -o dp3 dp3.c -lm
python3 table3.py pair T_pair.npy 2          # about 6 min
python3 table3.py atom T_atom.npy 2          # about 6 min
python3 chain3.py T_pair.npy 1024 out1024.json T_atom.npy     # about 8 min
```

- `table3.py`: lower bounds of the three-point MMSE on the grid of gaps, in two forms.
- `chain3.py`: weights, packing (checked exactly), reference configurations, ranges, the
  call of `dp3`, the gap per cell and the final sum. Output of 2026-12-05: `chain3.out.txt`
  and `out1024.json`.
- `dp3.c`: the dynamic programme, in binary64 (see the attempt for why Claim 7 is a sketch).
- `test_dp3.py`: `dp3` against brute force on small random instances (output of 2026-12-15:
  `test_dp3.out.txt`). `test_ranges.py`: the minimum must not change when ranges are
  enlarged. `crosscheck_chain3.py`: an independent numpy recomputation of chosen cells. The
  last two need the files written by `chain3.py`.

## `exploration/` (Claim 8 and "Dead ends"; floating point, nothing certified)

- `dp_windows.py D h R q...`: a window told to the second controller only, for example
  `python3 dp_windows.py 3.84 0.125 8 0.5 0.5` (prints `0.12660`) and
  `python3 dp_windows.py 4.03125 0.25 8 0.254 0.492 0.254` (prints `0.14055`).
- `dp_windows_cut.py`: the same with the large-noise flag (see its docstring).
- `pattern_search.py m nrand`: search for patterns told to both controllers, for example
  `python3 pattern_search.py 3 3` (12 s, ends with `bound=0.13018`). Uses `lb_float.py` and
  `packing_float.py`.
