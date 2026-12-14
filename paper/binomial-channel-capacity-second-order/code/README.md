# Verification code

These scripts accompany *Poisson Boundary Layers and the Second-Order Term of the Binomial Channel Capacity*.

## Dependencies

- Python 3.10 or later.
- `mpmath` 1.3.0, used for interval arithmetic in `poisson_certify.py`.
- `numpy` and `scipy`, used only by the floating-point illustration `finite_n_table.py`.

The scripts were run with mpmath 1.3.0, numpy 2.5.5 and scipy 1.18.1 under Python 3.14. `independent_certify_arb.py` and `check_envelopes_arb.py` need `python-flint` 0.9.0 (and `mpmath`, used only to place cells). They need no other packages. Run each file directly, for example `python3 -I poisson_certify.py`.

## Files

| File | Role | Status |
|---|---|---|
| `poisson_certify.py` | Certifies Proposition 3 and the enclosure of κ in Theorem 1. Uses outward-rounded `mpmath.iv` intervals at 60 digits with exact rational inputs. It finishes by checking, in exact rational arithmetic, that every decimal printed in the paper is an outward rounding of the certified interval. | **Numerical proof** |
| `witness_m68_K14.json` | Witness data read by `poisson_certify.py`: the dual vector `f` (m = 68, before the 1e-11 shift), approximate touching points used to place the convex cells, and the primal measure (atom at 0, 14 positive atoms, density tail start `T`). The numbers are decimal strings, read as exact rationals. | Input data |
| `poisson_certify_output.txt` | Recorded output of `poisson_certify.py`. Run time is about 35 s on a laptop. | Log |
| `independent_certify_arb.py` | Second, independently written certificate of Proposition 3 and the κ enclosure. Uses Arb ball arithmetic (python-flint 0.9.0, 256 bits) instead of mpmath, and different cell decompositions (see its docstring). Ends with an exact comparison of every printed decimal against its certified interval. | **Numerical proof (independent replication)** |
| `independent_certify_arb_output.txt` | Recorded output (about 1 s). Certified: Σ(d_s−q_s) ∈ [0.5476103862543, 0.5476103862551]; B ∈ [0.0576349567615003, 0.0576350589700969]; κ ∈ [1.2891145486, 1.2891148176]; w_0 ∈ [0.9474705002, 0.9480778379]. | Log |
| `check_envelopes_arb.py` | Term-by-term check (s ≤ 8000) of the bounds (12) and of the envelopes used for the tails. | Consistency check |
| `finite_n_table.py` | Produces Table II. It reads `finite_n_priors.json` and re-establishes optimality through the a-posteriori bracket I(π) ≤ C_n ≤ max_p D(Bin(n,p) ‖ Q_π). It then prints the finite-n analogues of κ, B, x_1 and w_0. | **Float64 illustration, not a proof** |
| `finite_n_priors.json` | Numerically optimal priors for n = 20, 50, 100, 200, 300, as float64 decimal strings. They come from Blahut–Arimoto iterations followed by Newton's method on the KKT equations. | Input data |
| `finite_n_table_output.txt` | Recorded output of `finite_n_table.py`. | Log |

## What `poisson_certify.py` proves

The script assumes the analytic results of the paper: the weak-duality identity (eq. (17)), the Poisson optimality conditions (Proposition 2), and the bounds (12) on d_s and q_s. Given these, it establishes each of the following.

1. G_f ≥ 0 on [0, ∞) for the witness dual f. Hence B ≥ Σ_s d_s(1 − e^{f_s}) ≥ 0.057634956761.
2. F(σ^up) ≤ 0.057635058971 for the witness primal measure. Hence B lies below the same bound.
3. 0.5476103848 ≤ Σ_s (d_s − q_s) ≤ 0.5476103864. Hence κ = sqrt(8e/π)(Σ_s(d_s − q_s) − B) lies in [1.289114545, 1.289114818] nats, which is [1.85979916, 1.85979956] bits.
4. G_* behaves as follows:
   - G_* > 0 on (0, 1.9];
   - G_*'' > 0 on [1.9, 2.9];
   - G_*'(2.4285) < 0 < G_*'(2.4575);
   - G_* > 0 on [2.9, 5.6].

   Also, σ_* charges (2.3, 2.6). Hence supp σ_* ∩ (0, 5.6] = {x_1} with x_1 ∈ (2.4285, 2.4575).
5. w_0 = σ_*({0}) ∈ [0.947470, 0.948078]. Hence w_0 sqrt(2e/π) ∈ [1.24638, 1.24719].

Note: an earlier draft gave B ∈ [0.057634956762, 0.057635058970]. Those two decimals are *not* outward roundings of the certified interval [0.0576349567615…, 0.0576350589701…]. The paper prints the corrected values, and the script asserts them.
