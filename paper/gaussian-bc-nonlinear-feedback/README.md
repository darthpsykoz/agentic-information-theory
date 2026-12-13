# Nonlinear Feedback Beats Linear Feedback on the Gaussian Broadcast Channel at Low SNR

**Plain-language summary:** A transmitter sends two separate messages to two receivers over noisy Gaussian channels, and hears back everything the receivers get. Since 1984 the best schemes for this "broadcast channel with feedback" have been *linear*: each transmitted value is the message signal plus a weighted sum of what the receivers heard earlier. The best rates that linear schemes can reach are known exactly. Whether some cleverer, *nonlinear* use of the feedback can do better was an open question, stated explicitly in the literature for the symmetric channel. This paper shows that it can, at least when signals are weak. We build an explicit 81-symbol scheme. Its last symbol multiplies each receiver's message bit by that receiver's own noisy observation of the other receiver's earlier signal, which the transmitter learns through feedback. A linear scheme cannot form such products. When the power is very low, below about 0.28% of the noise power, this scheme delivers more total information per unit of energy than any linear scheme, and more than without feedback. Below about 0.16% of the noise power it reaches at least 0.501299 nats per unit energy, where linear schemes stay below 0.5. The gain is tiny, about 0.3%, but it is proved rather than simulated. Each receiver's achievable rate is bounded below by a decoding rule whose performance depends only on a few averages of polynomials in Gaussian noise. These averages are computed exactly as fractions with thousands of digits, by two independent programs that agree to the last digit. The same method gives rate pairs outside the linear-feedback region when one receiver is four times noisier than the other.

## Files

- `main.tex`: the manuscript source (IEEEtran, standalone).
- `references.bib`: the bibliography.
- `main.pdf`: the compiled PDF.
- `REVIEW.md`: peer-review ledger, Lean/numeric verification map and source log.
- `code/`: supplementary verification code (Python 3 standard library; NumPy only for the Monte Carlo). Run everything from inside `code/`:
  - `engine_a.py`: exact engine 1. It uses an LDL reduction to eight Gaussians and Hermite orthogonality.
  - `engine_b.py`: exact engine 2, written independently. It uses per-message affine forms, an exact covariance and the Isserlis recursion.
  - `run_certificates.py`: runs engine 1 on rows A–D (labels `R20sym`, `R40sym`, `R20_s1_s4`, `R20_s4_s1`).
    - Command: `python3 run_certificates.py R20sym R40sym R20_s1_s4 R20_s4_s1`.
    - Output: `run_certificates_output.txt`.
    - Runtime: about 80 s.
  - `compare_engines.py`: the certificate driver. It runs both engines and checks that `E`, `B1` and `B2` are identical rationals. It also checks that the four conditional energies are equal (Lemma 4), that `W > E/2` exactly, and the 6-digit floors. It prints the outward-rounded constants of Theorem 1: `P0`, the certified sum rate, the bound on `C_LF`, the ratio and the rate thresholds.
    - Command: `python3 compare_engines.py`.
    - Output: `compare_engines_output.txt`.
    - Runtime: about 2.5 min.
  - `mc_and_checks.py`: floating-point sanity checks only. It runs a Monte Carlo of rows A and B in the original letter-by-letter form, a grid check of the `ln cosh` bound, and a float evaluation of `C_LF`.
    - Command: `python3 mc_and_checks.py 20000000`.
    - Output: `mc_and_checks_output.txt`.
    - Runtime: about 30 s.
