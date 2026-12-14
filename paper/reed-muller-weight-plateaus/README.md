# Weight Distribution Plateaus, Exact-vs.-Cumulative Phase Drops, and List-Size Exponents of Binary Reed--Muller Codes

**Plain-language summary:** Binary Reed--Muller codes are among the most fundamental families of error-correcting codes, yet determining their exact asymptotic weight counts and list-decoding sizes has remained open in both the constant-rate and fixed-degree regimes. In the constant-rate regime, we derive a self-contained polynomial erasure-decay bound for all doubly transitive binary linear codes and prove that Samorodnitsky's piecewise-concave majorant $F_R(x)$ is asymptotically exact for cumulative counts, Hamming-ball list sizes, and admissible individual weights across $(0, 1/2]$, unifying the linear exponent $(b(R) + o(1))w_m$ down to sublinear radii $\log_2(N/w_m) = o(\sqrt{m})$. In the fixed-degree regime ($d \ge 3$), we introduce a nonclassical regularity reduction with carry isolation to finite weighted Boolean templates, pinning down the exact cumulative leading constant across the entire interval $[2^{-d}, 1/2]$, proving an all-degree bias-doubling formula for exact level-$(d-1)$ weights, and constructing explicit attainable weights at every degree $d \ge 3$ and every plateau height (starting on nine bits at $x_3 = 37/128$) where the individual weight count drops strictly below the cumulative plateau.

## Overview

This directory contains a standalone *IEEE Transactions on Information Theory* Full-Paper preprint draft covering:

- **Section III (Constant-rate & doubly transitive regime):** Self-contained polynomial bit-erasure decay from Talagrand's variance inequality, Russo's formula, and the EXIT area theorem (Lemma 1); doubly transitive list-size upper bounds up to $\log_2(N_m/w_m) = o(\log_2 N_m)$ and uniform spectrum bounds without requiring $\mathbf{1} \in C_m$ (Theorem 1); exact constant-rate Reed--Muller exponents, exact-weight Ax--McEliece lattice asymptotics, unified linear regime down to $\log_2(N/w_m) = o(\sqrt{m})$, and critical-scale brackets $[b(R_c), b(R)]$ (Theorem 2).
- **Section IV (Fixed-degree weighted-template framework):** Nonclassical polynomial regularity with disjoint-variable degree preservation, exact modular carry isolation, translation-stabilizer substitution, and a non-circular finiteness bootstrap (Theorem 3); complete fixed-degree cumulative leading constants across $[2^{-d}, 1/2]$ with compact-subinterval plateau uniformity and regularity-free low-weight Kasami--Tokura / Sloane--Berlekamp enumeration (Theorem 4).
- **Section V (Exact-weight bias doubling & all-degree phase drops):** All-degree ($d \ge 3$) level-$(d-1)$ exact-weight formula $\log_2 A_{xN}(d,m) = t_d(x)\binom{m}{d-1} + O_{d,x}(m^{d-2})$ and exact cubic if-and-only-if matching criterion (Theorem 5); modulo-$M^2$ obstruction yielding a full power-of-$m$ phase drop at every degree $d \ge 3$ (starting at the nine-bit cubic $x_3 = 37/128$) and strict drops at every plateau height $r \ge 0$ (Theorem 6).

## Files

- `main.tex` — Standalone IEEEtran manuscript source.
- `references.bib` — Complete IEEE-formatted BibTeX bibliography (25 cited entries).
- `main.pdf` — Compiled PDF.
- `labels.json` — Auto-generated label/citation map for site rendering.
- `REVIEW.md` — Peer-review ledger, four-axis rubric evaluation, primary-source verification log, and Lean 4 gating status.

## Compilation

Compile cleanly with Tectonic from this directory:

```sh
tectonic -X compile main.tex
```
