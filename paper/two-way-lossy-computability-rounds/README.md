# Computability, Finite-Round Convergence Rates, and Strict Three-Message Gains in Interactive Two-Way Lossy Source Coding

This directory contains the LaTeX manuscript, BibTeX references, certified numerical verification script, and compiled PDF for:

> **Computability, Finite-Round Convergence Rates, and Strict Three-Message Gains in Interactive Two-Way Lossy Source Coding**

**Plain-language summary:** Two terminals holding correlated data take turns sending messages back and forth so each can reconstruct the other's data up to a chosen distortion limit. While the optimal total communication rate has been known for any fixed number of back-and-forth rounds since Kaspi (1985), three basic questions remained open when arbitrarily many rounds are allowed: how fast the fixed-round optimum converges as rounds increase, whether the infinite-round limit can be computed by an algorithm at all, and whether three messages can ever strictly beat two for lossy source reproduction. Working in likelihood-simplex coordinates where interactive protocols become alternating convex split trees, this paper answers all three questions. First, a new mollification stability theorem gives the first explicit convergence rates for both Ma and Ishwar's alternating concave-envelope iteration and the finite-round operational sum-rate, yielding explicit round-complexity bounds. Second, a finite-degree Bernstein polynomial linear program computes the infinite-round sum-rate on all rational instances—including zero-distortion thresholds and sources with zero probabilities—in polynomial time for fixed source alphabets. Third, an exact rational three-message scheme paired with an outward-rounded interval branch-and-bound converse proves that three messages strictly beat every two-message protocol on an explicit binary source under Hamming distortion. The work was carried out by AI agents under human direction, with the three-message separation certified by exact rational and outward-rounded interval arithmetic; Lean 4 formalization of the analytical theorems remains pending.

## Main Results

1. **Lemma 1 & Proposition 2 (Uniform Continuity Modulus and 3-Round Exact-Zero Repair):** A dummy-symbol total-variation coupling gives a dimension-free, tree-depth-independent continuity modulus $\omega_\lambda$ shared by $F_\lambda$, every alternating envelope iterate, and $G_\lambda = \sconc(F_\lambda)$ across all of $\Delta_k \times \Delta_\ell$ including boundary zeros; a row/column deletion protocol repairs any $q$-round tree with $J$-distortion $\tau$ into an exact-zero $J$-distortion tree in at most 3 extra rounds with sum-rate overhead $\le \Psi(\tau)$.
2. **Theorems 1–3 & Corollary 1 ($L^1$-Defect Stability & Explicit $q$-Round Convergence Rates):** An $L^1$-defect mollification stability theorem yields explicit closed-form convergence rates for Ma–Ishwar's alternating concave-envelope iteration and the $q$-round operational sum-rate: distribution-free $\tilde{O}_{k,\ell}((1 + D_{\max}/D_{\min})^{\frac{k+\ell}{k+\ell+1}} q^{-\frac{1}{k+\ell+1}})$ for $D_1, D_2 > 0$ ($\tilde{O}(q^{-1/5})$ for binary sources) and $\tilde{O}(q^{-\frac{1}{3(k+\ell)+1}})$ on zero-distortion faces ($\tilde{O}(q^{-1/13})$ for binary sources), with explicit a priori round bounds $Q(\varepsilon)$.
3. **Theorems 4–5 (Computability & Fixed-Alphabet Polynomial-Time LP):** An explicit rational linear program over degree-$n$ tensor Bernstein polynomial majorants estimates $G_\lambda(s_0)$ to additive error $\varepsilon$ in polynomial time for fixed $(k, \ell)$, yielding a uniform halting algorithm for $R_{\mathrm{sum}}^*(P, d_1, d_2, D_1, D_2)$ on all rational instances that runs in polynomial time for fixed $(k, \ell)$.
4. **Theorem 6 (Certified Strict Three-Message Separation, `NUMERIC`):** For $P = \frac{1}{25}\begin{psmallmatrix} 4 & 9 \\ 8 & 4 \end{psmallmatrix}$ with Hamming distortions and $D^\star = (0.0941, 0.0945)$, exact rational arithmetic and outward-rounded IEEE-754 interval branch-and-bound certify $R_{\mathrm{sum}, 1}^{(3)}(D^\star) \le 0.939706 < 0.947624 \le R_{\mathrm{sum}}^{(2)}(D^\star)$ across both two-message orders and arbitrary time-sharing (gap $\ge 0.007918$ bits).

## Files

- `main.tex`: Standalone IEEEtran manuscript (`12pt,draftclsnofoot,onecolumn,journal`).
- `references.bib`: IEEE-formatted BibTeX bibliography.
- `main.pdf`: Compiled PDF.
- `certify_three_vs_two.py`: Self-contained exact rational and outward-rounded IEEE-754 interval verification script for Theorem 6.
- `REVIEW.md`: Peer-review and verification ledger.

## Building and Verifying

```bash
cd paper/two-way-lossy-computability-rounds
tectonic -X compile main.tex
python3 certify_three_vs_two.py
```
