# Radical Bounds for the Lloyd Roots of Perfect Two-Error-Correcting Codes

**Plain-language summary:** A perfect two-error-correcting code packs Hamming balls of radius two so tightly that every received word decodes uniquely with at most two symbol changes. Whether any nontrivial such code exists over an alphabet whose size is not a prime power has been open for over fifty years. For any alphabet of size $q \ge 6$ and any such code with at least two codewords, we prove that the two integral Lloyd roots and their gap produce three coprime positive integers $a + b = c$ whose largest term is extraordinarily large relative to the product $P$ of all their distinct prime factors: unconditionally $c > P^{23/11}$ for every $P$ (via a self-contained exact integer search), and $c > \max\{P^{9/4}/520, P^{16/7}/800\}$ by elementary number theory, without assuming linearity of the code, coprimality of $q$ with $6$, or the $abc$ conjecture. The general existence question remains open.

[Draft PDF](main.pdf) · [LaTeX](main.tex) · [References](references.bib) · [Verification and review](REVIEW.md)

This Note is under review. Lean 4 verification is pending. The exact calculation covers Proposition 1 alone. Reproduce it from the project root using Python 3.10 or later, with assertions enabled.

```sh
python3 -B attempts/perfect-codes-non-prime-power/code/verify_perfect_audit.py
```

The [integer checker](../../attempts/perfect-codes-non-prime-power/code/verify_perfect_audit.py) enumerates a fixed finite region. Its original description refers to exponent 25/12. The proof of Theorem 2 places every possible violation of the stronger exponent 23/11 inside that same region. The checker uses no exponent as an input.
