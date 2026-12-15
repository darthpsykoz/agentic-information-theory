# Radical Bounds for the Lloyd Roots of Perfect Two-Error-Correcting Codes

**Plain-language summary:** A perfect two-error-correcting code would let a receiver correct up to two changed letters in exactly one way for every received word. For alphabets with at least six letters, such a code with two or more codewords would also produce three coprime integers that add up in a very unusual way. The largest would exceed the product of all their distinct prime factors raised to the power 23/11. A second bound grows faster for large products. These restrictions leave the existence question open.

[Draft PDF](main.pdf) · [LaTeX](main.tex) · [References](references.bib) · [Verification and review](REVIEW.md)

This Note is under review. Lean 4 verification is pending. The exact calculation covers Proposition 1 alone. Reproduce it from the project root using Python 3.10 or later, with assertions enabled.

```sh
python3 -B attempts/perfect-codes-non-prime-power/code/verify_perfect_audit.py
```

The [integer checker](../../attempts/perfect-codes-non-prime-power/code/verify_perfect_audit.py) enumerates a fixed finite region. Its original description refers to exponent 25/12. The proof of Theorem 2 places every possible violation of the stronger exponent 23/11 inside that same region. The checker uses no exponent as an input.
