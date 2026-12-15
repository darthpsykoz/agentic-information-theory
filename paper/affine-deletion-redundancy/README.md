# Sharp Redundancy of Binary Affine Deletion Codes

**Plain-language summary:** A binary affine encoder forms each transmitted bit by adding selected input bits modulo two and optionally flipping the result. While binary linear codes cannot exceed rate one half even for a single deleted bit, we prove that binary affine codes correcting $t$ deletions require about $2\sqrt{(2t-1)n}$ redundant bits (around $2\sqrt{n}$ for one deletion and $2\sqrt{3n}$ for two) across all fixed $t$ and up to $t=O(n^{1/5})$, achieved using information-carrying variable markers with a single parity check each. At any sufficiently small fixed fraction of insertions and deletions, this converse also proves that binary affine codes suffer a strictly larger rate loss than unrestricted codes.

[Draft PDF](main.pdf) · [Source](main.tex) · [References](references.bib) · [Review and verification status](REVIEW.md)

In revision. Independent AI review is complete. Lean 4 verification is pending.
