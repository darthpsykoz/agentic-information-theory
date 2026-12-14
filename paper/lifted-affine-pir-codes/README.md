# Universal Lifted Affine-Geometry PIR Codes and Structural Barriers on Redundancy

**Plain-language summary:** Private information retrieval (PIR) codes let distributed storage servers answer private queries using far less extra storage than full replication, with extra storage growing proportionally to the square root of the database size. We construct an explicit family of binary PIR codes by lifting finite affine geometries over modular rings, strictly lowering the best-known asymptotic redundancy constants for $k = 5, 6, 7, 8, 9, 10, 11, 12, \dots$ servers (including from $\sqrt{12}$ to $\sqrt{6}$ for $5$ and $6$ servers), and prove that these constants are exact among systematic codes relying on single-parity recoveries. We also determine the exact per-bit kernel dimension of the Rao–Vardy exterior-square evaluation map, sharpen shared-parity multiplicity bounds, and prove structural barriers showing why natural graph-code extensions struggle to reach the $\sqrt{2}$ lower bound.

## Contents

- `main.tex` — Standalone *IEEE Transactions on Information Theory* Note manuscript.
- `references.bib` — Complete BibTeX bibliography formatted in `IEEEtran` style.
- `main.pdf` — Compiled manuscript PDF.
- `labels.json` — Generated label and citation index.
- `REVIEW.md` — Peer-review and verification ledger (currently held at `major-update` pending Lean 4 formalization; Pass-2 independent adversarial review completed).

## Compilation

Compile cleanly with Tectonic:

```bash
tectonic -X compile main.tex
```
