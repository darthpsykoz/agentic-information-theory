# An Exact Zero-Rate Test for Secret-Key Agreement Against Rank-Two Eavesdroppers

**Plain-language summary:** Two parties who observe correlated random data can sometimes talk over a public channel and distill a shared secret key, even though an eavesdropper holds side information and hears every message. Whether a given data source allows any key at all is a long-standing question, and no general procedure is known to decide it. This paper gives an exact, computable test for an important class: sources in which the eavesdropper's observation depends on the honest data only through a "rank-two" channel, which includes every eavesdropper who sees a single bit. The test reduces to linear algebra plus checking that one explicit function of a single variable stays above a threshold. When the test says "no key", it also produces a simple imaginary eavesdropper who is weaker than the real one yet makes the honest data useless. Two consequences follow. Such a useless source never helps to extract a key from any other source it is combined with, which answers a question raised about the recently discovered example of "bound information". And three binary variables already suffice to produce bound information: no key can be distilled, yet the correlations cannot be explained away by any processing of the eavesdropper's bit.

## Files

- `main.tex` — standalone `IEEEtran` manuscript source.
- `references.bib` — IEEE-formatted bibliography.
- `main.pdf` — compiled manuscript PDF.
- `REVIEW.md` — review log, primary-source verification record, and paper-to-Lean 4 ledger (Lean work queue).
