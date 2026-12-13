# Uncoupled Irregular LDPC Ensembles Universally Achieve Capacity on Binary Memoryless Symmetric Channels Under Belief Propagation

**Plain-language summary:** Low-density parity-check (LDPC) codes decoded by belief propagation are famous for approaching the Shannon limit on the binary symmetric and Gaussian channels, yet whether ordinary uncoupled irregular ensembles could actually achieve capacity---without spatial coupling---remained open for nearly two decades. We resolve this question affirmatively and prove a stronger universal result: for every rate and any prescribed minimum check degree, an explicit sequence of uncoupled irregular LDPC ensembles with no degree-two variable (or check) nodes universally decodes every binary memoryless symmetric channel below capacity under belief propagation. The elementary proof balances a flat-plus-harmonic check profile against a shifted flat variable profile so that the per-iteration entropy gain telescopes on both sides, guaranteeing strict monotone entropy descent to zero.

## Files

- `main.tex` — Standalone `IEEEtran` preprint manuscript source.
- `references.bib` — Complete IEEE-formatted bibliography.
- `main.pdf` — Compiled preprint PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review ledger, primary-source verification log, and Lean 4 formalization map.
