# Fair Independent Inputs Are Strictly Suboptimal for the Binary Random Insertion Channel

**Plain-language summary:** Imagine sending a stream of bits through a channel that delivers every bit you send, in order, but after each bit sometimes slips in an extra random bit. The receiver does not know which bits are extra. How fast can you reliably communicate? Nobody knows the exact answer for any insertion probability. The simplest strategy is to send independent fair coin flips, and for rare insertions this is known to be nearly optimal. This paper proves two facts about that simple strategy. First, its information rate changes smoothly with the insertion probability; it is a real-analytic function, so it has no hidden kinks or jumps. The proof shows that the uncertainty about where the extra bits are is settled locally: far-away output bits have an exponentially small influence, even when half of all bits are followed by an insertion. Second, coin flips are never exactly optimal: mixing in, very rarely, long runs of identical bits always helps a little, because with runs of identical bits several insertion patterns produce the same output, so the random insertions add less noise. The improvement we can certify is real but astronomically small, roughly two to the power minus ten million at insertion probability one half, so the result settles the qualitative question rather than giving a better scheme. A computer-certified calculation also pins the coin-flip rate at insertion probability one half between 0.3361 and 0.3505 bits per transmitted bit. Finally, the paper conjectures, with numerical support, how large the improvement is when almost every bit is followed by an insertion.

## Files

- `main.tex`: standalone IEEEtran manuscript source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: compiled PDF.
- `labels.json`: generated label numbers (from `scripts/check_papers.py --compile`).
- `REVIEW.md`: peer-review ledger, paper-to-verification map and primary-source log.
- `code/`: verification scripts with recorded outputs (see `code/README.md`):
  - `constants_certified.py`: certified constants of Table II and Corollary 1;
  - `fair_rate_enclosure.py`: certified enclosure of the fair-input rate at p = 1/2 (Proposition 1);
  - `finite_checks.py`: exhaustive certified cross-checks of the lemmas on small instances;
  - `vm_numerics.py`: non-certified numerics behind Conjecture 1.
