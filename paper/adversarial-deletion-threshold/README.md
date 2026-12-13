# Improved Zero-Rate Thresholds for Adversarial Deletions Under Unique and Fixed-List Decoding

**Plain-language summary:** How many worst-case bit deletions can a binary error-correcting code tolerate while maintaining a positive transmission rate? A 2023 breakthrough of Guruswami, He, and Li proved that the unique-decoding threshold is strictly below $1/2$, by an explicit margin of roughly $10^{-39}$. This paper lowers that upper bound to $(165+4\sqrt{5})/356 \approx 0.488608$, widening the gap below $1/2$ to more than $0.0113$, an improvement of more than $36$ orders of magnitude. The key new idea for pairs of codewords is a *two-ended matching*: inside each block, one codeword leads from the left end while the other follows, and the roles are reversed from the right end, so that no misalignment accumulates. For every fixed list size $L \ge 2$, a separate leader-rotating alignment gives explicit thresholds below $1/2$, so achieving positive rate at deletion fraction $1/2 - \varepsilon$ (or $1 - 1/q - \varepsilon$ over a $q$-ary alphabet) forces the list size to grow at least as $(1/2 - o(1))\ln(1/\varepsilon)/\ln\ln(1/\varepsilon)$, resolving a list-decoding divergence question posed by Guruswami, He, and Li. Over $q$-ary alphabets the unique-decoding threshold is at most $1 - (1 + r)/q$ with $r = (13 - 4\sqrt{5})/178$; for example $0.744304$ for $q = 4$.

## Files

- `main.tex` — Standalone *IEEEtran* preprint manuscript.
- `references.bib` — Complete BibTeX bibliography.
- `main.pdf` — Compiled preprint PDF.
- `REVIEW.md` — Peer-review and verification ledger.
- `code/two_ended_constants.py` — Exact $\mathbb{Q}(\sqrt{5})$ and rational-interval verification of the constants of the two-ended pair bound, plus finite checks of the threshold token-demand, Lipschitz, and two-ended traversal mechanics (`python3 -B code/two_ended_constants.py`, about 15 s).
