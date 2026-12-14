# The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound for Asymmetric Broadcast Erasure Channels With Feedback and Four or More Receivers

**Plain-language summary:** A wireless base station sends separate data streams to several users over links that randomly lose packets, and each user reports back which packets it received. Because users overhear packets meant for others, the station can send mixtures of packets (network coding) that help several users at once. The best possible throughput is known for up to three users, and in every solved case it matches a simple "degraded" upper bound. For four or more users, the strongest known coding method, Wang's packet-evolution schemes, was believed from extensive random experiments to reach that upper bound as well. This paper shows that it does not. Whenever losses are independent across users and one user has a strictly better link than all others, there is an explicit throughput target, a corner of the upper bound, that packet-evolution schemes miss by a computable margin, up to about 1.28 percent. The proof writes down an explicit certificate, a weighted sum of the scheme's constraints, that works for every channel at once. For four users the paper goes further and shows that no scheme that first sends every packet unmixed until someone receives it can reach that corner, whatever it does afterwards. So either the classical upper bound is not the true capacity, or reaching it requires mixing packets before anyone has received them. The capacity itself remains open.

## Files

- `main.tex`: standalone IEEEtran manuscript source.
- `references.bib`: BibTeX bibliography.
- `main.pdf`: compiled PDF.
- `labels.json`: generated label numbers (from `scripts/check_papers.py --compile`).
- `REVIEW.md`: peer-review ledger, paper-to-verification map and primary-source log.
- `code/`: exact-arithmetic verification scripts with recorded outputs (see `code/README.md`):
  - `pe_dual_certificate.py`: exact dual feasibility of the closed-form certificate (Theorem 1) on 95 reception laws, all values in Table II, the K = 5 example;
  - `rstar_symbolic.py`: exact symbolic proof of the computer-assisted part of Lemma 3 and of the identities in Theorems 1-2;
  - `uncoded_first_converse.py`: exact values of the uncoded-first functional (Corollary 2);
  - `pe_lp_float_check.py`: floating-point LP cross-checks (not part of any proof);
  - `referee_pass2/`: independent re-implementations by the Pass-2 referee (dual feasibility, Lemma 3 by full expansion, Table II and Corollary 2 values).
