# Unrestricted Optimality of Pairwise Group Testing

**Plain-language summary:** If every item independently has the same probability $p$ of being defective, when is testing two items at a time optimal? This draft proves that the classical pairwise procedure minimizes expected tests for every population size among all unrestricted adaptive and randomized strategies if and only if $1-1/\sqrt{2}\le p\le(3-\sqrt{5})/2$ (roughly $0.2929$ to $0.3820$), establishing a strictly positive asymptotic overhead above Shannon entropy throughout this interval. Along an optimal decision tree, an unresolved positive pair may wait while another fresh pair is tested, whereas overlapping pools across pairs or mixing a pair with a fresh item always incur a strict penalty; singletons tie at the upper endpoint, and pooling the last three unresolved items ties at the lower endpoint solely when all three are fresh.

Read the [draft](main.pdf), [source](main.tex), [bibliography](references.bib), or [review ledger](REVIEW.md). An independent AI referee checked the draft and reproduced the interval certificate for the scalar inequalities. Lean verification is pending, and the paper remains in review.

Run the [certificate](../../attempts/adaptive-group-testing-linear-regime/code/verify_group_audit.py) from the project root with Python 3.10 or newer and assertions enabled.

~~~sh
python3 -B attempts/adaptive-group-testing-linear-regime/code/verify_group_audit.py
python3 -B scripts/check_papers.py --compile unrestricted-pairwise-group-testing --strict-bib
~~~

The five finite pair runs give 105, 15, 24, 5 and 7 accepted intervals. Other runs in the script concern separate bounds.
