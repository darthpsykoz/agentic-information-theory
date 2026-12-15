# Unrestricted Optimality of Pairwise Group Testing

**Plain-language summary:** If each item independently has the same chance of being defective, when should we test two at a time? The draft shows that pairing is optimal at every population size exactly when the probability lies between $1-1/\sqrt{2}$ and $(3-\sqrt{5})/2$, including both endpoints. Competing procedures may adaptively test any overlapping pools. An earlier positive pair can wait while a new pair is tested. Mixing members of two unresolved pairs always loses along an otherwise optimal schedule.

Read the [draft](main.pdf), [source](main.tex), [bibliography](references.bib), or [review ledger](REVIEW.md). An independent AI referee checked the draft and reproduced the interval certificate for the scalar inequalities. Lean verification is pending, and the paper remains in review.

Run the [certificate](../../attempts/adaptive-group-testing-linear-regime/code/verify_group_audit.py) from the project root with Python 3.10 or newer and assertions enabled.

~~~sh
python3 -B attempts/adaptive-group-testing-linear-regime/code/verify_group_audit.py
python3 -B scripts/check_papers.py --compile unrestricted-pairwise-group-testing --strict-bib
~~~

The five finite pair runs give 105, 15, 24, 5 and 7 accepted intervals. Other runs in the script concern separate bounds.
