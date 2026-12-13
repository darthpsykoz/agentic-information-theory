import numpy as np, itertools
from gfla import all_subspaces
from linear_wsk import analyze, pin_source
E = list(itertools.combinations(range(4), 2))
A, N = pin_source(4, E)
print("edge order:", E)
for Wr in all_subspaces(N, 2):
    d, ba, bp = analyze(A, Wr, 2)
    if ba[0] != bp[0]:
        print("W rows", Wr.tolist(), "d", d, "C_aff", d - ba[0], "T", ba[1].tolist(), "partition bound", d - bp[0], bp[1])
