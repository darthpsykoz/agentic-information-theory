"""alpha(G[W] x K[W]) for 13-subsets W of the T(K_{3,3}) points with 4*theta(K[W]) < 14."""
import itertools
from geo import theta_fast, sub_edges
from t15 import S15, orth
from prodalpha import strong_product_alpha

for W in itertools.combinations(S15, 13):
    tk = theta_fast(13, sub_edges(W, orth, True))
    if 4 * tk >= 14:
        continue
    a = strong_product_alpha(13, lambda i, j: not orth[W[i]][W[j]], 13, lambda i, j: orth[W[i]][W[j]])
    print(W, '4theta(K)=%.4f' % (4 * tk), 'alpha=', a[0], 'status', a[2], flush=True)
