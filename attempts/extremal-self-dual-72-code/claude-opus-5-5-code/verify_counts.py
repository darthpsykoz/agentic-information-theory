"""Independent brute-force check of the configuration counts behind
codex-new-r1-h Claim 1:  D_3+L_3 = 560 E  and  D_4+L_4 = 8N_6+28N_7+40N_8.

Pair (b1,b2), |b1 cap b2| = 8: regions P (8), U (8), V (8), O (48).
Triple pairwise meeting in 8 with common t: Venn regions
  abc=t, ab=ac=bc=8-t, a=b=c=t (exclusive), outside = 48-t.
We count 9-sets u with |u cap b_i| = 8 for every i.
"""
from math import comb as C
from itertools import product
# pair
cnt2 = 0
for p, uu, vv, o in product(range(9), range(9), range(9), range(49)):
    if p+uu+vv+o == 9 and p+uu == 8 and p+vv == 8:
        cnt2 += C(8, p)*C(8, uu)*C(8, vv)*C(48, o)
print('nines per ordered 8-pair:', cnt2)
assert cnt2 == 560
res = {}
for t in range(4, 9):
    sizes = {'abc': t, 'ab': 8-t, 'ac': 8-t, 'bc': 8-t, 'a': t, 'b': t, 'c': t, 'o': 48-t}
    keys = list(sizes)
    memb = {'abc': (1, 1, 1), 'ab': (1, 1, 0), 'ac': (1, 0, 1), 'bc': (0, 1, 1),
            'a': (1, 0, 0), 'b': (0, 1, 0), 'c': (0, 0, 1), 'o': (0, 0, 0)}
    total = 0
    for xs in product(*[range(min(sizes[k], 9)+1) for k in keys]):
        if sum(xs) != 9: continue
        if all(sum(x*memb[k][i] for x, k in zip(xs, keys)) == 8 for i in range(3)):
            w = 1
            for x, k in zip(xs, keys): w *= C(sizes[k], x)
            total += w
    res[t] = total
print('nines per ordered triple of type t:', res)
assert res == {4: 0, 5: 0, 6: 8, 7: 28, 8: 40}
# t must lie in 4..8: b3 meets b1+b2 (a block) in 16-2t <= 8 points
print('OK')
