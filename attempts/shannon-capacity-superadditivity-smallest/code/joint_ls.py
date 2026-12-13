"""Joint local search over (W, m): W a set of non-isotropic points, m >= 1 integer weights.

Pair: G = non-orthogonality graph on W (Theta(G) <= r by the Gram matrix over F_q),
H = blow-up of K[W] (K = orthogonality graph) with m_v independent copies of v.
The words (v, copy) form an independent set of size sum(m) in G x H, so the pair is
strictly supermultiplicative once sum(m) > r * theta(K[W], m).  Total order |W| + sum(m).

Usage: python3 joint_ls.py q r form T restarts iters seed
Maximises slack = sum(m) - r*theta(K[W], m) over |W| + sum(m) = T.
"""
import sys
import random
from geo import geom, theta_fast as theta, sub_edges

q, r, form = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
T, restarts, iters, seed = map(int, sys.argv[4:8])
random.seed(seed)
V, orth = geom(q, r, form)
N = len(V)
cache = {}


def slack(state):
    key = tuple(sorted(state.items()))
    if key not in cache:
        W = sorted(state)
        m = [state[v] for v in W]
        cache[key] = sum(m) - r * theta(len(W), sub_edges(W, orth, True), m)
    return cache[key]


def neighbours(state):
    W = list(state)
    out = [v for v in range(N) if v not in state]
    res = []
    for _ in range(25):
        s = dict(state)
        mv = random.random()
        if mv < 0.4:  # swap a vertex
            a = random.choice(W)
            b = random.choice(out)
            s[b] = s.pop(a)
        elif mv < 0.7:  # shift a unit of weight
            a, b = random.sample(W, 2)
            if s[a] < 2:
                continue
            s[a] -= 1
            s[b] += 1
        elif mv < 0.85:  # drop a weight-1 vertex, add two units elsewhere
            ones = [v for v in W if s[v] == 1]
            if not ones or len(W) <= r + 1:
                continue
            a = random.choice(ones)
            del s[a]
            for _ in range(2):
                s[random.choice(list(s))] += 1
        else:  # new vertex of weight 1, remove two units elsewhere
            for _ in range(2):
                heavy = [v for v in s if s[v] >= 2]
                if not heavy:
                    break
                s[random.choice(heavy)] -= 1
            else:
                s[random.choice(out)] = 1
                res.append(s)
            continue
        res.append(s)
    return res


best_overall = None
for rs in range(restarts):
    w = random.randint(max(r + 2, T // 2 - 3), T // 2)
    W = random.sample(range(N), w)
    state = {v: 1 for v in W}
    extra = T - 2 * w
    for _ in range(extra):
        state[random.choice(W)] += 1
    cur = slack(state)
    for it in range(iters):
        nb = neighbours(state)
        if not nb:
            continue
        vals = [(slack(s), s) for s in nb]
        v, s = max(vals, key=lambda x: x[0])
        if v > cur - 1e-9 or random.random() < 0.05:
            state, cur = s, v
    if best_overall is None or cur > best_overall[0]:
        best_overall = (cur, dict(state))
    assert len(state) + sum(state.values()) == T
    print('restart', rs, 'slack %.4f' % cur, '|W|=%d sum m=%d' % (len(state), sum(state.values())),
          sorted(state.items()), flush=True)
print('BEST', best_overall)
