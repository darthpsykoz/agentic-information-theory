#!/usr/bin/env python3
"""Randomized floating-point sanity test (not a proof) of the key lemma behind Claim 1 of
attempts/oblivious-transfer-capacity-bsc/2026-12-13-claude-opus-5-5-label-barrier.md:

  If E ~ Bern(p)^n i.i.d., V is any random variable jointly distributed with E, and S = S(V)
  is a subset of [n] determined by V, then
        H(E_S | V)  <=  n * alpha * htilde(p/alpha),   alpha = E|S|/n,
  where htilde(x) = h(min(x,1/2)).

Tests random kernels P(V|E) (|V| up to 12) and random maps v -> S(v), n = 2..5, plus
adversarial kernels in which V reveals "where the ones are" (S(v) chosen to contain supp(E)).
Exact parameters: seed 12345, 20000 random trials."""
import itertools, math, random
def h(x):
    return 0.0 if x <= 0 or x >= 1 else -x*math.log2(x)-(1-x)*math.log2(1-x)
def ht(x): return h(min(x, 0.5))
def H(ps):
    s = sum(ps); return -sum(q/s*math.log2(q/s) for q in ps if q > 0) if s > 0 else 0.0
random.seed(12345)
worst = -1e9
for trial in range(20000):
    n = random.randint(2, 5); p = random.choice([random.random()*0.5, random.random()*0.05])
    es = list(itertools.product([0, 1], repeat=n))
    pe = [p**sum(e)*(1-p)**(n-sum(e)) for e in es]
    nv = random.randint(1, 12)
    subsets = [tuple(i for i in range(n) if (m >> i) & 1) for m in range(2**n)]
    S = [random.choice(subsets) for _ in range(nv)]
    if trial % 2:   # adversarial: V = a random superset of supp(E) (plus noise)
        K = []
        for e in es:
            row = [0.0]*nv
            for v in range(nv):
                if all(e[i] == 0 or i in S[v] for i in range(n)): row[v] = random.random()
            if sum(row) == 0: row = [random.random() for _ in range(nv)]
            K.append([r/sum(row) for r in row])
    else:
        K = []
        for e in es:
            row = [random.random()**3 for _ in range(nv)]; K.append([r/sum(row) for r in row])
    lhs = 0.0; ES = 0.0
    for v in range(nv):
        joint = {}
        pv = 0.0
        for ei, e in enumerate(es):
            w = pe[ei]*K[ei][v]; pv += w
            key = tuple(e[i] for i in S[v]); joint[key] = joint.get(key, 0.0) + w
        if pv > 0: lhs += pv*H(list(joint.values()))
        ES += pv*len(S[v])
    alpha = ES/n
    rhs = n*alpha*ht(p/alpha) if alpha > 0 else 0.0
    worst = max(worst, lhs - rhs)
    assert lhs <= rhs + 1e-9, (trial, n, p, lhs, rhs)
print('all 20000 trials satisfy the lemma; max(lhs-rhs) =', worst)
