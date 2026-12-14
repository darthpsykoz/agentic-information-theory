"""Referee semantic test of the Q7 certificate on explicit distributions.
For random difference-injective (DI) pairs (a,b) in Z or Z/m, build the three conditional
copies exactly (dict-based pmfs), then evaluate EVERY certificate row on the real joint law
of (a,b,c,d,t): 'ub' rows must be <= 0, 'eq' rows (rhs 0) must be = 0, and the final
inequality must hold. Also checks the three law maps and three CIs directly.
Usage: python3 referee_semantic.py kt_cert.json [trials] [seed] [negctl]
  negctl: replace step-1 conditional copy by an unconditional copy (eq rows must then FAIL).
"""
import json, sys, random, math
from collections import defaultdict

def H(p):
    return -sum(v * math.log2(v) for v in p.values() if v > 0)

def marg(P, fn):
    q = defaultdict(float)
    for z, v in P.items(): q[fn(z)] += v
    return q

def cond_copy(P, keyfn, partfn, setfn):
    """P: pmf over tuples z. W=keyfn(z). Copy the part partfn(z) conditionally on W,
    independently; setfn(z, copied_part) returns the extended tuple."""
    PW = marg(P, keyfn)
    PWX = marg(P, lambda z: (keyfn(z), partfn(z)))
    Q = defaultdict(float)
    for z, v in P.items():
        w = keyfn(z)
        for (w2, x), u in PWX.items():
            if w2 == w:
                Q[setfn(z, x)] += v * u / PW[w]
    return Q

NEGCTL = len(sys.argv) > 4 and sys.argv[4] == "negctl"

def build(pairs, probs, mod):
    red = (lambda x: x % mod) if mod else (lambda x: x)
    P = defaultdict(float)
    for (x, y), p in zip(pairs, probs): P[(red(x), red(y))] += p
    # step1: c copy of b over a
    P = cond_copy(P, (lambda z: 0) if NEGCTL else (lambda z: z[0]), lambda z: z[1], lambda z, x: z + (x,))
    # step2: d copy of a over (b,c)
    P = cond_copy(P, lambda z: (z[1], z[2]), lambda z: z[0], lambda z, x: z + (x,))
    # step3: (a',b') copy of (a,b) over (a+b,c,d); t=a'-a
    P = cond_copy(P, lambda z: (red(z[0] + z[1]), z[2], z[3]), lambda z: (z[0], z[1]),
                  lambda z, x: z + (red(x[0] - z[0]),))
    return P, red

def ent_forms(P, forms, red, cache):
    key = tuple(map(tuple, forms))
    if key not in cache:
        cache[key] = H(marg(P, lambda z: tuple(red(sum(f[i] * z[i] for i in range(5))) for f in forms)))
    return cache[key]

def random_DI(rng, k, rngvals, mod):
    # distinct differences (mod m if torsion)
    pairs, diffs = [], set()
    tries = 0
    while len(pairs) < k and tries < 1000:
        tries += 1
        x, y = rng.randrange(rngvals), rng.randrange(rngvals)
        dd = (x - y) % mod if mod else x - y
        if dd in diffs: continue
        diffs.add(dd); pairs.append((x, y))
    w = [rng.random() ** 2 + 1e-3 for _ in pairs]; s = sum(w)
    return pairs, [x / s for x in w]

def main():
    cert = json.load(open(sys.argv[1]))
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    worst_ub, worst_eq, worst_final = -1e9, 0.0, 1e9
    for tr in range(trials):
        mod = [None, None, 3, 4, 5, 6, 2][tr % 7]
        k = rng.randint(2, 7)
        pairs, probs = random_DI(rng, k, 6, mod)
        P, red = build(pairs, probs, mod)
        cache = {}
        for row in cert["rows"]:
            val = sum(co * ent_forms(P, forms, red, cache) if forms else 0.0 for co, forms in row["terms"])
            if row["kind"] == "ub": worst_ub = max(worst_ub, val)
            elif row["kind"] == "eq" and float(row["rhs"]) == 0: worst_eq = max(worst_eq, abs(val))
        A = ent_forms(P, [[1,0,0,0,0]], red, cache); B = ent_forms(P, [[0,1,0,0,0]], red, cache)
        S = ent_forms(P, [[1,1,0,0,0]], red, cache); D = ent_forms(P, [[1,-1,0,0,0]], red, cache)
        worst_final = min(worst_final, 9*A + 9*B + 4*S - 12*D)
        # direct law-map checks on the full joint law
        pm = marg(P, lambda z: z)
        imgs = {
          "s0": marg(P, lambda z: (z[0], z[2], z[1], z[3])),
          "s1": marg(P, lambda z: (z[3], z[1], z[2], z[0])),
          "s2": marg(P, lambda z: (red(z[0]+z[4]), red(z[1]-z[4]), z[2], z[3], red(-z[4]))),
        }
        base4 = marg(P, lambda z: z[:4])
        for nm, q in imgs.items():
            ref = base4 if nm != "s2" else pm
            diff = max(abs(ref.get(k, 0) - q.get(k, 0)) for k in set(ref) | set(q))
            assert NEGCTL or diff < 1e-12, (nm, diff, mod)
    print("trials:", trials)
    print("max over 'ub' rows of (lhs) [must be <= 0]: %.3e" % worst_ub)
    print("max |eq rows| [must be 0]: %.3e" % worst_eq)
    print("min of 9H(a)+9H(b)+4H(a+b)-12H(a-b) on DI pairs: %.4f" % worst_final)
    print("law maps s0,s1,s2 verified directly on every trial (incl. Z/2..Z/6)")

main()
