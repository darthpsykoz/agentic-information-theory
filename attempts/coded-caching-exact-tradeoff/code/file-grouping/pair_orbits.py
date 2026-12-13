"""Exhaustive pair screen: first demand fixed, second demand over all orbits
(under the stabiliser of the first demand in S_N x S_K) with a prescribed number
of distinct requested files.  Each pair is fed to the symmetry-reduced Shannon
LP of ../t2-multidemand/find_t2.py (Tian 2018) at the MAN corner M = tN/K.

    python3 pair_orbits.py N K t d1 Ne [Ne ...] [--same12] [--skip S]

--same12 keeps only orbits having a representative in which users 1 and 2
request the same file (as in every known t = 2 certificate); --skip S drops
the first S orbits of the sorted list (to resume an interrupted run).

Prints one line per orbit: LP value, second demand, orbit size.  Floating-point
HiGHS screen only; no certificate is produced here.
"""
import os
import sys
import time
from itertools import permutations, product

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 't2-multidemand'))
sys.path.insert(0, os.path.join(HERE, '..', 'man-corner-lp'))
import caching_lp as lp  # noqa: E402
from find_t2 import PartialSymmetryLP  # noqa: E402


def main():
    N, K, t = map(int, sys.argv[1:4])
    d1 = tuple(int(c) - 1 for c in sys.argv[4])
    argv = sys.argv[5:]
    same12 = '--same12' in argv
    skip = int(argv[argv.index('--skip') + 1]) if '--skip' in argv else 0
    argv = [a for i, a in enumerate(argv)
            if a != '--same12' and a != '--skip' and (i == 0 or argv[i - 1] != '--skip')]
    nes = set(map(int, argv))
    files = range(N)
    unreq = [f for f in files if f not in d1]
    group = []
    for sg in permutations(range(K)):
        pi = {}
        ok = True
        for k in range(K):
            if pi.setdefault(d1[k], d1[sg[k]]) != d1[sg[k]]:
                ok = False
                break
        if not ok:
            continue
        for ext in permutations(unreq):
            p = dict(pi)
            p.update(zip(unreq, ext))
            group.append((p, sg))

    def act(g, d):
        p, sg = g
        e = [None] * K
        for k in range(K):
            e[sg[k]] = p[d[k]]
        return tuple(e)

    seen = set()
    reps = []
    for d in product(files, repeat=K):
        if len(set(d)) not in nes or d in seen or d == d1:
            continue
        orb = {act(g, d) for g in group}
        seen |= orb
        if d1 in orb:
            continue
        if same12 and not any(e[0] == e[1] for e in orb):
            continue
        reps.append((min(orb), len(orb)))
    reps.sort()
    reps = reps[skip:]
    print(f'# N={N} K={K} t={t} d1={sys.argv[4]} Ne={sorted(nes)} '
          f'same12={same12} skip={skip} orbits={len(reps)} |stab|={len(group)}', flush=True)
    orig = lp.linprog

    def ipm(*a, **kw):
        kw['method'] = 'highs-ipm'
        return orig(*a, **kw)
    lp.linprog = ipm
    M = t * N / K
    man = (K - t) / (t + 1)
    for d2, sz in reps:
        t0 = time.time()
        model = PartialSymmetryLP(N, K, [d1, d2])
        v, res = model.solve(M)
        s2 = ''.join(str(x + 1) for x in d2)
        flag = '  <== MAN' if v is not None and v > man - 1e-7 else ''
        print(f'{v:.6f} {s2} orbit={sz} [{time.time() - t0:.1f}s]{flag}', flush=True)


if __name__ == '__main__':
    main()
