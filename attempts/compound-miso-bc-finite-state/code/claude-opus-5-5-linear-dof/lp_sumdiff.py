#!/usr/bin/env python3
"""Max H(A-B) subject to H(A),H(B),H(A+B) <= 1 for jointly distributed (A,B) in a
torsion-free abelian group, relaxed to an entropy LP with copy constructions."""
import sys, time
from entlp import EntLP

# atoms: A1, A2, Z, A3, Z3   (copy 2 = conditionally independent copy of (A,Z) given Z;
#                              copy 3 = independent copy of (A,Z))
V = {
    'A1': (1, 0, 0, 0, 0), 'B1': (-1, 0, 1, 0, 0), 'Z': (0, 0, 1, 0, 0), 'D1': (2, 0, -1, 0, 0),
    'A2': (0, 1, 0, 0, 0), 'B2': (0, -1, 1, 0, 0), 'D2': (0, 2, -1, 0, 0),
    'A3': (0, 0, 0, 1, 0), 'B3': (0, 0, 0, -1, 1), 'Z3': (0, 0, 0, 0, 1), 'D3': (0, 0, 0, 2, -1),
    'A1+B3': (1, 0, 0, -1, 1), 'B1+B3': (-1, 0, 1, -1, 1), 'A1-B2': (1, 1, -1, 0, 0),
    'A1-A3': (1, 0, 0, -1, 0), 'B1-B3': (-1, 0, 1, 1, -1), 'A3+B1': (-1, 0, 1, 1, 0),
    'A1+A3': (1, 0, 0, 1, 0), 'A1-B3': (1, 0, 0, 1, -1), 'A1+A2': (1, 1, 0, 0, 0),
}


def run(names, use12=True, use3=True):
    lp = EntLP(names, [V[n] for n in names])
    t0 = time.time()
    lp.shannon(); lp.functional()
    have = set(names)
    w12 = [x for x in ('A1', 'B1', 'Z', 'D1') if x in have]
    if use12 and 'A2' in have:
        m = {'A1': 'A2', 'B1': 'B2', 'Z': 'Z', 'D1': 'D2'}
        lp.copy_map({k: v for k, v in m.items() if k in have and v in have})
        lp.indep(['A1'], ['A2'], ['Z'])
    if use3 and 'A3' in have:
        m = {'A1': 'A3', 'B1': 'B3', 'Z': 'Z3', 'D1': 'D3'}
        lp.copy_map({k: v for k, v in m.items() if k in have and v in have})
        rest = [x for x in names if V[x][3] == 0 and V[x][4] == 0]
        lp.indep(rest, ['A3', 'Z3'])
    ub = [({lp.H(['A1']): 1}, 1), ({lp.H(['B1']): 1}, 1), ({lp.H(['Z']): 1}, 1)]
    res = lp.solve({lp.H(['D1']): 1}, extra_ub=ub)
    print(len(names), names, 'status', res.status, 'max H(A-B) =', -res.fun if res.status == 0 else None,
          'time %.1fs' % (time.time() - t0), flush=True)
    return res


if __name__ == '__main__':
    run(['A1', 'B1', 'Z', 'D1'])
    run(['A1', 'B1', 'Z', 'D1', 'A2', 'B2', 'A1-B2'])
    run(['A1', 'B1', 'Z', 'D1', 'A2', 'B2', 'D2', 'A1-B2'])
    run(['A1', 'B1', 'Z', 'D1', 'A3', 'B3', 'Z3', 'A1+B3', 'B1+B3'])
