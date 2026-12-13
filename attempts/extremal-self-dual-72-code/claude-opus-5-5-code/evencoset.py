from fractions import Fraction as F
from coset import K, solve
Ws = [16, 20, 24, 28, 32, 36]
def coef(j, w):
    return F(K(j, w), 2**36) if w == 36 else F(K(j, w), 2**35)
def dist(low):  # low = (a0,a2,a4,a6,a8,a10)
    js = (0, 2, 4, 6, 8, 10)
    rhs = [low[i] - F(K(j, 0), 2**35) for i, j in enumerate(js)]
    S = solve([[coef(j, w) for w in Ws] for j in js], rhs)
    return S, {j: F(K(j, 0), 2**35) + sum(s*coef(j, w) for s, w in zip(S, Ws)) for j in range(0, 73, 2)}
def feasible(low):
    S, a = dist(low)
    return all(v >= 0 and v.denominator == 1 for v in a.values())
if __name__ == '__main__':
    assert feasible((1, 0, 0, 0, 0, 0)) # the code itself: a16 etc
    S, a = dist((1, 0, 0, 0, 0, 0)); print('code check', a[16], a[20])
    print('6-set leader, m feasible:', [m for m in range(0, 200) if feasible((0, 0, 0, 1, 0, m))])
    print('8-set cosets, a8 feasible (a10=0):', [k for k in range(0, 20) if feasible((0, 0, 0, 0, k, 0))])
    print('4-set leader:', [m for m in range(0, 200) if feasible((0, 0, 1, 0, 0, m))])
    print('2-set leader:', [m for m in range(0, 200) if feasible((0, 1, 0, 0, 0, m))])
