"""Signed biased towers of the n=18 AG(2,3) record gate (numerical scan, float64).

For a sign pattern s in {+1,-1}^18, input i of the gate receives a function of mean s_i*nu and
the output must have mean nu (fixed point of E(nu) = E[g(Y)], Y_i of mean s_i*nu); the type -nu
uses the dual gate -g(-y), so one scalar recursion suffices.  At a fixed point nu with
a = J/(1-nu^2) > 1 the tower over a leaf of mean nu (entropy H0, influence I0) has limiting
ratio (H0 + D)/I0 with D = (s2*H(w) - J*h2(s2))/(J - s2), s2 = 1-nu^2, J = sum_i pi_i.
It beats lambda iff D > lambda*I0 - H0.  The leaf cost kappa(nu) = min(lambda*I0 - H0) is
estimated from explicit leaves on <=5 variables (dyadic means only) by linear interpolation,
which is a heuristic proxy, not a bound.

Unbiased inputs (s_i = 0, option 'zero') are fresh dictators; they enter D with Phi = -lambda.\n\nUsage: python3 pattern_scan.py [restarts=24] [seed=0] [zero]
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bcomp import *

LAM = 6.5218457109230465          # balanced record value H/(I-1) (Numaro 2026; certified elsewhere)
g, m = record()
N = 1 << m
PC = np.array([bin(x).count('1') for x in range(N)])
LEAFDIR = os.path.join(HERE, '..', 'fei-constant-search', 'leaves')


def leaf_costs():
    cost = {}
    def add(nu, H, I):
        nu = round(abs(nu), 12); c = LAM * I - H
        if c < cost.get(nu, 1e9): cost[nu] = c
    for k in range(1, 5):
        M = 1 << k
        for code in range(1, (1 << M) - 1):
            f = np.array([-1.0 if (code >> x) & 1 else 1.0 for x in range(M)])
            mu, H, I = plain_stats(f); add(mu, H, I)
    for fn in os.listdir(LEAFDIR):           # Pareto fronts on 5 variables, p = K/2^L
        K, D = fn[6:-4].split('_'); p = int(K) / int(D)
        for line in open(os.path.join(LEAFDIR, fn)):
            H0, I0 = map(float, line.split()); add(1 - 2 * p, H0, I0)
    add(1.0, 0.0, 0.0)
    xs = np.array(sorted(cost)); ys = np.array([cost[x] for x in xs])
    return xs, ys


XS, YS = leaf_costs()
kappa = lambda nu: np.interp(abs(nu), XS, YS)


def fixed_points(s):
    smask = sum(1 << i for i in range(m) if s[i] < 0)
    supp = sum(1 << i for i in range(m) if s[i] != 0); mp = bin(supp).count('1')
    cnt = np.bincount(PC[(np.arange(N) ^ smask) & supp], weights=g, minlength=mp + 1)[:mp + 1]
    E = lambda nu: (cnt * (1 + nu) ** (mp - np.arange(mp + 1)) * (1 - nu) ** np.arange(mp + 1)).sum() / N
    grid = np.linspace(1e-3, 1 - 1e-3, 400)
    v = np.array([E(t) - t for t in grid]); out = []
    for i in np.nonzero(np.sign(v[:-1]) != np.sign(v[1:]))[0]:
        lo, hi, flo = grid[i], grid[i + 1], v[i]
        for _ in range(55):
            mid = (lo + hi) / 2; fm = E(mid) - mid
            if np.sign(fm) == np.sign(flo): lo, flo = mid, fm
            else: hi = mid
        out.append((lo + hi) / 2)
    return out


def evaluate(s):
    best = (-1e9, float("nan"), float("nan"), float("nan"))
    for nu in fixed_points(s):
        H, pi, _ = gate_stats(g, m, np.asarray(s, float) * nu)
        s2 = 1 - nu * nu; sa = np.asarray(s) != 0
        J = pi[sa].sum(); J0 = pi[~sa].sum()          # unbiased inputs are dictators: Phi = -LAM
        if J / s2 <= 1: continue
        D = (s2 * (H - LAM * J0) - J * h2(s2)) / (J - s2)
        mg = D - kappa(nu)
        if mg > best[0]: best = (mg, nu, D, J / s2)
    return best


if __name__ == '__main__':
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    VALS = (-1, 0, 1) if (len(sys.argv) > 3 and sys.argv[3] == 'zero') else (-1, 1)
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    print('leaf cost proxy kappa at dyadic nu:', [(round(x, 4), round(y, 4)) for x, y in zip(XS, YS)])
    overall = []
    # phase 1: all 100 "kc core minus, kh host minus" patterns
    starts = []
    for kc in range(10):
        for kh in range(10):
            s = np.array([-1] * kc + [1] * (9 - kc) + [-1] * kh + [1] * (9 - kh))
            v = evaluate(s)
            if v[0] > -1e8: starts.append((v[0], kc, kh, s))
    starts.sort(key=lambda t: -t[0])
    print('structured patterns with a fixed point:', len(starts))
    for v, kc, kh, s in starts[:8]:
        print('  kc=%d kh=%d margin %+.5f' % (kc, kh, v))
    # phase 2: single-flip hill climbing from the best structured starts and random starts
    pool = [t[3] for t in starts[:R // 2]]
    while len(pool) < R:
        s = rng.choice([-1, 1], size=m)
        if evaluate(s)[0] > -1e8: pool.append(s)
    for r in range(R):
        s = pool[r].copy()
        cur = evaluate(s)
        improved = True
        while improved:
            improved = False
            for i in rng.permutation(m):
                for val in VALS:
                    if val == s[i]: continue
                    t = s.copy(); t[i] = val; v = evaluate(t)
                    if v[0] > cur[0] + 1e-12:
                        s, cur, improved = t, v, True
        overall.append((cur, ''.join('+' if x > 0 else ('-' if x < 0 else '0') for x in s)))
        print('restart %2d  margin D-kappa=%+.5f  nu=%.5f  D=%.5f  a=%.4f  %s' % ((r,) + tuple(cur) + (overall[-1][1],)), flush=True)
    overall.sort(key=lambda t: -t[0][0])
    print('BEST margin %+.6f at nu=%.6f D=%.6f pattern %s' % (overall[0][0][0], overall[0][0][1], overall[0][0][2], overall[0][1]))
