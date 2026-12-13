"""Two-type cycles of signed record gates (numerical scan, float64).

Type A (output mean nu_A) is the record gate g with sign pattern sA applied to inputs of mean
nu_B; type B (output mean nu_B) is g with pattern sB applied to inputs of mean nu_A
(s_i = 0: unbiased dictator input; s_i = -1: the dual copy of the other type, mean -nu).
The composite G = g_A o g_B is one gate with fixed point nu_A; its tower gain is
    D_G = (sA2*H(w_G) - J_G*h2(sA2)) / (J_G - sA2),
    H(w_G) = H_A - LAM*J0_A + J_A * (H_B - LAM*J0_B - h2(sB2)) / sB2,  J_G = J_A * J_B / sB2,
where H_X, J_X, J0_X are the biased entropy, the summed inclusion probability of the biased
inputs and of the unbiased inputs of gate X.  (Unbiased dictator inputs carry Phi = -LAM.)
A tower beats LAM iff D_G > kappa(nu_A) (or the symmetric statement at type B).

Usage: python3 cycle_scan.py [restarts=12] [seed=0]
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bcomp import *
from pattern_scan import kappa, LAM, g, m, N, PC


def Epoly(s):
    smask = sum(1 << i for i in range(m) if s[i] < 0)
    supp = sum(1 << i for i in range(m) if s[i] != 0); mp = bin(supp).count('1')
    cnt = np.bincount(PC[(np.arange(N) ^ smask) & supp], weights=g, minlength=mp + 1)[:mp + 1]
    k = np.arange(mp + 1)
    return lambda nu: (cnt * (1 + nu) ** (mp - k) * (1 - nu) ** k).sum() / N


def gate(s, nu):
    H, pi, _ = gate_stats(g, m, np.asarray(s, float) * nu)
    sa = np.asarray(s) != 0
    return H, pi[sa].sum(), pi[~sa].sum()


def evaluate(sA, sB):
    EA, EB = Epoly(sA), Epoly(sB)
    F = lambda t: EA(EB(t)) - t
    grid = np.linspace(1e-3, 1 - 1e-3, 300); v = np.array([F(t) for t in grid])
    best = (-1e9, np.nan, np.nan, np.nan)
    for i in np.nonzero(np.sign(v[:-1]) != np.sign(v[1:]))[0]:
        lo, hi, flo = grid[i], grid[i + 1], v[i]
        for _ in range(55):
            mid = (lo + hi) / 2; fm = F(mid)
            if np.sign(fm) == np.sign(flo): lo, flo = mid, fm
            else: hi = mid
        nA = (lo + hi) / 2; nB = EB(nA)
        if not (0 < nB < 1): continue
        HA, JA, J0A = gate(sA, nB); HB, JB, J0B = gate(sB, nA)
        sA2, sB2 = 1 - nA ** 2, 1 - nB ** 2
        for (h1, j1, z1, s12, h2_, j2, z2, s22, nu) in [(HA, JA, J0A, sA2, HB, JB, J0B, sB2, nA),
                                                        (HB, JB, J0B, sB2, HA, JA, J0A, sA2, nB)]:
            HG = h1 - LAM * z1 + j1 * (h2_ - LAM * z2 - h2(s22)) / s22
            JG = j1 * j2 / s22
            if JG <= s12: continue
            D = (s12 * HG - JG * h2(s12)) / (JG - s12)
            mg = D - kappa(nu)
            if mg > best[0]: best = (mg, nu, D, JG / s12)
    return best


if __name__ == '__main__':
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    VALS = (-1, 0, 1)
    res = []
    for r in range(R):
        while True:
            sA = rng.choice(VALS, size=m, p=[0.3, 0.1, 0.6]); sB = rng.choice(VALS, size=m, p=[0.1, 0.1, 0.8])
            cur = evaluate(sA, sB)
            if cur[0] > -1e8: break
        improved = True
        while improved:
            improved = False
            for which in (0, 1):
                for i in rng.permutation(m):
                    for val in VALS:
                        s = (sA if which == 0 else sB)
                        if s[i] == val: continue
                        t = s.copy(); t[i] = val
                        v = evaluate(t, sB) if which == 0 else evaluate(sA, t)
                        if v[0] > cur[0] + 1e-12:
                            cur, improved = v, True
                            if which == 0: sA = t
                            else: sB = t
        enc = lambda s: ''.join('+' if x > 0 else ('-' if x < 0 else '0') for x in s)
        res.append((cur, enc(sA), enc(sB)))
        print('restart %2d margin %+.5f nu=%.5f D=%.5f a=%.4f  A=%s B=%s' % ((r,) + tuple(cur) + res[-1][1:]), flush=True)
    res.sort(key=lambda t: -t[0][0])
    print('BEST margin %+.6f' % res[0][0][0], res[0])
