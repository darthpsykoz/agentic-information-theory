#!/usr/bin/env python3
"""Independent referee checks for
attempts/mac-error-exponent/2026-12-12-claude-opus-5-5-bec-edge-affine.md
(written from scratch; does not import adder_edge_checks.py).

Binary adder MAC z = x1 + x2 (integer, coordinatewise). Words are ints < 2^n.
Exact arithmetic (Fraction / integers) for parts R1-R5; 50-digit decimal arithmetic for R7-R8;
double precision + scipy for R6 (Gallager E_0, heuristic claim only).

Run:  python3 referee_adder_edge_checks.py      (seed 13122026; ~1-2 min)

R1  Claim 1/2: distance-spectrum converse, EXHAUSTIVE over all pairs of *sets* for n=3
    (65,025 nonempty pairs) + random multisets n<=6; reports pairs where it is tight.
R2  Claim 3: P_c(cube, C2) == optimal BEC(1/2) correct prob. of C2, EXHAUSTIVE over all
    multisets C2 for n=3 (M2<=8) and all sets C2 for n=4; P_c(C1,C2) <= P_c(cube,C2)
    exhaustive over all multisets C1 of size 4 and all sets C2 for n=2, random for n=3,4.
R3  Claim 4: systematic C1 (random info set J, random parity), W >= Bin(k1,1/2) in the
    stochastic order (exact), and the finite-n bound for every w0.
R4  Claim 5: exact (A1) and the eps-form finite-n bound, with s := 2 - k1/n - log2(M2)/n.
R5  Claim 3/5 achievability: exact ensemble-average error of (cube or random affine C1,
    C2 uniform w/o replacement) by enumeration for n=3 vs union bound E min(1, 2^{W-ns}).
R6  Claim 8 (heuristic): rho*H_{1+rho}(X1+X2) maximised by uniform product inputs:
    dense grid + multistart local optimisation, rho in (0,1]; Gallager sum-rate closed form.
R7  Claims 3,6: exponent tables recomputed; E_sys sketch (Claim 6, second part) along
    gamma = delta^2 and gamma = delta^1.5.
R8  Claim 9: C_* to 30 digits.
R9  Claim 3 finite-n: exact -log2 of converse and achievability bounds at the edge, n<=4000.
"""
import itertools
import math
import random
from fractions import Fraction

random.seed(13122026)


def outs(C1, C2, n):
    # output word encoded as (xor, and) pair: z determines (x1^x2, x1&x2) and conversely
    return {(a ^ b, a & b) for a in C1 for b in C2}


def pc(C1, C2, n):
    return Fraction(len(outs(C1, C2, n)), len(C1) * len(C2))


def wt(x):
    return bin(x).count("1")


def converse(C1, C2, n):
    M = len(C1) * len(C2)
    cnt = [0] * (n + 1)
    for a in C1:
        for b in C2:
            cnt[wt(a ^ b)] += 1
    return sum(max(Fraction(0), Fraction(cnt[w] - math.comb(n, w) * 2 ** (n - w), M)) for w in range(n + 1))


def R1():
    n = 3
    N = 1 << n
    subsets = [[x for x in range(N) if (S >> x) & 1] for S in range(1, 1 << N)]
    tight = 0
    total = 0
    for C1 in subsets:
        for C2 in subsets:
            pe = 1 - pc(C1, C2, n)
            b = converse(C1, C2, n)
            assert pe >= b
            total += 1
            tight += (pe == b)
    print(f"R1 ok: Claim 2 exhaustive over {total} set pairs n=3; tight in {tight}")
    for _ in range(1500):
        n = random.randint(2, 6)
        N = 1 << n
        C1 = [random.randrange(N) for _ in range(random.randint(1, N))]
        C2 = [random.randrange(N) for _ in range(random.randint(1, N))]
        assert 1 - pc(C1, C2, n) >= converse(C1, C2, n)
    print("R1 ok: Claim 2 on 1500 random multiset pairs n<=6")


def bec_pc(C2, n):
    """Optimal correct-decoding prob. of multiset code C2 on BEC(1/2): average over
    erasure sets S of (#distinct unerased projections)/M2."""
    N = 1 << n
    tot = Fraction(0)
    for S in range(N):
        keep = (N - 1) ^ S
        tot += Fraction(len({x & keep for x in C2}), len(C2))
    return tot / N


def R2():
    n = 3
    N = 8
    cube = list(range(N))
    cnt = 0
    for M2 in range(1, 9):
        for C2 in itertools.combinations_with_replacement(range(N), M2):
            assert pc(cube, C2, n) == bec_pc(C2, n)
            cnt += 1
    n = 4
    N = 16
    cube = list(range(N))
    for S in range(1, 1 << N):
        C2 = [x for x in range(N) if (S >> x) & 1]
        assert pc(cube, C2, n) == bec_pc(C2, n)
        cnt += 1
    print(f"R2 ok: P_c(cube,C2) == BEC(1/2) optimum for {cnt} codes (n=3 all multisets, n=4 all sets)")
    # comparison P_c(C1,C2) <= P_c(cube,C2)
    n = 2
    N = 4
    for C1 in itertools.combinations_with_replacement(range(N), N):
        for S in range(1, 1 << N):
            C2 = [x for x in range(N) if (S >> x) & 1]
            assert pc(C1, C2, n) <= pc(range(N), C2, n)
    for _ in range(2000):
        n = random.choice([3, 4])
        N = 1 << n
        C1 = [random.randrange(N) for _ in range(N)]
        C2 = [random.randrange(N) for _ in range(random.randint(1, N))]
        assert pc(C1, C2, n) <= pc(range(N), C2, n)
    print("R2 ok: P_c(C1,C2) <= P_c(cube,C2), exhaustive n=2, 2000 random n=3,4")
    # minimum over C2 at each M2 for n=4 vs exhaustive min over (C1,C2) for n=2 (sanity)
    n = 2
    N = 4
    for M2 in range(1, 5):
        best_mac = max(pc(C1, C2, n) for C1 in itertools.combinations_with_replacement(range(N), N)
                       for C2 in itertools.combinations_with_replacement(range(N), M2))
        best_bec = max(bec_pc(C2, n) for C2 in itertools.combinations_with_replacement(range(N), M2))
        assert best_mac == best_bec
    print("R2 ok: n=2 min P_e over all (C1 multiset of size 4, C2 multiset) equals BEC optimum, M2<=4")


def binom_tail(k, t):
    if t <= 0:
        return Fraction(1)
    return Fraction(sum(math.comb(k, j) for j in range(t, k + 1)), 2 ** k)


def R3():
    for _ in range(600):
        n = random.randint(2, 7)
        N = 1 << n
        k1 = random.randint(1, n)
        J = random.sample(range(n), k1)
        rest = [i for i in range(n) if i not in J]
        C1 = []
        for u in range(1 << k1):
            x = 0
            for t, i in enumerate(J):
                if (u >> t) & 1:
                    x |= 1 << i
            for i in rest:  # arbitrary (nonlinear) parity
                if random.random() < 0.5:
                    x |= 1 << i
            C1.append(x)
        C2 = [random.randrange(N) for _ in range(random.randint(1, N))]
        M = len(C1) * len(C2)
        cnt = [0] * (n + 2)
        for a in C1:
            for b in C2:
                cnt[wt(a ^ b)] += 1
        pe = 1 - pc(C1, C2, n)
        for w0 in range(n + 2):
            tailW = Fraction(sum(cnt[w0:]), M)
            assert tailW >= binom_tail(k1, w0)
            b = binom_tail(k1, w0) - sum(Fraction(math.comb(n, w) * 2 ** (n - w), M) for w in range(w0, n + 1))
            assert pe >= b
    print("R3 ok: Claim 4 (stochastic domination + finite bound, all w0) on 600 random systematic instances")


def span(rows):
    V = {0}
    for r in rows:
        if r in V:
            return None
        V |= {v ^ r for v in V}
    return V


def R4():
    tested = 0
    nontriv = 0
    for _ in range(800):
        n = random.randint(3, 7)
        N = 1 << n
        k1 = random.randint(1, n)
        while True:
            V = span([random.randrange(1, N) for _ in range(k1)])
            if V is not None:
                break
        b = random.randrange(N)
        C1 = [b ^ v for v in V]
        M2 = random.randint(1, N)
        C2 = [random.randrange(N) for _ in range(M2)]
        pe = 1 - pc(C1, C2, n)
        # (A1)
        rep = lambda x: min(x ^ v for v in V)
        m = {}
        for x in C2:
            m[rep(x)] = m.get(rep(x), 0) + 1
        a1 = Fraction(0)
        for c, mc in m.items():
            cos = [b ^ c ^ v for v in V]
            a1 += Fraction(mc, M2) * sum(max(Fraction(0), 1 - Fraction(2 ** (n - wt(y)), mc)) for y in cos) / len(cos)
        assert pe >= a1
        s = 2 - k1 / n - math.log2(M2) / n
        for eps in [0.01, 0.05, 0.1, 0.2, 0.4]:
            thr = math.ceil(n * (s + eps) + 1 - 1e-12)
            factor = 0.5 * (1 - 2 ** (-n * eps))
            val = factor * float(binom_tail(k1, thr))
            assert float(pe) >= val - 1e-12, (n, k1, M2, eps, float(pe), val)
            tested += 1
            nontriv += val > 0
    print(f"R4 ok: (A1) on 800 affine instances; eps-form bound on {tested} cases ({nontriv} non-vacuous)")


def R5():
    # exact ensemble averages for n=3 by full enumeration
    n = 3
    N = 8
    s_of = lambda M1, M2: 2 - math.log2(M1) / n - math.log2(M2) / n
    # cube C1 (edge), C2 uniform w/o replacement of size M2: average over all subsets & labelings
    for M2 in range(1, 9):
        avg = Fraction(0)
        cnt = 0
        for C2 in itertools.combinations(range(N), M2):
            avg += 1 - pc(range(N), C2, n)
            cnt += 1
        avg /= cnt
        # union bound E min(1, (2^W - 1)(M2-1)/(2^n-1)), W ~ Bin(n,1/2)
        ub = sum(Fraction(math.comb(n, w), N) * min(Fraction(1), Fraction((2 ** w - 1) * (M2 - 1), N - 1)) for w in range(n + 1))
        assert avg <= ub
    # random affine C1 (all k1-dim subspaces V, all b), C2 uniform w/o replacement
    from itertools import combinations
    subspaces = {}
    for rows in itertools.product(range(1, N), repeat=2):
        V = span(list(rows))
        if V is not None:
            subspaces[frozenset(V)] = 1
    subspaces = list(subspaces)
    for M2 in range(1, 9):
        avg = Fraction(0)
        cnt = 0
        for V in subspaces:
            for b in range(N):
                C1 = [b ^ v for v in V]
                for C2 in combinations(range(N), M2):
                    avg += 1 - pc(C1, C2, n)
                    cnt += 1
        avg /= cnt
        M1 = 4
        ub = sum(Fraction(math.comb(n, w), N) * min(Fraction(1), Fraction((2 ** w - 1) * (M1 - 1) * (M2 - 1), (N - 1) ** 2)) for w in range(n + 1))
        assert avg <= ub, (M2, avg, ub)
    print("R5 ok: exact n=3 ensemble averages (cube / all 2-dim affine C1, C2 w/o replacement) <= union bounds")


def R6():
    import numpy as np
    from scipy.optimize import minimize

    def f(p, rho):
        p1, p2 = p
        P = np.array([(1 - p1) * (1 - p2), p1 * (1 - p2) + (1 - p1) * p2, p1 * p2])
        P = P[P > 0]
        return -math.log2(float(np.sum(P ** (1 + rho))))

    g = np.linspace(0, 1, 801)
    P1, P2 = np.meshgrid(g, g)
    Y0, Y1, Y2 = (1 - P1) * (1 - P2), P1 * (1 - P2) + (1 - P1) * P2, P1 * P2
    worst = -1.0
    for rho in np.concatenate([np.linspace(0.002, 1, 300)]):
        a = 1 + rho
        V = -np.log2(Y0 ** a + Y1 ** a + Y2 ** a)
        u = (1 + rho) - math.log2(1 + 2 ** (-rho))
        worst = max(worst, float(V.max()) - u)
        for _ in range(4):
            x0 = np.random.default_rng().random(2)
            r = minimize(lambda p: -f(np.clip(p, 0, 1), rho), x0, bounds=[(0, 1), (0, 1)])
            worst = max(worst, -r.fun - u)
    print(f"R6  Claim 8: max over 801^2 grid + local opt. of rho*H_(1+rho)(Y) minus uniform value, rho in (0,1]: {worst:.3e}")
    # Gallager sum-rate term with uniform inputs vs D(s)
    for s in [0.5001, 0.52, 0.55, 0.6, 0.65, 2 / 3, 0.7, 0.8]:
        rho = np.linspace(0, 1, 200001)
        val = float(np.max((1 + rho) - np.log2(1 + 2 ** (-rho)) - rho * (2 - s)))
        Ds = 1 - (-(s * math.log2(s) + (1 - s) * math.log2(1 - s)))
        alt = Ds if s <= 2 / 3 else s - math.log2(1.5)
        assert abs(val - alt) < 1e-9, (s, val, alt)
    print("R6 ok: max_rho [E0_unif(rho) - rho(R1+R2)] = D(s) for s<=2/3, s - log2(3/2) beyond")



class _DecMP:
    """Minimal mpmath stand-in on the stdlib decimal module (mpmath is not installed here)."""
    def __init__(self, digits=50):
        import decimal
        self.decimal = decimal
        decimal.getcontext().prec = digits
        self.inf = decimal.Decimal("Infinity")

    def mpf(self, x):
        return self.decimal.Decimal(str(x)) if not isinstance(x, self.decimal.Decimal) else x

    def log(self, x, base=None):
        x = self.mpf(x)
        r = x.ln()
        return r / self.mpf(base).ln() if base is not None else r

    def sqrt(self, x):
        return self.mpf(x).sqrt()

    def nstr(self, x, k):
        return format(x, f".{k}g")


def R7():
    mp = _DecMP(50)
    L = mp.log(2)
    h = lambda x: -(x * mp.log(x, 2) + (1 - x) * mp.log(1 - x, 2))
    D = lambda x: 1 - h(x)
    print("R7  Claim 6 table: (R1,R2)  D(s)  R1 D(s/R1)  ratio")
    for R1, R2 in [(1, 0.45), (0.999, 0.491), (0.99, 0.46), (0.98, 0.47), (0.95, 0.5), (0.9, 0.55), (0.75, 0.70)]:
        R1 = mp.mpf(R1); R2 = mp.mpf(R2)
        s = 2 - R1 - R2
        lo, up = D(s), R1 * D(s / R1)
        print(f"     ({float(R1)},{float(R2)})  {float(lo):.6f}  {float(up):.6f}  {float(up/lo):.4f}")
    # expansion check of Claim 6
    for d, g in [(1e-2, 1e-3), (1e-3, 1e-5), (1e-3, 1e-3)]:
        d = mp.mpf(d); g = mp.mpf(g)
        R1 = 1 - g; s = mp.mpf(1) / 2 + d
        exact = R1 * D(s / R1)
        approx = 2 / L * (d + g / 2) ** 2 / (1 - g)
        print(f"     expansion delta={float(d)}, gamma={float(g)}: exact/approx - 1 = {float(exact/approx - 1):.3e}")
    # E_sys sketch: inf over admissible x of R1 D(x/R1), along gamma = delta^2 and delta^1.5
    def esys(R1, R2):
        s = 2 - R1 - R2
        # condition F(x) = D(x)+x-s - R1 D(x/R1) > 0; R1 D(x/R1) increasing in x, so the inf is at
        # the smallest admissible x: find it by bisection on F (F(s)<0 for R1<1), F increasing near s.
        lo_x = max(s, mp.mpf(1) / 3)
        F = lambda x: D(x) + x - s - R1 * D(x / R1)
        if F(lo_x) > 0:
            return R1 * D(lo_x / R1)
        hi_x = lo_x
        step = mp.mpf("1e-12")
        while F(hi_x) <= 0:
            hi_x = lo_x + step
            step *= 2
            if hi_x >= R1:
                return mp.inf
        a, b = lo_x, hi_x
        for _ in range(200):
            c = (a + b) / 2
            if F(c) > 0:
                b = c
            else:
                a = c
        return R1 * D(b / R1)
    print("R7  E_sys sketch: ratio E_sys_upper / ((2/L) delta^2)")
    for expo in [2, 1.5]:
        row = []
        for d in [1e-1, 3e-2, 1e-2, 3e-3, 1e-3]:
            d = mp.mpf(d); g = d ** mp.mpf(expo)
            R1 = 1 - g; R2 = mp.mpf(3) / 2 - d - R1
            row.append(float(esys(R1, R2) / (2 / L * d ** 2)))
        print(f"     gamma=delta^{expo}: " + "  ".join(f"{r:.4f}" for r in row))
    print("R7  edge value 1-h(1/2+delta) / ((2/L) delta^2):",
          [float(D(mp.mpf(1)/2 + d) / (2 / L * d * d)) for d in [mp.mpf('0.1'), mp.mpf('0.01'), mp.mpf('0.001')]])


def R8():
    mp = _DecMP(50)
    L = mp.log(2)
    A = 2 / L - 1
    K0 = 4 / (2 - L)
    k0 = 4 * (A + 1) / ((A - 1) * L)
    b = k0 * mp.sqrt(K0) / 2
    c = k0 * (1 / A + K0 / 2)
    r = (b + mp.sqrt(b * b + 4 * c)) / 2
    print(f"R8  C_* = {mp.nstr(r * r, 30)}   (A={mp.nstr(A,12)}, K0={mp.nstr(K0,12)}, k0={mp.nstr(k0,12)}); C_*/(2/ln2) = {mp.nstr(r*r/(2/L),8)}")


def R9():
    # edge: converse sum_w C(n,w)2^-n (1 - 2^{n-w}/M2)_+ ; achievability E min(1, (2^W - 1)(M2-1)/(2^n-1))
    from math import comb, log2
    for R2 in [0.4, 0.45]:
        target = 1 - (-(R2 * log2(R2) + (1 - R2) * log2(1 - R2)))
        row = []
        for n in [260, 1000, 4000]:
            k2 = round(n * R2)
            assert abs(n * R2 - k2) < 1e-9  # n*R2 integer, so M2 = ceil(2^{nR2}) = 2^k2
            M2 = 2 ** k2
            N = 2 ** n
            conv = Fraction(0)
            ach = Fraction(0)
            for w in range(n + 1):
                cw = comb(n, w)
                t = 1 - Fraction(2 ** (n - w), M2)
                if t > 0:
                    conv += cw * t
                ach += cw * min(Fraction(1), Fraction((2 ** w - 1) * (M2 - 1), N - 1))
            conv /= N
            ach /= N
            ec = -(conv.numerator.bit_length() - conv.denominator.bit_length()) / n
            ea = -(ach.numerator.bit_length() - ach.denominator.bit_length()) / n
            row.append((n, round(ec, 4), round(ea, 4)))
        print(f"R9  edge R2={R2}: target 1-h(R2)={target:.4f}; (n, -log2(conv)/n, -log2(ach)/n) ~ {row}")


if __name__ == "__main__":
    R1(); R2(); R3(); R4(); R5(); R6(); R7(); R8(); R9()
