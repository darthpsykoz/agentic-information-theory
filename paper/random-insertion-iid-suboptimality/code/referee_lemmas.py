"""Independent (second-referee) finite checks of Lemma 4, Lemma 5 and Table II.

Written from the paper's definitions, without reusing the drafter's scripts.

[L5]  Lemma 5 (constant words): for every word x of length N (N = 3, 6 at four values of p,
      N = 9 at p = 1/2), H_N(0^N) - H_N(x) >= (G(x) p q^2/2)^2/(N ln 2), and the averaged form
      H_N(0^N) >= E_U H_N + N delta.  Here H_N(x) = sum_y P(y) log2 n(y): given Y = y the
      posterior is uniform over the n(y) compatible histories, because y fixes K.
[PAIR] The pairing claim inside the proof of Lemma 5, checked directly: with the hybrid outputs
      Y^(j), sum_j E min{alpha_j(W), beta_j(W)} >= G(x) p q^2/2 (exact rationals), together with the
      one-step identity H(Y^(j-1)) - H(Y^(j)) = E[h(beta + gamma/2) - h(gamma/2)] and the
      telescoping identity (3)  (N = 3, 6; p = 1/2, 1/5).
[L4]  Step 5 of Lemma 4: E N(X, pi, A) <= 2, by brute force over all masks A (prior weights,
      exact) and all uniform prefixes pi (k <= 5), and the forest property (k <= 7).
[TAB] Table II: Kbar(p) <= printed value, delta(p) >= printed value, N delta >= 2 Kbar + 1 for the
      printed N, N a multiple of three, and the printed log2-gap exponent is a valid lower bound.

All logarithms are arb balls (python-flint); all probabilities are exact rationals.
Usage: python3 -I referee_lemmas.py [--quick]   (--quick skips N = 9, which takes ~15 min)
"""
from fractions import Fraction as Fr
from itertools import product
from collections import defaultdict

from flint import arb, ctx

ctx.prec = 200
LN2 = arb(2).log()


def lg(v):
    if isinstance(v, Fr):
        return (arb(v.numerator) / v.denominator).log() / LN2
    return arb(v).log() / LN2


def hb_arb(t):
    """binary entropy (bits) of an exact rational t in [0,1]."""
    if t == 0 or t == 1:
        return arb(0)
    t = arb(t.numerator) / t.denominator
    return -(t * lg(t) + (1 - t) * lg(1 - t))


def histories(N, p):
    """all histories: list of (mask tuple A (1 = no insertion), inserted bits dict, prob)."""
    q = 1 - p
    out = []
    for sites in product(range(3), repeat=N):        # 0: A=1, 1: insert 0, 2: insert 1
        prob = Fr(1)
        for s in sites:
            prob *= q if s == 0 else p / 2
        out.append((sites, prob))
    return out


def emit(x, sites, zero_upto=0):
    """output of word x under history; genuine bits at output positions <= zero_upto become 0.
    returns (tuple of bits, tuple of flags: index of genuine bit or -1 for inserted)."""
    y, tag = [], []
    for i, s in enumerate(sites):
        pos = len(y) + 1
        y.append(0 if pos <= zero_upto else x[i])
        tag.append(i)
        if s:
            y.append(s - 1)
            tag.append(-1)
    return tuple(y), tuple(tag)


def HN(x, H):
    n = defaultdict(int)
    P = defaultdict(Fr)
    for sites, prob in H:
        y, _ = emit(x, sites)
        n[y] += 1
        P[y] += prob
    return sum((arb(P[y].numerator) / P[y].denominator) * lg(n[y]) for y in n)


def G(x):
    return sum(1 for g in range(len(x) // 3) if x[3 * g + 1] != x[3 * g + 2])


def check_L5(N, p, words=None):
    H = histories(N, p)
    q = 1 - p
    h0 = HN((0,) * N, H)
    if words is None:
        words = list(product((0, 1), repeat=N))
    ratios = []
    tot = arb(0)
    for x in words:
        hx = HN(x, H)
        tot += hx
        bound = (arb(G(x)) * arb(p.numerator) / p.denominator * (arb(q.numerator) / q.denominator) ** 2 / 2) ** 2 / (N * LN2)
        diff = h0 - hx
        if G(x) == 0:
            assert diff.upper() >= 0 and float(diff.lower().mid()) > -1e-40, (N, p, x)  # diff >= 0 up to ball radius
        else:
            assert diff > bound, (N, p, x)
        if G(x) > 0:
            ratios.append(diff / bound)
    EH = tot / len(words)
    pa, qa = arb(p.numerator) / p.denominator, arb(q.numerator) / q.denominator
    delta = pa ** 2 * qa ** 4 / (144 * LN2)
    assert h0 >= EH + N * delta
    return len(words), min(ratios, key=lambda r: float(r.mid()))


def check_pairing(N, p):
    """direct check of sum_j E min(alpha_j, beta_j) >= G(x) p q^2 / 2 and of the one-step identity."""
    H = histories(N, p)
    q = 1 - p
    worst = None
    for x in product((0, 1), repeat=N):
        total_min = Fr(0)
        steps = []
        for j in range(1, 2 * N + 1):
            # law of (W, value at j, type) under Y^(j-1); W = (S, other coords)
            cell = defaultdict(lambda: [Fr(0), Fr(0), Fr(0)])   # alpha, beta, gamma masses
            HYprev = defaultdict(Fr)
            HYnext = defaultdict(Fr)
            for sites, prob in H:
                y, tag = emit(x, sites, zero_upto=j - 1)
                y2, _ = emit(x, sites, zero_upto=j)
                HYprev[y] += prob
                HYnext[y2] += prob
                if j > len(y):
                    w = (len(y), y)
                    cell[w][2] += prob
                    continue
                w = (len(y), y[:j - 1] + y[j:])
                if tag[j - 1] >= 0:
                    cell[w][0 if y[j - 1] == 0 else 1] += prob
                else:
                    cell[w][2] += prob
            total_min += sum(min(c[0], c[1]) for c in cell.values())
            # one-step identity
            lhs = (sum(-(arb(v.numerator) / v.denominator) * lg(v) for v in HYprev.values())
                   - sum(-(arb(v.numerator) / v.denominator) * lg(v) for v in HYnext.values()))
            rhs = arb(0)
            for c in cell.values():
                Pw = c[0] + c[1] + c[2]
                al, be, ga = c[0] / Pw, c[1] / Pw, c[2] / Pw
                rhs += (arb(Pw.numerator) / Pw.denominator) * (hb_arb(be + ga / 2) - hb_arb(ga / 2))
                # strong concavity, item 4 of Appendix A
                assert hb_arb(be + ga / 2) - hb_arb(ga / 2) + arb(10) ** -50 >= 2 * arb((al * be).numerator) / (al * be).denominator / LN2
            assert (lhs - rhs).contains(0) or abs(float((lhs - rhs).mid())) < 1e-40, (x, j)
            steps.append(lhs)
        # telescoping identity (3)
        tel = sum(steps, arb(0))
        d = HN((0,) * N, H) - HN(x, H)
        assert abs(float((tel - d).mid())) < 1e-40
        need = G(x) * p * q * q / 2
        assert total_min >= need, (x, total_min, need)
        if need > 0:
            r = total_min / need
            worst = r if worst is None else min(worst, r)
    return worst


def check_L4(kmax_brute=5, kmax_forest=7):
    """E N <= 2 (brute force over pi) and the forest property."""
    for k in range(2, kmax_forest + 1):
        masks = list(product((0, 1), repeat=k))       # 1 = no insertion
        def cum(a):
            L, out = 0, []
            for ai in a:
                L += 2 - ai
                out.append(L)
            return out
        C = {a: cum(a) for a in masks}
        for A in masks:
            for al in masks:
                if any(C[A][j] == C[al][j] for j in range(k)):
                    continue
                # edges P_A(i) -> P_al(i), i = 2..k, union-find for cycles
                par = {}
                def f(u):
                    while par.get(u, u) != u:
                        u = par[u]
                    return u
                for i in range(2, k + 1):
                    u, v = 1 + C[A][i - 2], 1 + C[al][i - 2]
                    assert u != v
                    ru, rv = f(u), f(v)
                    assert ru != rv, "cycle"
                    par[ru] = rv
        if k <= kmax_brute:
            m = 2 * k
            for p in (Fr(1, 2), Fr(1, 5), Fr(4, 5)):
                q = 1 - p
                EN = Fr(0)
                for A in masks:
                    wA = Fr(1)
                    for a in A:
                        wA *= q if a else p
                    cnt = 0
                    for pi in product((0, 1), repeat=m):
                        X = [pi[(1 + C[A][i - 2]) - 1] if i >= 2 else None for i in range(1, k + 1)]
                        for al in masks:
                            if any(C[A][j] == C[al][j] for j in range(k)):
                                continue
                            if all(pi[C[al][i - 2]] == X[i - 1] for i in range(2, k + 1)):
                                cnt += 1
                    EN += wA * Fr(cnt, 2 ** m)
                assert EN <= 2, (k, p, EN)
    return True


def table():
    import math
    rows = [(Fr(1, 10), "1438.83", "6.573e-5", 43793196, -43793224),
            (Fr(1, 4), "987.03", "1.981e-4", 9968781, -9968807),
            (Fr(1, 2), "830.04", "1.565e-4", 10611021, -10611047),
            (Fr(3, 4), "987.03", "2.201e-5", 89719005, -89719034),
            (Fr(9, 10), "1438.83", "8.115e-7", 3547248717, -3547248752)]
    out = []
    for p, Kp, dp, N, ex in rows:
        pa = arb(p.numerator) / p.denominator
        qa = 1 - pa
        pq = pa * qa
        rho = pq / 2
        hp = -(pa * lg(pa) + qa * lg(qa))

        def hbar(u):
            if u >= arb(1) / 2:            # decided ball comparisons only
                return arb(1)
            assert u < arb(1) / 2
            return -(u * lg(u) + (1 - u) * lg(1 - u))

        r = (-pq / 16).exp()
        # find D with 4 r^(D+1) <= 1/2 and a tiny tail
        D = int(float(((arb(8).log() + 250) / (pq / 16)).mid()))
        assert 4 * r ** (D + 1) <= arb(1) / 2
        S = arb(0)
        for d in range(0, D + 1):
            u = 2 * (-(d * rho / 8)).exp() + 2 ** (1 - d * rho / 2)
            t = hbar(u)
            term = t if t < hp else hp   # either value is >= min{h(p), hbar(u)}

            S += (3 if d == 0 else 4) * term
        tail = 16 * (r ** (D + 1) / (1 - r) * lg(arb(1).exp() / 4)
                     + pq * lg(arb(1).exp()) / 16 * r ** (D + 1) * ((D + 1) - D * r) / (1 - r) ** 2)
        Kbar = S + tail
        assert Kbar.upper() <= arb(Kp), (p, Kbar)
        delta = pa ** 2 * qa ** 4 / (144 * LN2)
        assert delta.lower() >= arb(dp), (p, delta)
        assert N % 3 == 0
        assert N * delta.lower() >= 2 * Kbar.upper() + 1, (p, N)
        # minimality among multiples of 3 (informational)
        Nmin = N
        while (Nmin - 3) * delta.lower() >= 2 * Kbar.upper() + 1:
            Nmin -= 3
        # exponent: log2(ln2/(4N(2^N-1))) > log2(ln2/(4N)) - N
        lgap = lg(LN2 / (4 * N)) - N
        assert lgap.lower() >= ex, (p, lgap)
        assert math.floor(float(lgap.lower().mid())) == ex
        out.append((p, Kbar, delta, N, Nmin, lgap))
    return out


if __name__ == "__main__":
    for N, ps in ((3, (Fr(1, 5), Fr(1, 2), Fr(3, 4), Fr(9, 10))), (6, (Fr(1, 5), Fr(1, 2), Fr(3, 4), Fr(9, 10)))):
        for p in ps:
            n, r = check_L5(N, p)
            print(f"[L5] N={N} p={p}: {n} words pass, min actual/bound = {float(r.mid()):.2f}", flush=True)
    import sys
    if "--quick" not in sys.argv:   # N = 9 takes about 15 minutes
        words9 = [x for x in product((0, 1), repeat=9) if x[0] == 0]
        n, r = check_L5(9, Fr(1, 2), words9)
        print(f"[L5] N=9 p=1/2: {n} words (x_1=0) pass, min actual/bound = {float(r.mid()):.2f}", flush=True)
    for N in (3, 6):
        for p in (Fr(1, 2), Fr(1, 5)):
            w = check_pairing(N, p)
            print(f"[PAIR] N={N} p={p}: one-step, telescoping, strong concavity and pairing pass; "
                  f"min (sum_j E min)/(G p q^2/2) = {float(w):.3f}", flush=True)
    check_L4()
    print("[L4] forest property k<=7 and E N <= 2 (brute force, k<=5, p in {1/2,1/5,4/5}) pass", flush=True)
    for p, K, dl, N, Nmin, lgap in table():
        print(f"[TAB] p={str(p):5s} Kbar in [{float(K.lower().mid()):.4f}, {float(K.upper().mid()):.4f}]  "
              f"delta >= {float(dl.lower().mid()):.6e}  N={N} (least certified multiple of 3: {Nmin})  "
              f"log2 gap >= {float(lgap.lower().mid()):.2f}")
    print("ALL REFEREE CHECKS PASSED")
