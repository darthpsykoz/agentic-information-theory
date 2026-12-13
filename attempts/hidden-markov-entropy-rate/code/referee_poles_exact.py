"""Independent referee check (stdlib only, no flint/sympy) of the high-noise pole claim.

Model (sign convention): a = 1-2*alpha, b = 1-2p, x = a^2, t = b^2.
F = ln2*(1 - Hbar_bits) = sum_{i>=1} w_i t^i m_i,  w_i = 1/(2i(2i-1)),  m_i = E U^{2i},
U = stationary predictor E[X_0 | Y_{<0}], update U' = a(U + s b)/(1 + s b U), P(s) = (1+sbU)/2.
Stationarity: m_i = x^i E g_i(U),  g_i(u) = (1/2) sum_s (u+sb)^{2i} (1+sbu)^{1-2i}.

Independence from the earlier scripts:
  * the kernel coefficients [t^l][u^{2j}] g_i are obtained by literally expanding the
    bivariate series (u, sb) with generalized binomial series, not by a closed formula;
  * Q(x) arithmetic uses denominators kept in factored cyclotomic form (no gcd at all):
    every element is N(x) / prod_d Phi_d(x)^{e_d}; this is legitimate because the only
    denominators created are 1 - x^i = -prod_{d|i} Phi_d.
Checks, for every n with 2n <= K:
  (R) Phi_n does not occur in the reduced denominator of c_k, k < 2n;
  (P) Phi_n occurs exactly once in the reduced denominator of c_{2n};
  (L) (1-x^n) c_{2n} - w_n kappa_{2n}^2 vanishes mod Phi_n (i.e. at every primitive n-th root).
Also prints c_2, c_3, c_4 and the Phi-exponents of den(c_k), and dumps the first
coefficients of the x-power series of every c_k (used by referee_block_entropy_check.py).

Usage:  python3 referee_poles_exact.py K [out.json]     (K = 16: ~30 s; K = 24: a few minutes)
"""
import json
import sys
from fractions import Fraction
from math import factorial

K = int(sys.argv[1]) if len(sys.argv) > 1 else 10
OUT = sys.argv[2] if len(sys.argv) > 2 else None


# ---------------- univariate polynomials over Q (lists, low degree first) -------------
def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(p, q):
    r = [Fraction(0)] * max(len(p), len(q))
    for i, c in enumerate(p):
        r[i] += c
    for i, c in enumerate(q):
        r[i] += c
    return trim(r)


def pmul(p, q):
    if not p or not q:
        return []
    r = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, c in enumerate(p):
        if c:
            for j, d in enumerate(q):
                r[i + j] += c * d
    return trim(r)


def pscale(p, c):
    return trim([c * v for v in p])


def pdivmod(p, q):
    p = list(p)
    out = [Fraction(0)] * max(len(p) - len(q) + 1, 1)
    lq = q[-1]
    while len(p) >= len(q) and p:
        c = p[-1] / lq
        k = len(p) - len(q)
        out[k] = c
        for i, d in enumerate(q):
            p[k + i] -= c * d
        trim(p)
    return trim(out), p


CYC = {}


def cyclo(d):
    if d not in CYC:
        p = [Fraction(-1)] + [Fraction(0)] * (d - 1) + [Fraction(1)]  # x^d - 1
        for e in range(1, d):
            if d % e == 0:
                p, r = pdivmod(p, cyclo(e))
                assert not r
        CYC[d] = p
    return CYC[d]


def ppow(p, e):
    r = [Fraction(1)]
    for _ in range(e):
        r = pmul(r, p)
    return r


# ---------------- Q(x) with factored cyclotomic denominators ---------------------------
class RF:
    __slots__ = ("num", "den")

    def __init__(self, num, den=None):
        self.num = trim(list(num))
        self.den = {d: e for d, e in (den or {}).items() if e > 0}
        if not self.num:
            self.den = {}

    def __add__(self, o):
        if not o.num:
            return self
        if not self.num:
            return o
        keys = set(self.den) | set(o.den)
        E = {d: max(self.den.get(d, 0), o.den.get(d, 0)) for d in keys}
        n1, n2 = self.num, o.num
        for d in keys:
            n1 = pmul(n1, ppow(cyclo(d), E[d] - self.den.get(d, 0)))
            n2 = pmul(n2, ppow(cyclo(d), E[d] - o.den.get(d, 0)))
        return RF(padd(n1, n2), E).reduce()

    def __mul__(self, o):
        if not self.num or not o.num:
            return RF([])
        den = dict(self.den)
        for d, e in o.den.items():
            den[d] = den.get(d, 0) + e
        return RF(pmul(self.num, o.num), den).reduce()

    def scale(self, c):
        return RF(pscale(self.num, Fraction(c)), self.den)

    def reduce(self):
        for d in list(self.den):
            while self.den.get(d, 0) > 0:
                q, r = pdivmod(self.num, cyclo(d))
                if r:
                    break
                self.num = q
                self.den[d] -= 1
            if self.den.get(d, 0) == 0:
                self.den.pop(d, None)
        return self

    def denpoly(self):
        p = [Fraction(1)]
        for d, e in self.den.items():
            p = pmul(p, ppow(cyclo(d), e))
        return p

    def series(self, N):
        """first N coefficients of the power series at x = 0."""
        den = self.denpoly()
        inv = [Fraction(0)] * N
        inv[0] = 1 / den[0]
        for k in range(1, N):
            s = sum(den[j] * inv[k - j] for j in range(1, min(k, len(den) - 1) + 1))
            inv[k] = -s / den[0]
        num = self.num + [Fraction(0)] * N
        return [sum(num[j] * inv[k - j] for j in range(k + 1)) for k in range(N)]


ZERO = RF([])
ONE = RF([Fraction(1)])


def d_elem(i):
    """d_i = x^i/(1-x^i) = -x^i / prod_{e|i} Phi_e."""
    num = [Fraction(0)] * i + [Fraction(-1)]
    return RF(num, {e: 1 for e in range(1, i + 1) if i % e == 0})


# ---------------- kernel by literal bivariate expansion ------------------------------
def gen_binom(alpha, r):
    v = Fraction(1)
    for k in range(r):
        v = v * (alpha - k) / (k + 1)
    return v


def kernel_coeffs(i, K):
    """Return dict (j, l) -> [t^l][u^{2j}] g_i(u) for j, l <= K, built by multiplying
    the two bivariate series in (u, c) with c = s*b and averaging over s = +-1."""
    # A(u,c) = (u + c)^{2i}  as dict (deg_u, deg_c) -> coeff
    A = {}
    for q in range(2 * i + 1):
        A[(q, 2 * i - q)] = Fraction(gen_binom(2 * i, q))
    # B(u,c) = (1 + c u)^{1-2i} truncated
    B = {}
    for r in range(0, 2 * K + 2):
        B[(r, r)] = gen_binom(1 - 2 * i, r)
    out = {}
    for (ua, ca), va in A.items():
        for (ub, cb), vb in B.items():
            du, dc = ua + ub, ca + cb
            if du % 2 or dc % 2:  # odd u-power is not needed; odd c-power averages to 0
                continue
            j, l = du // 2, dc // 2
            if j <= K and l <= K:
                out[(j, l)] = out.get((j, l), Fraction(0)) + va * vb
    return out


def main():
    w = {i: Fraction(1, 2 * i * (2 * i - 1)) for i in range(1, K + 1)}
    ker = {i: kernel_coeffs(i, K) for i in range(1, K + 1)}
    # sanity: leading orders T_ij = t^{|i-j|} (L_ij + O(t))
    from math import comb
    for i in range(1, K + 1):
        for j in range(0, K + 1):
            for l in range(0, abs(i - j)):
                assert ker[i].get((j, l), 0) == 0, (i, j, l)
            Lij = comb(2 * i, 2 * j) if j <= i else comb(2 * j - 2, 2 * i - 2)
            if abs(i - j) <= K:
                assert ker[i].get((j, abs(i - j)), 0) == Lij, (i, j)
    print("kernel leading-order structure T_ij = t^|i-j| (L_ij + O(t)) verified for i,j <=", K)

    dd = {i: d_elem(i) for i in range(1, K + 1)}
    # m[i][k] = [t^k] m_i
    m = {0: {0: ONE}}
    for i in range(1, K + 1):
        m[i] = {}
    for k in range(1, K + 1):
        for i in range(1, k + 1):
            acc = ZERO
            for j in range(0, k + 1):
                for l in range(1, k + 1):
                    c = ker[i].get((j, l), 0)
                    if c == 0:
                        continue
                    mj = m[j].get(k - l)
                    if mj is None or not mj.num:
                        continue
                    acc = acc + mj.scale(c)
            # (1 - x^i) m_{i,k} = x^i * acc   =>   m_{i,k} = d_i * acc
            m[i][k] = dd[i] * acc
    c = {}
    for k in range(1, K + 1):
        acc = ZERO
        for i in range(1, k + 1):
            mik = m[i].get(k - i)
            if mik is not None and mik.num:
                acc = acc + mik.scale(w[i])
        c[k] = acc

    # cumulants of log cosh
    N = 2 * (K // 2) + 2
    cosh = [Fraction(1, factorial(n)) if n % 2 == 0 else Fraction(0) for n in range(N + 1)]
    # log(1+h), h = cosh - 1
    h = cosh[:]
    h[0] = Fraction(0)
    logc = [Fraction(0)] * (N + 1)
    hp = [Fraction(1)] + [Fraction(0)] * N
    for r in range(1, N + 1):
        hp = [sum(hp[j] * h[n - j] for j in range(n + 1)) for n in range(N + 1)]
        for n in range(N + 1):
            logc[n] += Fraction((-1) ** (r + 1), r) * hp[n]
    kappa = {n: logc[2 * n] * factorial(2 * n) for n in range(1, K // 2 + 1)}

    def fmt(rf):
        num = " + ".join(f"({v})x^{e}" for e, v in enumerate(rf.num) if v)
        den = " * ".join(f"Phi{d}^{e}" for d, e in sorted(rf.den.items()))
        return f"[{num}] / [{den or 1}]"

    print("c_1 =", fmt(c[1]))
    for k in range(2, min(K, 4) + 1):
        print(f"c_{k} =", fmt(c[k]))
    # closed forms claimed in the earlier check, recomputed as RF and compared
    x = [Fraction(0), Fraction(1)]
    one_minus_x = RF([Fraction(1), Fraction(-1)])
    claimed = {
        2: RF(pscale(x, Fraction(1, 2)), {1: 1}).scale(-1),  # x/(2(1-x)) = -x/(2 Phi1)
        3: RF(pscale(pmul(x, x), Fraction(-1)), {1: 2}),     # -x^2/(1-x)^2 = -x^2/Phi1^2
        4: RF(pscale(pmul(pmul(x, x), [Fraction(7), Fraction(34), Fraction(43)]), Fraction(1, 12)),
              {1: 3, 2: 1}).scale(-1),  # (1-x)^3(1+x) = -Phi1^3 Phi2
    }
    for k, v in claimed.items():
        if k <= K:
            diff = c[k] + v.scale(-1)
            print(f"claimed closed form for c_{k}:", "MATCH" if not diff.num else "MISMATCH")

    ok = True
    for k in range(1, K + 1):
        print(f"den(c_{k}) Phi-exponents:", dict(sorted(c[k].den.items())))
    for n in range(1, K // 2 + 1):
        R = all(c[k].den.get(n, 0) == 0 for k in range(1, 2 * n))
        Pn = c[2 * n].den.get(n, 0) == 1
        # (1-x^n) c_{2n} = - prod_{e|n} Phi_e * c_{2n}
        mult = RF([Fraction(-1)])
        for e in range(1, n + 1):
            if n % e == 0:
                mult = mult * RF(cyclo(e))
        g = (mult * c[2 * n]).reduce()
        target = w[n] * kappa[n] ** 2
        # g - target, check numerator mod Phi_n == 0 (den of g coprime to Phi_n required)
        assert g.den.get(n, 0) == 0
        num = padd(g.num, pscale(g.denpoly(), -target))
        _, rem = pdivmod(num, cyclo(n))
        L = not rem
        print(f"n={n}: (R) {R}  (P) {Pn}  (L) {L}   w_n kappa_2n^2 = {target}  (kappa_{2*n} = {kappa[n]})")
        ok = ok and R and Pn and L
    print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
    if OUT:
        S = 40
        json.dump({str(k): [str(v) for v in c[k].series(S)] for k in c}, open(OUT, "w"))
        print("wrote x-series (first", S, "coefficients) of c_k to", OUT)


if __name__ == "__main__":
    main()
