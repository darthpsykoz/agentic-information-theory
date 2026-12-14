"""NON-CERTIFIED numerical illustrations for the paper (floating point / mpmath).
Nothing here is used in a proof; the corresponding statements in the paper are
labelled as numerical.

(1) BEC, first-order Markov inputs (Table in Remark on convergence):
    for t = 1 - eps, the exact first-order rate is
        C_0 - R(q) = t D(d) + t^2 sum_{k>=1} (1-t)^(k-1) I_k,
    with P(0|0) = q, P(0|1) = 1, d = q/(2-q), alpha = 1-q and
    E[Z_0 Z_k] = d^2 + (1-d^2)(-alpha)^k.  We minimise over q and print
    (C_0 - C_1)/t^(5/3), to be compared with c_s = 0.40627... (BEC).
(2) Memory budget of the renewal-cell construction (Remark after Theorem 5):
    best constant min { A_N^2/(2 lam^2) + lam J_N : N >= 1, (N+1) lam <= b },
    and the smallest b at which it falls below c_s.
Dependencies: mpmath (tested with 1.3.0).
"""
import mpmath as mp

mp.mp.dps = 30
LN2 = mp.log(2)


def D(u):
    u = mp.mpf(u)
    if u >= 1:
        return LN2
    return (1 + u) * mp.log(1 + u) / 2 + (1 - u) * mp.log(1 - u) / 2


def loss_first_order_bec(t, q):
    d = q / (2 - q)
    alpha = 1 - q
    total = t * D(d)
    w = mp.mpf(1)
    k = 1
    pz = {1: (1 + d) / 2, -1: (1 - d) / 2}
    while True:
        ck = d * d + (1 - d * d) * (-alpha) ** k
        Ik = mp.mpf(0)
        for z in (1, -1):
            for zp in (1, -1):
                p = (1 + d * z + d * zp + ck * z * zp) / 4
                if p > 0:
                    Ik += p * mp.log(p / (pz[z] * pz[zp]))
        total += t * t * w * Ik
        if Ik * w < mp.mpf(10) ** -25 and k > 10:
            break
        w *= (1 - t)
        k += 1
    return total


def first_order_table():
    print("(1) BEC first-order chains: t, optimal s*P(00)=s*d, (C_0 - C_1)/t^(5/3)  [limit 0.406270...]")
    for e in range(3, 9):
        t = mp.mpf(10) ** (-e)
        s = t ** (-mp.mpf(1) / 3)
        f = lambda a: loss_first_order_bec(t, 2 * a / s / (1 + a / s)) / t ** (mp.mpf(5) / 3)
        # golden-section search over a in [0.3, 0.8]  (q = 2a/(s+a) gives s*d = a exactly)
        lo, hi = mp.mpf("0.3"), mp.mpf("0.8")
        g = (mp.sqrt(5) - 1) / 2
        x1, x2 = hi - g * (hi - lo), lo + g * (hi - lo)
        f1, f2 = f(x1), f(x2)
        for _ in range(40):
            if f1 < f2:
                hi, x2, f2 = x2, x1, f1
                x1 = hi - g * (hi - lo)
                f1 = f(x1)
            else:
                lo, x1, f1 = x1, x2, f2
                x2 = lo + g * (hi - lo)
                f2 = f(x2)
        a = (lo + hi) / 2
        print("   t=1e-%d  s*d=%.5f  ratio=%.5f" % (e, float(a), float(f(a))))


def J_N(ch, N):
    F = D if ch == "BEC" else (lambda u: mp.mpf(u) ** 2 / 2)
    g1 = lambda x: F(1 - x + x / (2 * N + 1))
    g2 = lambda x: F((2 - x) ** 2 / (2 * N + 1))
    return mp.quad(g1, [0, 1]) + mp.quad(g2, [1, 2])


def memory_budget():
    Js = {"BEC": LN2 - mp.pi ** 2 / 24, "BSC": mp.mpf(1) / 4}
    J = {"BEC": LN2 - mp.mpf(1) / 2, "BSC": mp.mpf(1) / 6}
    print("(2) renewal-cell construction under memory budget m ~ b s (numerical, not certified)")
    for ch in ("BEC", "BSC"):
        cs = mp.mpf(3) / 2 * (Js[ch] / 2) ** (mp.mpf(2) / 3)
        cu = mp.mpf(3) / 2 * (J[ch] / 2) ** (mp.mpf(2) / 3)
        cache = {}

        def best(b):
            bestv = None
            for N in range(1, 2000):
                if N not in cache:
                    cache[N] = J_N(ch, N)
                A = mp.mpf(N + 7) / (2 * N + 1)
                lam = min((A ** 2 / cache[N]) ** (mp.mpf(1) / 3), mp.mpf(b) / (N + 1))
                v = A ** 2 / (2 * lam ** 2) + lam * cache[N]
                if bestv is None or v < bestv[0]:
                    bestv = (v, N, lam)
                if mp.mpf(b) / (N + 1) < mp.mpf("0.1"):
                    break
            return bestv
        lo, hi = mp.mpf(5), mp.mpf(60)
        for _ in range(40):
            mid = (lo + hi) / 2
            if best(mid)[0] < cs:
                hi = mid
            else:
                lo = mid
        print("   %s: construction beats c_s = %.6f once b > %.3f" % (ch, float(cs), float(hi)))
        for b in (21, 34, 68, 136):
            v, N, lam = best(b)
            print("   %s b=%3d: best constant %.5f (N=%d, lam=%.4f); b*(excess over c_*) = %.3f"
                  % (ch, b, float(v), N, float(lam), float(b * (v - cu))))


if __name__ == "__main__":
    first_order_table()
    memory_budget()
