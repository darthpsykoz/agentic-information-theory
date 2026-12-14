"""Independent (second-referee) recomputation of Proposition 1: a_m(1/2) <= I_U(1/2) <= b_m(1/2).

Written from the definitions, without reusing fair_rate_enclosure.py.

For an m-bit word x, every history (mask A, inserted bits Z) is enumerated explicitly
(3^m histories). At p = 1/2 a history with K missing insertions has prior weight
2^K / 4^m (q^K (p/2)^(m-K) with q = 1/2, p/2 = 1/4).

  g_m(x) = H(A_1 | Y):  given Y the posterior is uniform over the compatible histories
           (Y fixes K), so g_m(x) = sum_y P(y) h(n1(y)/n(y)), P(y) = n(y) 2^K / 4^m.
  f_m(x) = H(A_1 | Y_{1:m}):  W_a(pi) = sum of integer weights 2^K over histories with
           prefix pi and A_1 = a; f_m(x) = sum_pi (W0+W1)/4^m * h(W1/(W0+W1)).

Integer statistics are aggregated exactly over all words (complement symmetry: only
words with x_1 = 0 are enumerated, each counted twice), and the final finite sums are
evaluated in arb ball arithmetic (python-flint).  The endpoints are then rounded outward.

Independent consistency checks:
  * sum_{m'<=m} a_{m'} = E_U H_m(X) with H_m(x) = sum_y P(y) log2 n(y) (Lemma 2(i), averaged);
  * a_m nondecreasing, b_m >= a_M for all M >= m computed.

Usage: python3 -I referee_enclosure.py [MMAX [MMIN]]   (MMAX = 12: about 30 s on 10 cores)
"""
import sys
from collections import Counter
from multiprocessing import Pool

import numpy as np
from flint import arb, ctx

ctx.prec = 256


def histories(x):
    """Return (code, a1, K) arrays over all 3^m histories of word x.
    code = (1 << len) | bits (first output bit most significant)."""
    code = np.array([1], dtype=np.int64)
    a1 = None
    K = np.array([0], dtype=np.int64)
    for i, xi in enumerate(x):
        base = code * 2 + xi
        c_no = base                 # A_i = 1: no insertion
        c_z0 = base * 2             # A_i = 0, Z_i = 0
        c_z1 = base * 2 + 1         # A_i = 0, Z_i = 1
        code = np.concatenate([c_no, c_z0, c_z1])
        K = np.concatenate([K + 1, K, K])
        if i == 0:
            a1 = np.concatenate([np.ones(1, np.int64), np.zeros(2, np.int64)])
        else:
            a1 = np.concatenate([a1, a1, a1])
    return code, a1, K


def word_stats(args):
    m, xint = args
    x = [(xint >> (m - 1 - i)) & 1 for i in range(m)]
    code, a1, K = histories(x)
    # --- g: group by full output code ---
    order = np.argsort(code, kind="stable")
    cs, a1s, Ks = code[order], a1[order], K[order]
    starts = np.flatnonzero(np.r_[True, cs[1:] != cs[:-1]])
    n = np.diff(np.r_[starts, cs.size])
    n1 = np.add.reduceat(a1s, starts)
    Ky = Ks[starts]
    gkeys = Counter(zip(Ky.tolist(), n.tolist(), n1.tolist()))
    # --- f: group by first m output bits ---
    length = 2 * m - K
    prefix = (code >> (length - m)) - (1 << m)   # first m bits as integer
    w = np.left_shift(np.ones_like(K), K)          # 2^K, exact
    idx = prefix * 2 + a1
    tot = np.bincount(idx, weights=w.astype(np.float64), minlength=2 << m)
    tot = np.rint(tot).astype(np.int64)            # exact: sums < 2^53
    W0 = tot[0::2]
    W1 = tot[1::2]
    mask = (W0 + W1) > 0
    fkeys = Counter(zip(W0[mask].tolist(), W1[mask].tolist()))
    return gkeys, fkeys


def log2(v):
    return arb(v).log() / arb(2).log()


def h(num, den):
    """binary entropy of num/den, in bits, as an arb ball (num, den integers)."""
    if num == 0 or num == den:
        return arb(0)
    t = arb(num) / den
    return -(t * log2(t) + (1 - t) * log2(1 - t))


def compute(m, pool):
    words = [(m, xi) for xi in range(1 << (m - 1))]   # x_1 = 0
    G, F = Counter(), Counter()
    for gk, fk in pool.imap_unordered(word_stats, words, chunksize=4):
        G.update(gk)
        F.update(fk)
    four_m = arb(4) ** m
    nwords = arb(2) ** (m - 1)
    a = arb(0)
    HN = arb(0)
    for (K, n, n1), c in G.items():
        Py = arb(n) * (arb(2) ** K) / four_m
        a += c * Py * h(n1, n)
        HN += c * Py * log2(n)
    b = arb(0)
    for (W0, W1), c in F.items():
        b += c * (arb(W0 + W1) / four_m) * h(W1, W0 + W1)
    return a / nwords, b / nwords, HN / nwords


def _exact(v):
    """exact Fraction of an arb with zero radius (v.lower()/v.upper())."""
    from fractions import Fraction
    man, exp = v.mid().man_exp()
    man, exp = int(man), int(exp)
    return Fraction(man) * (Fraction(2) ** exp)


def down(x, d=6):
    """largest multiple of 10^-d that is <= every point of the ball x."""
    import math
    return math.floor(_exact(x.lower()) * 10 ** d) / 10 ** d


def up(x, d=6):
    """smallest multiple of 10^-d that is >= every point of the ball x."""
    import math
    return math.ceil(_exact(x.upper()) * 10 ** d) / 10 ** d


def main():
    mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    mmin = int(sys.argv[2]) if len(sys.argv) > 2 else 1   # optional: start at mmin (skips the sum check)
    res = {}
    with Pool() as pool:
        print(" m   a_m >= (down)   b_m <= (up)   |sum a - E H_m| rad")
        cum = arb(0)
        for m in range(mmin, mmax + 1):
            a, b, HN = compute(m, pool)
            cum += a
            diff = cum - HN
            if mmin == 1:
                assert diff.contains(0), (m, diff)
            res[m] = (a, b)
            print(f"{m:2d}   {down(a):.6f}        {up(b):.6f}      "
                  + (f"ok ({float(diff.rad()):.1e})" if mmin == 1 else "(sum check skipped)"), flush=True)
    ms = sorted(res)
    for i in ms:
        for j in ms:
            if j > i:
                assert res[i][0].upper() <= res[j][0].upper() + arb(10) ** -60  # a nondecreasing
            if j >= i:
                assert res[i][1].upper() >= res[j][0].lower(), (i, j)        # b_i >= a_j
    a, b = res[mmax]
    print(f"Certified: {down(a, 4):.4f} <= a_{mmax}(1/2) <= I_U(1/2) <= b_{mmax}(1/2) <= {up(b, 4):.4f}")


if __name__ == "__main__":
    main()
