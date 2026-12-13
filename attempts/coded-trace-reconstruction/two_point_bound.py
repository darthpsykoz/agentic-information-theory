"""Exact single-trace Bhattacharyya coefficients for the binary deletion channel
and the resulting two-point lower bound on T*(p, eps) (Claim 2 of
2026-12-12-claude-opus-5-5-two-point-converse.md).

For x in {0,1}^k, a trace w has probability P_x(w) = (1-p)^{|w|} p^{k-|w|} N(w,x),
where N(w,x) is the number of embeddings of w as a subsequence of x.
rho_k(p) = max_{x != y} sum_w sqrt(P_x(w) P_y(w)).  The bound is
    T*(p,eps) >= max_k  ln(1/(2 ln2 * k * 2^k * eps)) / (2 ln(1/rho_k(p)))
and, for k = 1, the exact form T* >= log_{1/p}(1/(2 ln2 eps)).
Double-precision floating point; not interval arithmetic.
usage: python3 two_point_bound.py KMAX
"""
import sys
import math
import numpy as np


def embed_counts(k):
    """V[x, idx(w)] = number of embeddings of w in x; idx(w) = 2^|w| - 1 + value(w)."""
    nx, nw = 1 << k, (1 << (k + 1)) - 1
    V = np.zeros((nx, nw))
    V[:, 0] = 1.0  # empty word
    xs = np.arange(nx)
    for i in range(k):  # append bit i (most significant first) of every x
        b = (xs >> (k - 1 - i)) & 1
        for L in range(i, -1, -1):  # descending in |w|: only old counts are used
            src = np.arange((1 << L) - 1, (1 << (L + 1)) - 1)
            base = (1 << (L + 1)) - 1
            vals = np.arange(1 << L)
            for bit in (0, 1):
                rows = np.nonzero(b == bit)[0]
                V[np.ix_(rows, base + 2 * vals + bit)] += V[np.ix_(rows, src)]
    lens = np.concatenate([[L] * (1 << L) for L in range(k + 1)])
    return V, lens


def rho(k, p, V, lens):
    w = (1 - p) ** lens * p ** (k - lens)
    S = np.sqrt(V * w[None, :])
    B = S @ S.T
    np.fill_diagonal(B, -1.0)
    i = np.unravel_index(np.argmax(B), B.shape)
    return B[i], i


def fmt(x, k):
    return format(int(x), '0%db' % k)


def brute_check(kmax=6, ps=(0.3, 0.5, 0.9)):
    """Independent check: enumerate all deletion masks and compare rho."""
    import itertools
    for k in range(1, kmax + 1):
        V, lens = embed_counts(k)
        strs = [fmt(i, k) for i in range(1 << k)]
        for p in ps:
            D = []
            for s in strs:
                d = {}
                for mask in itertools.product((0, 1), repeat=k):
                    w = ''.join(c for c, m in zip(s, mask) if m)
                    d[w] = d.get(w, 0.0) + (1 - p) ** sum(mask) * p ** (k - sum(mask))
                D.append(d)
            best = max(sum(math.sqrt(D[i].get(w, 0.0) * D[j][w]) for w in D[j])
                       for i in range(1 << k) for j in range(1 << k) if i != j)
            r, _ = rho(k, p, V, lens)
            assert abs(best - r) < 1e-12, (k, p, best, r)
    print(f"brute-force mask enumeration agrees for k <= {kmax}, p in {ps}")


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == '--check':
        brute_check()
        sys.exit(0)
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    ps = [0.1, 0.3, 0.5, 0.7, 0.9]
    epss = [1e-3, 1e-6, 1e-9, 1e-12, 1e-15]
    table = {}
    for k in range(1, kmax + 1):
        V, lens = embed_counts(k)
        # sanity: each row is a probability distribution for every p
        for p in ps:
            w = (1 - p) ** lens * p ** (k - lens)
            assert np.allclose((V * w[None, :]).sum(axis=1), 1.0)
            r, (a, b) = rho(k, p, V, lens)
            table[(k, p)] = r
            print(f"k={k:2d} p={p:.1f} rho={r:.12f} 1-rho={1 - r:.3e} "
                  f"pair={fmt(a, k)},{fmt(b, k)}", flush=True)
    print()
    for p in ps:
        for eps in epss:
            best, kb = -1.0, None
            for k in range(1, kmax + 1):
                num = math.log(1 / (2 * math.log(2) * k * 2 ** k * eps))
                if num <= 0:
                    continue
                if k == 1:  # exact TV form at k = 1
                    val = math.log(1 / (2 * math.log(2) * eps)) / math.log(1 / p)
                else:
                    val = num / (2 * math.log(1 / table[(k, p)]))
                if val > best:
                    best, kb = val, k
            floor = math.log(1 / (2 * math.log(2) * eps)) / math.log(1 / p)
            print(f"p={p:.1f} eps={eps:.0e}: T* >= {math.ceil(best)} "
                  f"(argmax k={kb}); k=1 floor {math.ceil(floor)}")
