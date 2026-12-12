"""Run-class Turan (Cauchy-Schwarz) bound for binary adversarial deletion codes.

S = words of length n with exactly r runs, N = |S| = 2*C(n-1, r-1).
For a subsequence z of length m = n - t with R runs, f_r(R) = #{y in S : z <= y}.
Every ordered confusable pair (x, y) in S (incl. x = y) has a common z, so
    E := sum_R 2*C(m-1, R-1) * f_r(R)^2  >=  #ordered pairs,
and Turan gives a t-deletion code of size >= N^2 / E inside S.

Supersequences of z are counted through the greedy (leftmost) embedding
    y = zb_1^{g_1} z_1 zb_2^{g_2} z_2 ... zb_m^{g_m} z_m w ,  zb_k = complement of z_k,
which is a bijection between supersequences and (g, w) with sum g + |w| = t.

Usage: python3 run_class_turan.py --check      (brute-force check of f for n <= 9)
       python3 run_class_turan.py n delta      (exact big-integer evaluation)
"""
import itertools
import math
import sys
from functools import lru_cache


def C(a, b):
    if b < 0 or a < 0 or b > a:
        return 0
    return math.comb(a, b)


def comps(G, k):
    """Number of compositions of G into k positive parts (k=0: G must be 0)."""
    if k == 0:
        return 1 if G == 0 else 0
    return C(G - 1, k - 1)


def tail_counts(tau):
    """dict added_runs -> count, for binary tails w of length tau appended after z_m.
    A tail with j runs adds j-1 runs if it starts with z_m, j otherwise."""
    if tau == 0:
        return {0: 1}
    d = {}
    for j in range(1, tau + 1):
        c = C(tau - 1, j - 1)
        d[j - 1] = d.get(j - 1, 0) + c
        d[j] = d.get(j, 0) + c
    return d


def f_all(m, t, R):
    """dict r -> number of length-(m+t) supersequences with exactly r runs of a fixed
    length-m word z with R runs (m >= 1)."""
    inrun = m - R          # positions k >= 2 with z_k = z_{k-1}: a nonzero gap adds 2 runs
    bnd = R - 1            # positions k >= 2 with z_k != z_{k-1}: a nonzero gap adds 0 runs
    out = {}
    tails = [tail_counts(tau) for tau in range(t + 1)]
    for e in (0, 1):       # nonzero gap before z_1 adds 1 run
        for a in range(0, min(inrun, t) + 1):
            ca = C(inrun, a)
            for b in range(0, min(bnd, t) + 1):
                cb = C(bnd, b)
                k = a + b + e
                for G in range(0, t + 1):
                    cg = comps(G, k)
                    if cg == 0:
                        continue
                    base = ca * cb * cg
                    for add, ct in tails[t - G].items():
                        r = R + 2 * a + e + add
                        out[r] = out.get(r, 0) + base * ct
    return out


def runs(s):
    return 1 + sum(1 for i in range(1, len(s)) if s[i] != s[i - 1]) if s else 0


def is_subseq(z, y):
    it = iter(y)
    return all(c in it for c in z)


def check(nmax=9):
    bad = 0
    tested = 0
    for n in range(2, nmax + 1):
        words = list(itertools.product((0, 1), repeat=n))
        for t in range(1, n):
            m = n - t
            for z in itertools.product((0, 1), repeat=m):
                brute = {}
                for y in words:
                    if is_subseq(z, y):
                        r = runs(y)
                        brute[r] = brute.get(r, 0) + 1
                f = {r: c for r, c in f_all(m, t, runs(z)).items() if c}
                tested += 1
                if f != brute:
                    bad += 1
    print(f"checked {tested} (n,t,z) cases, mismatches: {bad}")
    return bad == 0


def rate(n, delta):
    t = math.floor(delta * n)
    m = n - t
    fs = {R: f_all(m, t, R) for R in range(1, m + 1)}
    best = (-1.0, None)
    for r in range(1, n + 1):
        N = 2 * C(n - 1, r - 1)
        E = sum(2 * C(m - 1, R - 1) * fs[R].get(r, 0) ** 2 for R in range(1, m + 1))
        if E == 0:
            continue
        val = (2 * math.log2(N) - math.log2(E)) / n
        if val > best[0]:
            best = (val, r)
    # uniform (all words) Turan bound for comparison
    tot = sum(C(n, i) for i in range(t + 1))
    unif = (2 * n - m - 2 * math.log2(tot)) / n
    return best, unif


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--check":
        sys.exit(0 if check() else 1)
    n = int(sys.argv[1])
    delta = float(sys.argv[2])
    (val, r), unif = rate(n, delta)
    print(f"n={n} delta={delta} t={math.floor(delta*n)}: best run-class (1/n)log2(N^2/E)={val:.5f} at r={r} (r/n={r/n:.3f}); all-words Turan={unif:.5f}")
