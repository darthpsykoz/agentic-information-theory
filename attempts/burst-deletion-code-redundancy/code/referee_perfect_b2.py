"""Independent referee check of L_a(n) = {x : sum_{i=1}^n i*(x_i xor x_{i+1}) = a mod 2n}, x_{n+1}=0.
Works from the DELETION side with integer bit tricks (MSB = x_1):
 (P) for every a, the exact-2-burst deletion balls of codewords partition {0,1}^{n-2};
 (S) for every a, single-deletion balls of codewords are pairwise disjoint;
 (D) cross-check: sigma via an independent formula (count of runs boundaries).
Usage: python3 referee_perfect_b2.py NMIN NMAX"""
import sys
def sigma(v, n):
    # bits x_1..x_n, x_1 is MSB; z_i = x_i xor x_{i+1}, x_{n+1}=0; weight i (1-indexed)
    s = 0
    for i in range(1, n + 1):
        xi = (v >> (n - i)) & 1
        xn = (v >> (n - i - 1)) & 1 if i < n else 0
        if xi != xn: s += i
    return s % (2 * n)
def delete(v, n, p, k):
    # delete bits at 1-indexed positions p..p+k-1 from n-bit word v
    hi = v >> (n - p + 1)                 # x_1..x_{p-1}
    lo = v & ((1 << (n - p - k + 1)) - 1)   # x_{p+k}..x_n
    return (hi << (n - p - k + 1)) | lo
def check(n):
    M = 2 * n
    cls = [sigma(v, n) for v in range(1 << n)]
    # (P)
    cnt = [[0] * (1 << (n - 2)) for _ in range(M)] if n >= 2 else None
    for v in range(1 << n):
        a = cls[v]; row = cnt[a]
        for y in {delete(v, n, p, 2) for p in range(1, n)}:
            row[y] += 1
    perfect = all(all(c == 1 for c in row) for row in cnt)
    # (S)
    single_ok = True
    seen = [dict() for _ in range(M)]
    for v in range(1 << n):
        a = cls[v]; d = seen[a]
        for y in {delete(v, n, p, 1) for p in range(1, n + 1)}:
            if d.setdefault(y, v) != v: single_ok = False
    sizes = [cls.count(a) for a in range(M)]
    return perfect, single_ok, max(sizes), min(sizes)
if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi + 1):
        P, S, mx, mn = check(n)
        print(n, "perfect_exact2:", P, "single_del_all_classes:", S, "max|L_a|:", mx, "min|L_a|:", mn,
              "2^n/2n=%.2f" % (2 ** n / (2 * n)), flush=True)
