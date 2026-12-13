"""Floating-point sanity check of the decoupled one-sided bounds (claude-opus-5-5, 2026-12-12).

For random laws X on F_2^n (n = 3, 4) we locate a minimizing subspace V, put
Q = X mod V, s = H(Q), delta = dim V - H(X | Q), a = min over nonzero parities l of V
of H(l(X) | Q), and test the two one-sided inequalities used in the attempt file
    (A)  D(Q)   >= s/4        whenever s <= 1,
    (B)  D_fib  >= delta/4    whenever delta <= 1/2, or delta <= 1 and a <= 33/40,
where D_fib = H(X + X' | Q, Q') - H(X | Q).  It also checks the fibring inequality
D(X) >= D(Q) + D_fib and records how many samples land in the quadrant
s, delta in (1/2, 1].  Floating point only: this is a consistency check of the
proved statements, not a certificate.

Run: python3 decoupling_check.py   (seed 20261212, about one minute)
"""
import numpy as np

rng = np.random.default_rng(20261212)


def H(p):
    p = np.asarray(p, dtype=float)
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log2(p)))


def all_subspaces(n):
    subs, seen, todo = [], set(), [frozenset([0])]
    seen.add(frozenset([0]))
    while todo:
        S = todo.pop()
        subs.append(S)
        for x in range(1 << n):
            if x not in S:
                T = frozenset(S | {s ^ x for s in S})
                if T not in seen:
                    seen.add(T)
                    todo.append(T)
    return subs


def conv(p, q, n):
    N = 1 << n
    r = np.zeros(N)
    for x in range(N):
        if p[x] > 0:
            for y in range(N):
                r[x ^ y] += p[x] * q[y]
    return r


def parity(y, x):
    return bin(x & y).count("1") & 1


def analyse(p, n, subs):
    N = 1 << n
    Hx = H(p)
    best, bestV = 1e9, None
    for S in subs:
        k = len(S).bit_length() - 1
        rep = {}
        for x in range(N):
            rep[x] = min(x ^ s for s in S)
        cp = {}
        for x in range(N):
            cp[rep[x]] = cp.get(rep[x], 0.0) + p[x]
        d = H(list(cp.values())) + k / 2 - Hx / 2
        if d < best - 1e-12:
            best, bestV, bestrep, bestcp = d, S, rep, cp
    V, rep, cp = bestV, bestrep, bestcp
    k = len(V).bit_length() - 1
    s = H(list(cp.values()))
    delta = k - (Hx - s)
    D = H(conv(p, p, n)) - Hx
    # quotient law on representatives (as a law on F_2^n supported on reps)
    q = np.zeros(N)
    for r_, w in cp.items():
        q[r_] = w
    # D(Q): Q lives in G/V; addition of reps mod V -> map sums to reps
    qq = np.zeros(N)
    for x in range(N):
        if q[x] > 0:
            for y in range(N):
                if q[y] > 0:
                    qq[rep[x ^ y]] += q[x] * q[y]
    DQ = H(qq) - s
    # fibres
    fib = {r_: np.array([p[x] / w if rep[x] == r_ else 0.0 for x in range(N)])
           for r_, w in cp.items() if w > 1e-15}
    HZQ = sum(cp[r_] * H(f) for r_, f in fib.items())
    Hsum = 0.0
    for u, fu in fib.items():
        for v, fv in fib.items():
            Hsum += cp[u] * cp[v] * H(conv(fu, fv, n))
    Dfib = Hsum - HZQ
    # a = min nonzero parity of V of H(l(X)|Q)
    a = None
    if k >= 1:
        vals = []
        for y in range(1, N):
            if any(parity(y, v) for v in V):
                hl = 0.0
                for r_, f in fib.items():
                    p1 = sum(f[x] for x in range(N) if parity(y, x))
                    hl += cp[r_] * H([p1, 1 - p1])
                vals.append(hl)
        a = min(vals)
    return dict(m=best, D=D, s=s, delta=delta, DQ=DQ, Dfib=Dfib, a=a, k=k)


def main():
    stats = dict(n=0, fibring=0.0, A=[], B=[], quadIV=0, quadIV_open=0, ratio=0.0)
    for n, trials in ((3, 3000), (4, 400)):
        subs = all_subspaces(n)
        N = 1 << n
        for t in range(trials):
            mode = t % 3
            if mode == 0:
                p = rng.dirichlet(np.full(N, rng.choice([0.05, 0.2, 1.0, 5.0])))
            elif mode == 1:  # mixture of a coset-uniform law and a random law
                S = subs[rng.integers(len(subs))]
                c = int(rng.integers(N))
                u = np.zeros(N)
                for x in S:
                    u[x ^ c] = 1.0 / len(S)
                p = (1 - rng.uniform(0, 0.6)) * u
                p = p + (1 - p.sum()) * rng.dirichlet(np.full(N, 0.3))
            else:  # sparse support
                sup = rng.choice(N, size=int(rng.integers(2, N + 1)), replace=False)
                p = np.zeros(N)
                p[sup] = rng.dirichlet(np.full(len(sup), 0.7))
            r = analyse(p, n, subs)
            stats["n"] += 1
            stats["fibring"] = max(stats["fibring"], r["DQ"] + r["Dfib"] - r["D"])
            if r["D"] > 1e-9:
                stats["ratio"] = max(stats["ratio"], r["m"] / r["D"])
            if r["s"] <= 1 and r["s"] > 1e-9:
                stats["A"].append((r["DQ"] - r["s"] / 4, r["DQ"] / r["s"]))
            if r["delta"] > 1e-9 and (r["delta"] <= 0.5 or (r["delta"] <= 1 and r["a"] is not None and r["a"] <= 33 / 40)):
                stats["B"].append((r["Dfib"] - r["delta"] / 4, r["Dfib"] / r["delta"]))
            if 0.5 < r["s"] <= 1 and 0.5 < r["delta"] <= 1:
                stats["quadIV"] += 1
                if r["a"] > 33 / 40:
                    stats["quadIV_open"] += 1
    print("laws:", stats["n"])
    print("max violation of fibring D >= D(Q)+D_fib:", stats["fibring"])
    print("max m/D:", stats["ratio"])
    print("(A) cases:", len(stats["A"]), "min D(Q)-s/4:", min(a for a, _ in stats["A"]), "min D(Q)/s:", min(b for _, b in stats["A"]))
    print("(B) cases:", len(stats["B"]), "min D_fib-delta/4:", min(a for a, _ in stats["B"]), "min D_fib/delta:", min(b for _, b in stats["B"]))
    print("samples in quadrant s,delta in (1/2,1]:", stats["quadIV"], " of which a>33/40:", stats["quadIV_open"])


if __name__ == "__main__":
    main()
