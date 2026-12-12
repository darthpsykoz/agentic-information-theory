#!/usr/bin/env python3
"""Checks for attempts/index-coding-single-letter/2026-12-12-claude-opus-5-5-colocated-bottleneck-reduction.md

Model: the frozen `MultiSourceDAG` of NetworkCodingCapacityDecidability (unit edges, each edge
carries one symbol of Fin(2^t) per block, edge u->v allowed only if u < v, messages in
Fin(M) with M = max(1, floor(2^(t R)))).

Part A. Counterexample to the (e) => (a) step of the 2026-12-06 index-coding attempt:
        for G = K2 (two receivers, each knowing the other's message, beta = 1) the "relay path"
        network N_G of that attempt has zero-error codes at every rate R < 3/2 for all large t,
        so C_asymp(N_G) >= 3/2 != 1 = 1/beta(G).
Part B. The replacement bottleneck network N_{G,p,q}: structural checks (topological order,
        colocated sources, non-local demands) and a brute-force zero-error run of the forward
        (achievability) direction for the directed 3-cycle with p/q = 2/1 at rate R = q = 1.

Run: python3 colocated_bottleneck.py   (stdlib only; exits 0 on success)
"""
import itertools


# ---------------------------------------------------------------- Part A
def k2_counterexample(t, R_num, R_den):
    """Zero-error code on the 12-06 network for G = K2 at rate R = R_num/R_den, block t.
    Vertices: 0=s0, 1=b0, 2=r12, 3=r21, 4=t1, 5=t2.
    Edges: 0->1 (broadcast), 1->4, 1->5, 0->2->4 (side path for receiver 1), 0->3->5.
    Returns True iff the code is valid (checked exhaustively)."""
    E = 2 ** t
    M = max(1, int_floor_pow2(t * R_num, R_den))  # floor(2^(t R)), exact integers
    Q = -(-M // E)  # residual alphabet per user: ceil(M / 2^t)
    if Q * Q > E:
        return False
    for x1 in range(M):
        for x2 in range(M):
            q1, r1 = divmod(x1, E)
            q2, r2 = divmod(x2, E)
            e02, e03 = r1, r2              # side paths carry the low parts (functions of all msgs: allowed)
            e01 = q1 * Q + q2              # broadcast carries both high parts
            assert 0 <= e01 < E and 0 <= e02 < E
            e14 = e15 = e01                # b0 forwards
            e24, e35 = e02, e03            # relays forward
            d1 = (e14 // Q) * E + e24      # receiver t1 decodes X1
            d2 = (e15 % Q) * E + e35
            if d1 != x1 or d2 != x2:
                return False
    return True


def int_floor_pow2(a, b):
    """floor(2^(a/b)) exactly, via integer b-th root of 2^a."""
    target = 2 ** a
    lo, hi = 1, 2 ** (a // b + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** b <= target:
            lo = mid
        else:
            hi = mid - 1
    return lo


def part_a():
    # brute force for small t at R = 5/4 and R = 7/5 (both in (1, 3/2))
    for (a, b) in [(5, 4), (7, 5)]:
        for t in range(4, 8):
            ok = k2_counterexample(t, a, b)
            print(f"  K2 relay network, R={a}/{b}, t={t}: zero-error code valid = {ok}")
    # arithmetic condition ceil(M/2^t)^2 <= 2^t for all t in a range (the only constraint)
    for (a, b) in [(5, 4), (7, 5), (29, 20)]:
        first_fail_after = None
        for t in range(1, 401):
            M = int_floor_pow2(t * a, b)
            Q = -(-M // 2 ** t)
            if Q * Q > 2 ** t:
                first_fail_after = t
        print(f"  R={a}/{b}: last t<=400 violating ceil(M/2^t)^2<=2^t: {first_fail_after}")
        assert first_fail_after is None or first_fail_after < 60


# ---------------------------------------------------------------- Part B
def bottleneck_network(n, A, p, q):
    """Build N_{G,p,q}. A[i] = side-information set of receiver i.
    Returns (V, edges, src, dem, names)."""
    names = []

    def node(name):
        names.append(name)
        return len(names) - 1

    s0 = node("s0")
    a = {(j, k): node(f"a[{j},{k}]") for j in range(n) for k in range(q)}
    c = {k: node(f"c[{k}]") for k in range(p)}
    w = {j: node(f"w[{j}]") for j in range(n)}
    b0 = node("b0")
    d = {(j, k): node(f"d[{j},{k}]") for j in range(n) for k in range(q)}
    f = {(i, k): node(f"f[{i},{k}]") for i in range(n) for k in range(p)}
    g = {(i, j, k): node(f"g[{i},{j},{k}]") for i in range(n) for j in sorted(A[i]) for k in range(q)}
    u = {j: node(f"u[{j}]") for j in range(n)}
    tt = {i: node(f"t[{i}]") for i in range(n)}
    E = set()
    for j in range(n):
        for k in range(q):
            E.add((s0, a[j, k])); E.add((a[j, k], w[j]))
            E.add((w[j], d[j, k])); E.add((d[j, k], u[j]))
    for k in range(p):
        E.add((s0, c[k])); E.add((c[k], b0))
    for i in range(n):
        for k in range(p):
            E.add((b0, f[i, k])); E.add((f[i, k], tt[i]))
        for j in A[i]:
            for k in range(q):
                E.add((w[j], g[i, j, k])); E.add((g[i, j, k], tt[i]))
    src = [s0] * n
    dem = {(u[j], j) for j in range(n)} | {(tt[i], i) for i in range(n)}
    return len(names), E, src, dem, names, dict(s0=s0, a=a, c=c, w=w, b0=b0, d=d, f=f, g=g, u=u, t=tt)


def part_b():
    n = 3
    A = [{1}, {2}, {0}]  # directed 3-cycle, beta = 2
    p, q = 2, 1
    V, E, src, dem, names, N = bottleneck_network(n, A, p, q)
    assert all(x < y for (x, y) in E), "edges must go forward in the vertex order"
    assert len(set(src)) == 1, "sources colocated"
    assert any(src[i] != v for (v, i) in dem), "non-local demand present"
    print(f"  N_(C3,2,1): V={V}, |E|={len(E)}, colocated, topologically ordered")
    # forward direction at R = q = 1 with the scalar cycle code (x0^x1, x1^x2), t bits per edge
    for t in (1, 2):
        T = 2 ** t
        for X in itertools.product(range(T), repeat=n):
            ev = {}
            # side bottleneck: w_j receives X_j on its q=1 path
            for j in range(n):
                ev[N["s0"], N["a"][j, 0]] = X[j]
                ev[N["a"][j, 0], N["w"][j]] = X[j]
                ev[N["w"][j], N["d"][j, 0]] = X[j]
                ev[N["d"][j, 0], N["u"][j]] = X[j]
            # broadcast: p=2 paths carry X0^X1 and X1^X2
            par = [X[0] ^ X[1], X[1] ^ X[2]]
            for k in range(p):
                ev[N["s0"], N["c"][k]] = par[k]
                ev[N["c"][k], N["b0"]] = par[k]
            for i in range(n):
                for k in range(p):
                    ev[N["b0"], N["f"][i, k]] = par[k]
                    ev[N["f"][i, k], N["t"][i]] = par[k]
                for j in A[i]:
                    ev[N["w"][j], N["g"][i, j, 0]] = X[j]
                    ev[N["g"][i, j, 0], N["t"][i]] = X[j]
            assert set(ev) == E
            # every edge value is a function of the tail's inputs: checked by construction above
            # decoders: u_j reads its single path; t_i reads (par, X_{A_i})
            for j in range(n):
                assert ev[N["d"][j, 0], N["u"][j]] == X[j]
            inc = lambda v: {x: ev[(x, y)] for (x, y) in E if y == v}
            for i in range(n):
                got = inc(N["t"][i])
                P = [got[N["f"][i, k]] for k in range(p)]
                side = got[N["g"][i, (i + 1) % n, 0]]
                if i == 0:
                    xi = P[0] ^ side
                elif i == 1:
                    xi = P[1] ^ side
                else:
                    xi = P[0] ^ P[1] ^ side
                assert xi == X[i]
        print(f"  N_(C3,2,1), t={t}: zero-error at R = q = 1 on all {T**n} message tuples")


if __name__ == "__main__":
    print("Part A")
    part_a()
    print("Part B")
    part_b()
    print("all checks passed")
