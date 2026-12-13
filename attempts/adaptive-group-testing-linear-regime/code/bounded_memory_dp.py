"""Optimal long-run tests per item among UNRESTRICTED adaptive OR-test policies with bounded memory.

Model: an infinite pool of fresh iid Bern(p) items.  The state is the set of "active" items, i.e.
items that lie in at least one unresolved positive OR constraint, together with the antichain of
those constraints (every constraint has size >= 2; known zeros and forced ones are resolved and
removed; items that drop out of all constraints are independent Bern(p) again and return to the
pool).  An action tests S u F, with S a subset of the active items and F a set of j fresh items.
Policies are restricted to keep at most K active items and j <= J.  Nothing else is restricted:
tests may mix several constraints, partially overlap them, and add fresh items (non-nested).

For a ratio c, relative value iteration on the aperiodic transform computes the optimal gain
g(c) = min long-run average of (1 - c * #resolved per test).  g is decreasing; its root c_K is the
optimal tests/item among (K,J)-bounded policies.  Dinkelbach iteration: c <- exact ratio of the
greedy policy for c (stationary distribution from the empty state), until c is stable; the final
gain g(c) ~ 0 (printed) certifies, up to floating point, that no (K,J)-bounded policy does better.

Usage: python3 bounded_memory_dp.py K J p1 p2 ...
"""
import os, sys, itertools
from math import log2


_CANON = {}


def canon(m, cons):
    key0 = (m, tuple(sorted(cons)))
    if key0 in _CANON:
        return _CANON[key0]
    _CANON[key0] = _canon(m, cons)
    return _CANON[key0]


def _canon(m, cons):
    best = None
    for perm in itertools.permutations(range(m)):
        key = tuple(sorted(sum(1 << perm[i] for i in range(m) if c >> i & 1) for c in cons))
        if best is None or key < best:
            best = key
    return (m, best if best is not None else ())


def reduce_state(k, cons, zeros, K=None):
    """Apply known zeros, propagate forced ones, drop unconstrained items.
    Returns (canonical state, #resolved among the k coordinates excluding `zeros`)."""
    cons = [c & ~zeros for c in cons]
    forced = 0
    while True:
        ones = 0
        for c in cons:
            assert c != 0
            if c & (c - 1) == 0:
                ones |= c
        if not ones:
            break
        forced |= ones
        cons = [c for c in cons if not (c & ones)]
    cons = list(set(cons))
    cons = [c for c in cons if not any(d != c and (d & c) == d for d in cons)]
    used = 0
    for c in cons:
        used |= c
    idx = [i for i in range(k) if used >> i & 1]
    if K is not None and len(idx) > K:
        return (len(idx), None), bin(forced).count('1')
    newc = []
    for c in cons:
        newc.append(sum(1 << j for j, i in enumerate(idx) if c >> i & 1))
    return canon(len(idx), newc), bin(forced).count('1')


def build(K, J, p):
    q = 1 - p
    start = (0, ())
    states = {start: None}
    order = [start]
    trans = {}
    i = 0
    while i < len(order):
        s = order[i]; i += 1
        k, cons = s
        feas = [x for x in range(1 << k) if all(x & c for c in cons)]
        w = {x: p ** bin(x).count('1') * q ** (k - bin(x).count('1')) for x in feas}
        W = sum(w.values())
        acts = []
        for S in range(0, 1 << k):
            if any((c & S) == c for c in cons):
                continue
            pzS = sum(w[x] for x in feas if x & S == 0) / W
            for j in range(0, J + 1):
                if S == 0 and j == 0:
                    continue
                if k + j > K + 1 and j > 0:
                    pass
                pn = pzS * q ** j
                if pn <= 0 or pn >= 1:
                    continue
                # negative: S and fresh are zero
                sn, fn = reduce_state(k, list(cons), S)
                rn = bin(S).count('1') + j + fn
                # positive: add constraint on S plus j new coordinates k..k+j-1
                T = S | (((1 << j) - 1) << k)
                sp, fp = reduce_state(k + j, list(cons) + [T], 0, K)
                if sp[0] > K:
                    continue
                acts.append((pn, sn, rn, sp, fp, S, j))
                for t in (sn, sp):
                    if t not in states:
                        states[t] = None
                        order.append(t)
        trans[s] = acts
    return order, trans


def arrays(order, trans):
    import numpy as np
    idx = {s: n for n, s in enumerate(order)}
    st, pn, sn, sp, r = [], [], [], [], []
    for s in order:
        for (a_pn, a_sn, a_rn, a_sp, a_fp, _S, _j) in trans[s]:
            st.append(idx[s]); pn.append(a_pn); sn.append(idx[a_sn]); sp.append(idx[a_sp])
            r.append(a_pn * a_rn + (1 - a_pn) * a_fp)
    A = [np.array(x) for x in (st, pn, sn, sp, r)]
    starts = np.searchsorted(A[0], np.arange(len(order)))
    return A, starts


def rvi(A, starts, nS, c, iters=200000, tol=1e-12):
    """Relative value iteration (aperiodic transform) for cost 1 - c*r; returns (gain, greedy actions)."""
    import numpy as np
    st, pn, sn, sp, r = A
    hv = np.zeros(nS)
    for it in range(iters):
        q = 1 - c * r + pn * hv[sn] + (1 - pn) * hv[sp]
        best = np.minimum.reduceat(q, starts)
        new = 0.5 * best + 0.5 * hv
        g = new[0] - hv[0]
        new -= new[0]
        if np.max(np.abs(new - hv)) < tol:
            hv = new
            break
        hv = new
    q = 1 - c * r + pn * hv[sn] + (1 - pn) * hv[sp]
    pol = np.array([starts[i] + np.argmin(q[starts[i]:(starts[i + 1] if i + 1 < nS else len(q))])
                    for i in range(nS)])
    return 2 * g, pol


def policy_ratio(A, nS, pol):
    """Exact long-run tests/item of a stationary policy started at the empty state:
    stationary distribution on the states reachable from the empty state (linear solve)."""
    import numpy as np
    st, pn, sn, sp, r = A
    reach, stack = {0}, [0]
    while stack:
        i = stack.pop()
        a = pol[i]
        for j, pr in ((sn[a], pn[a]), (sp[a], 1 - pn[a])):
            if pr > 0 and j not in reach:
                reach.add(j); stack.append(j)
    R = sorted(reach)
    loc = {s: n for n, s in enumerate(R)}
    m = len(R)
    P = np.zeros((m, m))
    for i in R:
        a = pol[i]
        P[loc[i], loc[sn[a]]] += pn[a]
        P[loc[i], loc[sp[a]]] += 1 - pn[a]
    M = np.vstack([(P - np.eye(m)).T, np.ones((1, m))])
    b = np.zeros(m + 1); b[-1] = 1.0
    pi = np.linalg.lstsq(M, b, rcond=None)[0]
    return 1.0 / float(pi @ r[pol[R]]), R


def rate(K, J, p, c0=1.0):
    order, trans = build(K, J, p)
    A, starts = arrays(order, trans)
    nS = len(order)
    c = c0
    for _ in range(30):
        g, pol = rvi(A, starts, nS, c)
        c_new, R = policy_ratio(A, nS, pol)
        if abs(c_new - c) < 1e-13:
            c = c_new
            break
        c = c_new
    g, pol = rvi(A, starts, nS, c)
    if os.environ.get('SHOWPOLICY'):
        st, pn, sn, sp, r = A
        c_chk, R = policy_ratio(A, nS, pol)
        for i in R:
            a = pol[i]
            k, cons = order[i]
            # recover the action from the transition list
            _, _, _, _, _, S_, j_ = trans[order[i]][a - starts[i]]
            print(f"  state {order[i]}: test active-mask {S_} + {j_} fresh  P(neg)={pn[a]:.6f} "
                  f"-> neg {order[sn[a]]}, pos {order[sp[a]]}, E[resolved]={r[a]:.6f}")
    return c, nS, g


def h(p):
    return -p * log2(p) - (1 - p) * log2(1 - p)


if __name__ == '__main__':
    K, J = int(sys.argv[1]), int(sys.argv[2])
    for p in [float(a) for a in sys.argv[3:]]:
        q = 1 - p
        c = (2 - q * q) / (1 + q)
        cA = (2 + q - 2 * q ** 3) / (1 + q + q * q)
        r, ns, g = rate(K, J, p)
        print(f"p={p:.5f} K={K} J={J} states={ns} gain_at_rate={g:+.1e} rate={r:.10f} pair={c:.8f} triple={cA:.8f} "
              f"rate-min(pair,triple)={r-min(c,cA):+.2e} h={h(p):.6f}", flush=True)
