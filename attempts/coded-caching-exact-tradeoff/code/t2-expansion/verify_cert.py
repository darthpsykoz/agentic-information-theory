"""Independent exact pure-Python (fractions.Fraction) checker for coded-caching
Shannon converse certificates for arbitrary N >= 1 (including N >= 10).

Shares NO code with fast_lp.py or certify_fast.py.

A certificate (JSON) for (N, K) and demand list D (each demand a list of K
1-based file indices in 1..N) proves

    R_coeff * R + M_coeff * M >= rhs

for every (M, R)-achievable zero-error coded-placement caching scheme.
"""
import json
import sys
from fractions import Fraction as Fr


def build_canonicalizer(N, K, D):
    """Build exact closure + partial-orbit (S_N x S_K) canonicalizer.

    Variables are named:
      "W1".."WN", "Z1".."ZK", "X0".."X{m-1}" (where Xj corresponds to D[j]).
    """
    m = len(D)
    W = [f"W{i+1}" for i in range(N)]
    Z = [f"Z{k+1}" for k in range(K)]
    X = [f"X{j}" for j in range(m)]
    V = W + Z + X
    Vset = frozenset(V)
    assert len(Vset) == N + K + m

    D_tuples = [tuple(d) for d in D]
    assert len(set(D_tuples)) == m
    for d in D_tuples:
        assert len(d) == K and all(1 <= x <= N for x in d)
    D_to_idx = {d: j for j, d in enumerate(D_tuples)}

    # Closure under zero-error decoding and full-library determinism
    def closure(S):
        S = set(S)
        changed = True
        while changed:
            changed = False
            if all(w in S for w in W) and len(S) < len(Vset):
                S = set(Vset)
                changed = True
            for j, d in enumerate(D_tuples):
                if X[j] in S:
                    for k in range(K):
                        if Z[k] in S:
                            wf = W[d[k] - 1]
                            if wf not in S:
                                S.add(wf)
                                changed = True
        return frozenset(S)

    # Precompute all valid partial maps (sigma, pi_on_AB, dst_idx_list) for each
    # nonempty broadcast subset B_indices
    pmap_cache = {}

    def partial_maps_for_B(b_tuple):
        if b_tuple in pmap_cache:
            return pmap_cache[b_tuple]
        c = len(b_tuple)
        src_dems = [D_tuples[j] for j in b_tuple]
        src_sig = [tuple(d[k] for d in src_dems) for k in range(K)]
        # Enumerate all ordered c-tuples of distinct demands in D
        out = []

        def pick_dst(chosen):
            if len(chosen) == c:
                dst_dems = [D_tuples[j] for j in chosen]
                dst_sig = [tuple(d[k] for d in dst_dems) for k in range(K)]
                dst_set = tuple(sorted(chosen))
                used_u = [False] * K
                pi_fwd = {}
                pi_bwd = {}
                sigma = [0] * K

                def bt(k):
                    if k == K:
                        out.append((dst_set, tuple(sigma), dict(pi_fwd)))
                        return
                    sk = src_sig[k]
                    for u in range(K):
                        if used_u[u]:
                            continue
                        dk = dst_sig[u]
                        added = []
                        ok = True
                        for sf, df in zip(sk, dk):
                            pf = pi_fwd.get(sf)
                            if pf is not None:
                                if pf != df:
                                    ok = False
                                    break
                            else:
                                if df in pi_bwd:
                                    ok = False
                                    break
                                pi_fwd[sf] = df
                                pi_bwd[df] = sf
                                added.append((sf, df))
                        if ok:
                            used_u[u] = True
                            sigma[k] = u
                            bt(k + 1)
                            used_u[u] = False
                        for sf, df in added:
                            del pi_fwd[sf]
                            del pi_bwd[df]

                bt(0)
                return
            for j in range(m):
                if j not in chosen:
                    pick_dst(chosen + (j,))

        pick_dst(())
        pmap_cache[b_tuple] = out
        return out

    canon_cache = {}

    def canonical(S):
        S = frozenset(S)
        if S in canon_cache:
            return canon_cache[S]
        C = closure(S)
        if not C:
            key = ("empty",)
        elif C == Vset:
            key = ("full",)
        else:
            b_idx = tuple(sorted(int(v[1:]) for v in C if v[0] == "X"))
            u_idx = tuple(sorted(int(v[1:]) - 1 for v in C if v[0] == "Z"))
            w_idx = tuple(sorted(int(v[1:]) for v in C if v[0] == "W"))
            if not b_idx:
                key = ("WZ", len(w_idx), len(u_idx))
            else:
                active_files = set()
                for j in b_idx:
                    active_files.update(D_tuples[j])
                w_act = [f for f in w_idx if f in active_files]
                r_free = len(w_idx) - len(w_act)
                best = None
                for dst_set, sigma, pi_fwd in partial_maps_for_B(b_idx):
                    u2 = tuple(sorted(sigma[k] for k in u_idx))
                    w2 = tuple(sorted(pi_fwd[f] for f in w_act))
                    cand = (dst_set, u2, w2, r_free)
                    if best is None or cand < best:
                        best = cand
                key = ("orbit", best)
        canon_cache[S] = key
        return key

    return W, Z, X, V, Vset, canonical


def verify_file(path):
    with open(path) as f:
        C = json.load(f)
    N, K = C["N"], C["K"]
    D = C["demands"]
    W, Z, X, V, Vset, canonical = build_canonicalizer(N, K, D)

    form = {}
    const = Fr(0)
    coefM = Fr(0)
    coefR = Fr(0)

    def add(S, w):
        r = canonical(S)
        form[r] = form.get(r, Fr(0)) + w

    for e in C["elemental"]:
        w = Fr(e["weight"])
        assert w >= 0, f"Negative elemental weight: {w}"
        if e["type"] == "I(i;j|K)":
            i, j, Kc = e["i"], e["j"], set(e["K"])
            assert i in Vset and j in Vset and i != j
            assert Kc <= Vset and i not in Kc and j not in Kc
            add(Kc | {i}, w)
            add(Kc | {j}, w)
            add(Kc | {i, j}, -w)
            if Kc:
                add(Kc, -w)
        elif e["type"] == "H(i|rest)":
            i, rest = e["i"], set(e["rest"])
            assert i in Vset and rest == Vset - {i}
            add(Vset, w)
            add(rest, -w)
        elif e["type"] == "H(V)-H(S)":
            S = set(e["S"])
            assert S <= Vset
            add(Vset, w)
            if S:
                add(S, -w)
        else:
            raise ValueError(f"Unknown elemental type: {e['type']}")

    for e in C.get("nonneg", []):
        w = Fr(e["weight"])
        assert w >= 0
        S = set(e["set"])
        assert S <= Vset
        add(S, w)

    for e in C["cache"]:
        w = Fr(e["weight"])
        assert w >= 0 and e["Z"] in Z
        coefM += w
        add({e["Z"]}, -w)

    for e in C["rate"]:
        w = Fr(e["weight"])
        assert w >= 0 and e["X"] in X
        coefR += w
        add({e["X"]}, -w)

    for e in C["file_entropy"]:
        w = Fr(e["weight"])  # free sign
        S = set(e["set"])
        assert S and S <= set(W)
        add(S, w)
        const -= w * len(S)

    form.pop(canonical(frozenset()), None)
    leftover = {k: v for k, v in form.items() if v != 0}
    claim = C["claim"]
    ok = (
        not leftover
        and coefR == Fr(claim["R_coeff"])
        and coefM == Fr(claim["M_coeff"])
        and -const == Fr(claim["rhs"])
    )
    print(f"{path}: (N,K)=({N},{K}), |D|={len(D)}")
    print(
        f"  terms: {len(C['elemental'])} elem, {len(C.get('nonneg', []))} nonneg, "
        f"{len(C['cache'])} cache, {len(C['rate'])} rate, {len(C['file_entropy'])} file_eq"
    )
    print(f"  derived: {coefR} R + {coefM} M >= {-const}; leftover={len(leftover)}")
    if "check_M" in claim:
        cM = Fr(claim["check_M"])
        cR = (-const - coefM * cM) / coefR
        print(f"  at M = {cM}: R >= {cR} ({float(cR):.10f})")
    print("  VERIFIED" if ok else "  FAILED")
    return ok


if __name__ == "__main__":
    ok = all(verify_file(p) for p in sys.argv[1:])
    sys.exit(0 if ok else 1)
