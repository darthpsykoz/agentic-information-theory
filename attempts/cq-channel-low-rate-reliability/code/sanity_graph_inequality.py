"""Randomized sanity test of the operator ingredients of Claim 1 in
2026-12-12-codex-new-r1-h.md (binary cq channels, small block length).

For random full-rank qubit states rho0, rho1, random binary codes of length n,
the pretty-good measurement, and random directed graphs, check
  (i)   A_ij := sum_l l Tr P_il P_jl  >= 0, and A_ij <= z^{d_ij};
  (ii)  T_ijk := sum_l l Tr P_il P_jl P_kl is real and 0 <= T_ijk <= B^{(d_ij+d_ik+d_jk)/2},
        B = max_x Tr rho_x^{2/3} rho_xbar^{1/3};
  (iii) the graph inequality  A <= sqrt(V eps A) + sqrt(V eps (A + T)),
        eps = max conditional error of the code + measurement,
where P_il are the spectral projections of the product state of word i
(eigenvalues grouped with tolerance 1e-10; product eigenbases built from one
eigenbasis per letter, as in the attempt).
It also reports min A_ij / z^{d_ij} over equal-weight pairs (should be bounded
below by a polynomial factor; at these tiny n it is just positive).
This is a sanity check, not a proof.

Run:  python3 sanity_graph_inequality.py   (numpy; ~20 s)
"""
import itertools
import numpy as np

rng = np.random.default_rng(20261212)


def rand_state(d=2):
    g = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    r = g @ g.conj().T
    return r / np.trace(r).real


def mpow(r, t):
    w, v = np.linalg.eigh(r)
    return (v * np.clip(w, 0, None) ** t) @ v.conj().T


def letter_eig(r):
    w, v = np.linalg.eigh(r)
    return w, v


def word_spectral(word, eigs):
    """Return dict eigenvalue -> projection for the product state of word."""
    vals, vecs = np.array([1.0]), np.array([[1.0 + 0j]])
    for x in word:
        w, v = eigs[x]
        vals = np.kron(vals, w)
        vecs = np.kron(vecs, v)
    proj = {}
    for k, lam in enumerate(vals):
        key = None
        for kk in proj:
            if abs(kk - lam) < 1e-10:
                key = kk
                break
        u = vecs[:, k:k + 1]
        proj[key if key is not None else lam] = proj.get(key if key is not None else lam, 0) + u @ u.conj().T
    return proj


def run_trial(n, M):
    r = [rand_state(), rand_state()]
    eigs = [letter_eig(r[0]), letter_eig(r[1])]
    z = np.trace(mpow(r[0], .5) @ mpow(r[1], .5)).real
    B = max(np.trace(mpow(r[x], 2 / 3) @ mpow(r[1 - x], 1 / 3)).real for x in (0, 1))
    words = [tuple(w) for w in rng.permutation(list(itertools.product((0, 1), repeat=n)))[:M]]
    states = []
    for w in words:
        s = np.array([[1.0 + 0j]])
        for x in w:
            s = np.kron(s, r[x])
        states.append(s)
    Ssum = sum(states)
    Sm = mpow(Ssum, -0.5)
    Lam = [Sm @ s @ Sm for s in states]
    eps = max(1 - np.trace(L @ s).real for L, s in zip(Lam, states))
    spec = [word_spectral(w, eigs) for w in words]
    dist = lambda i, j: sum(a != b for a, b in zip(words[i], words[j]))

    def Aij(i, j):
        return sum(l * np.trace(P @ spec[j].get(l, 0 * P)).real
                   for l, P in spec[i].items() if any(abs(l - m) < 1e-10 for m in spec[j]))

    def keymatch(dct, l):
        for m in dct:
            if abs(m - l) < 1e-10:
                return dct[m]
        return None

    def Tijk(i, j, k):
        tot = 0j
        for l, P in spec[i].items():
            Q, R = keymatch(spec[j], l), keymatch(spec[k], l)
            if Q is not None and R is not None:
                tot += l * np.trace(P @ Q @ R)
        return tot

    ok = True
    ratios = []
    for i in range(M):
        for j in range(M):
            if i == j:
                continue
            a = Aij(i, j)
            d = dist(i, j)
            ok &= (a >= -1e-12) and (a <= z ** d + 1e-12)
            if sum(words[i]) == sum(words[j]):
                ratios.append(a / z ** d)
    for i, j, k in itertools.permutations(range(M), 3):
        t = Tijk(i, j, k)
        bound = B ** ((dist(i, j) + dist(i, k) + dist(j, k)) / 2)
        ok &= abs(t.imag) < 1e-12 and -1e-12 <= t.real <= bound + 1e-12
    # random directed loopless simple graphs on random vertex subsets
    worst = -np.inf
    for _ in range(20):
        V = sorted(rng.choice(M, size=rng.integers(2, M + 1), replace=False))
        arcs = [(i, j) for i in V for j in V if i != j and rng.random() < 0.6]
        if not arcs:
            continue
        A = sum(Aij(i, j) for i, j in arcs)
        T = 0.0
        for i in V:
            outs = [j for (ii, j) in arcs if ii == i]
            for j, k in itertools.permutations(outs, 2):
                T += Tijk(i, j, k).real
        rhs = np.sqrt(len(V) * eps * A) + np.sqrt(len(V) * eps * (A + T))
        # refined form actually proved before the final relaxation:
        # A <= sqrt(A X) + sqrt(Y (A + T)),  X = sum_i Tr(Lam_i sum_{i->j} rho_j),
        # Y = sum_{i in V} Tr rho_i (I - Lam_i)
        X = sum(np.trace(Lam[i] @ states[j]).real for i, j in arcs)
        Y = sum(1 - np.trace(Lam[i] @ states[i]).real for i in V)
        rhs2 = np.sqrt(A * X) + np.sqrt(Y * (A + T))
        worst = max(worst, A / rhs2)
        ok &= A <= rhs2 + 1e-12 and rhs2 <= rhs + 1e-12
    return ok, worst, (min(ratios) if ratios else None), eps


if __name__ == "__main__":
    allok = True
    for trial in range(30):
        n = int(rng.integers(2, 5))
        M = int(rng.integers(3, min(7, 2 ** n) + 1))
        ok, worst, rmin, eps_ = run_trial(n, M)
        allok &= ok
        print(f"trial {trial:2d}: n={n} M={M} ok={ok} max A/rhs_refined={worst:.4f} eps={eps_:.3e} "
              f"min A/z^d (equal weight)={rmin if rmin is None else round(rmin, 4)}")
    print("ALL OK" if allok else "VIOLATION FOUND")
