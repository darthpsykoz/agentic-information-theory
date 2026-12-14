#!/usr/bin/env python3
"""Independent referee checks for 2026-12-13-claude-opus-5-5-linear-dof-rational.md.

Written from scratch (does not import the attempt's code).  numpy only.  Runtime ~1 min.

R1  Achievability (Claim 2): the scheme V1 = span{w_k (x) b_k^perp}, V2 = span{u_j (x) a_j^perp},
    T = J1+J2-1, with i.i.d. Gaussian w, u, over random REAL and random COMPLEX channel rows.
    Decodability via SVD ranks (relative tolerance) and a margin report (smallest singular
    value of the T x T matrix [desired | interference] seen at each state, normalised).
R2  Kronecker independence lemma (Claim 1), randomized adversarial search over F_p, p in {7,11},
    T up to 6: V is built from random pieces W_k (x) n_k plus random extra vectors, so the
    kernel intersections are large; we keep only V with (I (x) a) injective and test
    sum_k dim(V cap ker(I (x) b_k)) <= dim V.  Also prints the necessity example (no injectivity).
R3  Converse (Claim 2), randomized structured search over F_7, T in {3,4}: random decodable
    (V1, V2) built from Kronecker pieces (with optional interference decoding of all/no
    other-user streams); record the best (|S1|,|S2|) and count violations of the bound.
R4  Scope check (Claim 3/7): for random COMPLEX rows, J1 = 1, J2 = 3, a single-letter REAL-linear
    (improper) scheme in the real representation R^4 reaches 3 real streams (= 3/2 complex DoF,
    GJW Theorem 1).  In particular the 2-dim user-1 subspace meets all three kernels of the
    user-2 real 2x4 channel matrices, i.e. the Kronecker lemma FAILS for rotation-structured
    (non-Kronecker) channels -- so the 'proper / complex-linear' qualifier is essential.
R5  Heuristic search for (S): sup I(A-B;A+B)/delta over pmfs on sparse wide supports in Z^2
    (different parametrisation from the attempt's dense-box search).  Evidence only.
Usage: python3 referee_linear_dof_check.py
"""
import itertools
import numpy as np

rng = np.random.default_rng(20261213)


# ----------------------------------------------------------------------------- helpers (reals)
def rank_f(M, tol=1e-9):
    if M.size == 0:
        return 0
    s = np.linalg.svd(M, compute_uv=False)
    return int((s > tol * max(1.0, s[0])).sum())


def Hext(h, T):
    return np.kron(np.eye(T), h.reshape(1, 2))


def perp(h):
    return np.array([h[1], -h[0]])


def check_receiver(H, own, other):
    """own, other: matrices whose columns are streams.  Returns (decodable, margin)."""
    Ho, Hx = H @ own, H @ other
    r_o = rank_f(Ho)
    r_x = rank_f(Hx) if other.shape[1] else 0
    r_all = rank_f(np.hstack([Ho, Hx])) if other.shape[1] else r_o
    ok = (r_o == own.shape[1]) and (r_all == r_o + r_x)
    M = np.hstack([Ho, Hx])
    nrm = np.linalg.norm(M, axis=0)
    M = M[:, nrm > 1e-12] / nrm[nrm > 1e-12]   # drop zero-forced (exactly nulled) columns
    s = np.linalg.svd(M, compute_uv=False)
    return ok, s[-1]


def R1():
    print("R1  explicit scheme, random real and complex rows, Gaussian w,u")
    for J1, J2 in [(1, 2), (1, 3), (1, 6), (2, 2), (2, 3), (3, 3), (3, 5), (4, 4), (6, 6)]:
        T = J1 + J2 - 1
        for field in ("real", "complex"):
            worst, allok = np.inf, True
            for trial in range(20):
                g = (lambda *s: rng.normal(size=s)) if field == "real" else \
                    (lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s))
                A = [g(2) for _ in range(J1)]
                B = [g(2) for _ in range(J2)]
                W = [g(T) for _ in range(J2)]
                U = [g(T) for _ in range(J1)]
                V1 = np.column_stack([np.kron(W[k], perp(B[k])) for k in range(J2)])
                V2 = np.column_stack([np.kron(U[j], perp(A[j])) for j in range(J1)])
                for a in A:
                    ok, m = check_receiver(Hext(a, T), V1, V2)
                    allok &= ok; worst = min(worst, m)
                for b in B:
                    ok, m = check_receiver(Hext(b, T), V2, V1)
                    allok &= ok; worst = min(worst, m)
            print(f"   (J1,J2)=({J1},{J2}) {field:7s}: T={T}, streams ({J2},{J1}), sum DoF "
                  f"{J1 + J2}/{T}; all 20 trials decodable: {allok}; min normalised sing. value {worst:.2e}")


# ----------------------------------------------------------------------------- helpers (F_p)
def rank_p(rows, p):
    M = [list(r) for r in rows]
    if not M:
        return 0
    M = np.array(M, dtype=np.int64) % p
    rk = 0
    nrow, ncol = M.shape
    for c in range(ncol):
        piv = None
        for i in range(rk, nrow):
            if M[i, c] != 0:
                piv = i; break
        if piv is None:
            continue
        M[[rk, piv]] = M[[piv, rk]]
        M[rk] = (M[rk] * pow(int(M[rk, c]), p - 2, p)) % p
        for i in range(nrow):
            if i != rk and M[i, c] != 0:
                M[i] = (M[i] - M[i, c] * M[rk]) % p
        rk += 1
        if rk == nrow:
            break
    return rk


def basis_p(rows, p):
    """Return a list of independent rows spanning span(rows)."""
    out = []
    for r in rows:
        if rank_p(out + [r], p) > len(out):
            out.append(list(np.array(r) % p))
    return out


def apply_Hp(h, v, p):
    T = len(v) // 2
    return [(h[0] * v[2 * t] + h[1] * v[2 * t + 1]) % p for t in range(T)]


def kron_p(w, n, p):
    return [(w[t] * n[c]) % p for t in range(len(w)) for c in range(2)]


def proj_points(p):
    return [(1, s) for s in range(p)] + [(0, 1)]


def R2():
    print("R2  Kronecker independence lemma, randomized adversarial search over F_p")
    for p in (7, 11):
        dirs = proj_points(p)
        for T in (2, 3, 4, 5, 6):
            tested, worst = 0, None
            for trial in range(1500 if T <= 4 else 600):
                a = dirs[rng.integers(len(dirs))]
                others = [d for d in dirs if d != a]
                J = int(rng.integers(2, min(len(others), 7) + 1))
                bs = [others[i] for i in rng.choice(len(others), J, replace=False)]
                rows = []
                for b in bs:  # kernel of I(x)b is F^T (x) n_b ; n_b = (b1, -b0)
                    n = ((b[1]) % p, (-b[0]) % p)
                    for _ in range(int(rng.integers(0, T + 1))):
                        rows.append(kron_p(list(rng.integers(0, p, T)), n, p))
                for _ in range(int(rng.integers(0, 3))):
                    rows.append(list(rng.integers(0, p, 2 * T)))
                V = basis_p(rows, p)
                if not V or len(V) > T:
                    continue
                if rank_p([apply_Hp(a, v, p) for v in V], p) != len(V):
                    continue
                tested += 1
                tot = sum(len(V) - rank_p([apply_Hp(b, v, p) for v in V], p) for b in bs)
                slack = len(V) - tot
                worst = slack if worst is None else min(worst, slack)
            print(f"   F_{p}, T={T}: {tested} injective (a,V,{{b_k}}) instances; min slack {worst} (>=0 required)")
    # necessity of injectivity: V = W (x) F^2, J = 3 directions
    p, T = 7, 2
    V = [kron_p([1, 0], (1, 0), p), kron_p([1, 0], (0, 1), p)]
    bs = [(1, 0), (0, 1), (1, 1)]
    tot = sum(len(V) - rank_p([apply_Hp(b, v, p) for v in V], p) for b in bs)
    print(f"   necessity: V = e1 (x) F^2 (no injective a): sum_k dim(V cap ker) = {tot} > dim V = {len(V)}")


def R3():
    print("R3  converse, randomized structured search for decodable (V1,V2) over F_7")
    p = 7
    dirs = proj_points(p)
    for (J1, J2) in [(1, 3), (2, 2), (2, 3), (3, 3)]:
        for T in (3, 4):
            best, viol, found = {}, 0, 0
            for trial in range(2500):
                sel = rng.choice(len(dirs), J1 + J2, replace=False)
                A = [dirs[i] for i in sel[:J1]]
                B = [dirs[i] for i in sel[J1:]]
                pool = A + B + [dirs[rng.integers(len(dirs))]]

                def rand_streams(k):
                    out = []
                    for _ in range(k):
                        if rng.random() < 0.8:
                            d = pool[rng.integers(len(pool))]
                            out.append(kron_p(list(rng.integers(0, p, T)), ((d[1]) % p, (-d[0]) % p), p))
                        else:
                            out.append(list(rng.integers(0, p, 2 * T)))
                    return out
                s1 = int(rng.integers(1, T + 1)); s2 = int(rng.integers(1, T + 1))
                V1, V2 = rand_streams(s1), rand_streams(s2)

                def ok_at(h, own, oth):
                    Ho = [apply_Hp(h, v, p) for v in own]
                    Hx = [apply_Hp(h, v, p) for v in oth]
                    ro = rank_p(Ho, p)
                    if ro != len(own):
                        return False
                    # option 1: treat other user as interference (zero-force)
                    if rank_p(Ho + Hx, p) == ro + rank_p(Hx, p):
                        return True
                    # option 2: decode all other-user streams too
                    return rank_p(Ho + Hx, p) == len(own) + len(oth)
                if all(ok_at(a, V1, V2) for a in A) and all(ok_at(b, V2, V1) for b in B):
                    found += 1
                    if J2 * s2 + (J2 - 1) * s1 > J2 * T or J1 * s1 + (J1 - 1) * s2 > J1 * T:
                        viol += 1
                    best[(s1, s2)] = best.get((s1, s2), 0) + 1
            mx = max((a + b for a, b in best), default=0)
            print(f"   (J1,J2)=({J1},{J2}) T={T}: {found} decodable schemes, violations {viol}, "
                  f"max |S1|+|S2| = {mx}, bound (J1+J2)T/(J1+J2-1) = {(J1 + J2) * T / (J1 + J2 - 1):.3f}")


# ----------------------------------------------------------------------------- R4
def realrep(h):
    """complex row (h1,h2) acting on (Re x1, Im x1, Re x2, Im x2) -> (Re y, Im y)."""
    r = []
    for c in h:
        r.append(np.array([[c.real, -c.imag], [c.imag, c.real]]))
    return np.hstack(r)


def null_space(M, tol=1e-10):
    u, s, vh = np.linalg.svd(M)
    rank = int((s > tol * s[0]).sum())
    return vh[rank:].T


def R4():
    print("R4  complex J1=1, J2=3: single-letter improper (real-linear) scheme, 3 real streams")
    ok_all, worst, kron_fail = True, np.inf, 0
    for trial in range(200):
        g = lambda: rng.normal(size=2) + 1j * rng.normal(size=2)
        a, b1, b2, b3 = g(), g(), g(), g()
        Ra, R1_, R2_, R3_ = realrep(a), realrep(b1), realrep(b2), realrep(b3)
        K1, K2, K3 = null_space(R1_), null_space(R2_), null_space(R3_)
        pnt = K1 @ rng.normal(size=2)                       # point on line ker B1 (in P^3)
        plane = np.column_stack([pnt, K2])                   # 3-dim span(p, ker B2)
        # q in plane cap ker B3: solve plane @ x = K3 @ y
        N = null_space(np.hstack([plane, -K3]))
        q = K3 @ N[3:, 0]
        V1 = np.column_stack([pnt, q])                       # 2 real streams for user 1
        v2 = null_space(Ra) @ rng.normal(size=2)             # 1 real stream for user 2, ZF at a
        V2 = v2.reshape(4, 1)
        dims = [2 - rank_f(R @ V1, 1e-8) for R in (R1_, R2_, R3_)]
        if sum(dims) > 2 and rank_f(Ra @ V1, 1e-8) == 2:
            kron_fail += 1
        okA, mA = check_receiver(Ra, V1, V2)
        okBs = [check_receiver(R, V2, V1) for R in (R1_, R2_, R3_)]
        ok_all &= okA and all(o for o, _ in okBs)
        worst = min([worst, mA] + [m for _, m in okBs])
    print(f"   200 random complex instances: all decodable {ok_all} (user1: 2 real streams, user2: 1 real stream "
          f"=> 3/2 complex DoF > linear-proper value 4/3); min margin {worst:.2e}")
    print(f"   instances where the 2-dim user-1 space meets all three user-2 kernels with H_a injective "
          f"(Kronecker-lemma sum = 3 > dim 2): {kron_fail}/200")


# ----------------------------------------------------------------------------- R5
def Hb(p):
    p = p[p > 1e-300]
    return float(-(p * np.log2(p)).sum())


def ratio(pts, w):
    w = w / w.sum()
    def ent(keys):
        d = {}
        for k, x in zip(keys, w):
            d[k] = d.get(k, 0.0) + x
        return Hb(np.array(list(d.values())))
    A = [x for x, _ in pts]; B = [y for _, y in pts]
    Z = [x + y for x, y in pts]; D = [x - y for x, y in pts]
    hj = ent(pts); ha, hb, hz, hd = ent(A), ent(B), ent(Z), ent(D)
    delta = 2 * ha + 2 * hb + 2 * hz - 3 * hj
    I = hd + hz - hj
    return I, delta


def R5():
    print("R5  heuristic search for sup I(A-B;A+B)/delta on sparse wide supports in Z^2")
    best = (0, 0, 0, None)
    for trial in range(400):
        m = int(rng.integers(3, 9))
        R = int(rng.choice([2, 5, 30]))
        pts = list({(int(rng.integers(-R, R + 1)), int(rng.integers(-R, R + 1))) for _ in range(m)})
        if len(pts) < 2:
            continue
        L = rng.normal(size=len(pts))
        def f(L):
            w = np.exp(L - L.max())
            I, d = ratio(pts, w)
            return (I / d if d > 1e-3 else 0.0), I, d
        cur = f(L)
        step = 1.0
        for it in range(300):
            L2 = L + rng.normal(size=len(pts)) * step
            c2 = f(L2)
            if c2[0] > cur[0]:
                L, cur = L2, c2
            else:
                step *= 0.995
        if cur[0] > best[0]:
            best = (cur[0], cur[1], cur[2], pts)
    print(f"   best ratio {best[0]:.4f} (I={best[1]:.4f}, delta={best[2]:.4f}) on support {sorted(best[3])}")


if __name__ == "__main__":
    R1(); R2(); R3(); R4(); R5()
