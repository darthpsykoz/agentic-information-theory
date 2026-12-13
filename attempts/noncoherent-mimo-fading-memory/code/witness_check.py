"""Numerical audit of the explicit Jacobian witness in
attempts/noncoherent-mimo-fading-memory/2026-12-12-codex-new-r1-d.md (Claim 2),
plus generic-rank checks for the cyclic Fourier-coloured block model and the
one-stream "tone witness" of 2026-12-13-claude-opus-5-5-*.md (Claim 3).

Everything is finite-dimensional linear algebra in double precision; it checks
ranks and least singular values, it proves nothing about the stationary channel.

Usage:  python3 witness_check.py            (runs all sections, < 1 min)
"""
import numpy as np

rng = np.random.default_rng(20261213)


def tones(N, freqs):
    k = np.arange(N)[:, None]
    return np.exp(2j * np.pi * k * np.asarray(freqs)[None, :] / N)


# ---------------------------------------------------------------------------
# Section A: the codex-new-r1-d witness.
#   N = m L, U_i = z^{iL}, H_ri = c_ri z^{(r-i) b} for 0 <= r-i <= q, else 0,
#   variables: all m N input samples and, for every link (r,i), the fading
#   directions z^j / sqrt(N), 0 <= j < d = q b.
# ---------------------------------------------------------------------------
def codex_witness_jacobian(m, R, b, L, C):
    q = R - m
    d = q * b
    N = m * L
    assert L >= R * b, "needs L >= R b"
    U = [tones(N, [i * L])[:, 0] for i in range(m)]
    H = {}
    for r in range(R):
        for i in range(m):
            H[(r, i)] = C[r, i] * tones(N, [(r - i) * b])[:, 0] if 0 <= r - i <= q else np.zeros(N, complex)
    F = tones(N, range(d)) / np.sqrt(N)  # N x d fading directions
    cols = []
    # input columns
    for i in range(m):
        blk = np.zeros((R * N, N), complex)
        for r in range(R):
            blk[r * N:(r + 1) * N, :] = np.diag(H[(r, i)])
        cols.append(blk)
    # fading columns
    for r in range(R):
        for i in range(m):
            blk = np.zeros((R * N, d), complex)
            blk[r * N:(r + 1) * N, :] = U[i][:, None] * F
            cols.append(blk)
    return np.hstack(cols)


def section_A():
    print("== Section A: codex-new-r1-d witness, least singular value vs N ==")
    for (m, R) in [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (2, 5)]:
        q = R - m
        C = np.zeros((R, m), complex)
        for r in range(R):
            for i in range(m):
                if 0 <= r - i <= q:
                    C[r, i] = rng.normal() + 1j * rng.normal()
        row = []
        for b in [1, 2, 3, 4, 6]:
            for extra in [0, 3]:
                L = R * b + extra
                J = codex_witness_jacobian(m, R, b, L, C)
                s = np.linalg.svd(J, compute_uv=False)
                ncol = J.shape[1]
                rank = int(np.sum(s > 1e-9 * s[0]))
                row.append((b, L, m * L, ncol, rank, s[-1]))
        print(f"(m,R)=({m},{R})  [b, L, N, #cols, rank, sigma_min]")
        for t in row:
            flag = "" if t[3] == t[4] else "   <-- RANK DEFICIENT"
            print("   ", t[0], t[1], t[2], t[3], t[4], f"{t[5]:.4f}{flag}")


# ---------------------------------------------------------------------------
# Section B: generic rank of the cyclic Fourier-coloured block model.
#   y_r = sum_i h_ri .* x_i,  h_ri in span{z^j : j in J} (same J for all links).
#   Count prediction: min(R N, m N + R m |J| - m).
# ---------------------------------------------------------------------------
def generic_jacobian(N, J, m, R, x=None, g=None):
    FJ = tones(N, J)
    Q = len(J)
    if x is None:
        x = rng.normal(size=(m, N)) + 1j * rng.normal(size=(m, N))
    if g is None:
        g = rng.normal(size=(R, m, Q)) + 1j * rng.normal(size=(R, m, Q))
    h = np.einsum('nq,rmq->rmn', FJ, g)
    blocks = []
    for i in range(m):
        blk = np.zeros((R * N, N), complex)
        for r in range(R):
            blk[r * N:(r + 1) * N, :] = np.diag(h[r, i])
        blocks.append(blk)
    for r in range(R):
        for i in range(m):
            blk = np.zeros((R * N, Q), complex)
            blk[r * N:(r + 1) * N, :] = x[i][:, None] * FJ
            blocks.append(blk)
    return np.hstack(blocks)


def num_rank(A, tol=1e-8):
    s = np.linalg.svd(A, compute_uv=False)
    return int(np.sum(s > tol * s[0])), s


def section_B():
    print("\n== Section B: generic Jacobian rank, cyclic Fourier block model ==")
    print("   [N, m, R, J-type, |J|, rank, predicted min(RN, mN+Rm|J|-m)]")
    cases = []
    for (N, m, R) in [(24, 1, 2), (24, 1, 3), (24, 2, 3), (30, 2, 3), (24, 2, 4), (30, 3, 4)]:
        for frac in [0.1, 0.2, 0.3, 0.45]:
            Q = max(1, int(round(frac * N)))
            Jc = list(range(Q))
            Jm = sorted(set(list(range(Q // 2)) + list(range(N // 2, N // 2 + Q - Q // 2))))
            Jr = sorted(rng.choice(N, size=Q, replace=False).tolist())
            for name, J in [("interval", Jc), ("two-band", Jm), ("random", Jr)]:
                A = generic_jacobian(N, J, m, R)
                rk, _ = num_rank(A)
                pred = min(R * N, m * N + R * m * len(J) - m)
                cases.append((N, m, R, name, len(J), rk, pred))
    bad = 0
    for c in cases:
        flag = "" if c[5] == c[6] else "   <-- differs"
        bad += c[5] != c[6]
        print("   ", *c, flag)
    print(f"   cases differing from count formula: {bad} / {len(cases)}")


# ---------------------------------------------------------------------------
# Section C: one-stream tone witness (Claim 3 of the 2026-12-13 attempt).
#   x = 1 (constant), h_r = z^{a_r} with a_r in S \ Jvar, fading variables Jvar.
#   Predicted rank: R |Jvar| + |U_r (E - a_r)|, E = Z_N \ Jvar; columns orthogonal.
# ---------------------------------------------------------------------------
def tone_witness_rank(N, Jvar, a):
    R = len(a)
    Jvar = sorted(Jvar)
    FJ = tones(N, Jvar)
    blocks = []
    blk = np.zeros((R * N, N), complex)
    for r in range(R):
        blk[r * N:(r + 1) * N, :] = np.diag(tones(N, [a[r]])[:, 0])
    blocks.append(blk)
    for r in range(R):
        b2 = np.zeros((R * N, len(Jvar)), complex)
        b2[r * N:(r + 1) * N, :] = FJ
        blocks.append(b2)
    A = np.hstack(blocks)
    rk, s = num_rank(A)
    E = set(range(N)) - set(Jvar)
    cover = set()
    for ar in a:
        cover |= {(e - ar) % N for e in E}
    return rk, R * len(Jvar) + len(cover), s


def section_C():
    print("\n== Section C: one-stream tone witness, rank formula R|Jvar| + |U(E - a_r)| ==")
    trials = 0
    agree = 0
    for _ in range(60):
        N = int(rng.integers(12, 40))
        R = int(rng.integers(2, 5))
        Q = int(rng.integers(1, N - R))
        S = sorted(rng.choice(N, size=Q + R, replace=False).tolist())
        a = S[:R]
        Jvar = S[R:]
        rk, pred, s = tone_witness_rank(N, Jvar, a)
        trials += 1
        agree += (rk == pred)
    print(f"   random (N, R, S, a): rank formula agrees in {agree}/{trials} trials")
    # the interval example from the attempt: S = [0, Q), a_r = r (N - Q) shifted into S
    for (N, R, Q) in [(30, 3, 21), (30, 3, 24), (40, 4, 31), (36, 2, 20)]:
        a = [r * (N - Q) for r in range(R)]
        a = [x for x in a if x < Q]
        Jvar = [j for j in range(Q) if j not in a]
        rk, pred, s = tone_witness_rank(N, Jvar, a)
        print(f"   interval N={N} R={R} |S|={Q} a={a}: rank={rk} predicted={pred} "
              f"RN={R*N}  rank-R|Jvar|={rk - R*len(Jvar)} (vs N={N})")


def section_D():
    print("\n== Section D: two-band example S = [0,a) U [1/2,1/2+a), a = 0.4, R = 3 ==")
    for N in [30, 60, 90]:
        A = int(round(0.4 * N)); H = N // 2
        S = list(range(0, A)) + list(range(H, H + A))
        Sc = sorted(set(range(N)) - set(S))
        w = H - A  # length of each complement piece
        a = [0, w, 2 * w]
        assert all(x in S for x in a)
        Jvar = [j for j in S if j not in a]
        rk, pred, s = tone_witness_rank(N, Jvar, a)
        E = set(range(N)) - set(Jvar)
        union = len(set((e - x) % N for x in a for e in E))
        # block-model lower bound on DoF: rank - R|S|  (fiber dimension R|S| at generic x)
        print(f"   N={N}: tone-witness rank={rk} (pred {pred}); rank - R|S| = {rk - 3*len(S)}; "
              f"target R|S^c| = {3*len(Sc)}; generic rank = {num_rank(generic_jacobian(N, S, 1, 3))[0]} "
              f"(count min(RN, N+R|S|-1) = {min(3*N, N + 3*len(S) - 1)})")


if __name__ == "__main__":
    section_A()
    section_B()
    section_C()
    section_D()
