"""Dimension-count ("algebraic DoF") of structured two-antenna input families in the
cyclic Fourier-coloured block model  y_r = sum_i h_ri .* x_i,  h_ri in span{z^j: j in J}.

For an input family x = phi(theta) (polynomial in theta), at a random point we compute
   rank_total = rank of d(theta, g) -> y          (output dimension)
   rank_cond  = rank of d g -> y at fixed x        (fiber / conditional dimension)
   dof        = rank_total - rank_cond
which is the log P-coefficient of h(Y) - h(Y|X) predicted by the Jacobian method for the
block model.  The question probed: does any natural family beat the integer-stream
benchmark max_m min{ m N (minus O(1)), R(N - m|J|) } in the intermediate regime?
Finite computation, double precision, random points; evidence only.

Usage: python3 family_dof.py     (< 1 min)
"""
import numpy as np

rng = np.random.default_rng(7)


def cg(*shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def tones(N, freqs):
    k = np.arange(N)[:, None]
    return np.exp(2j * np.pi * k * np.asarray(freqs)[None, :] / N)


def rank(A, tol=1e-8):
    s = np.linalg.svd(A, compute_uv=False)
    return int(np.sum(s > tol * s[0])) if s.size else 0


def dof(N, J, R, x, Dx):
    """x: (m, N) input point; Dx: list over i of (N, p) derivative of x_i w.r.t. theta."""
    m = x.shape[0]
    FJ = tones(N, J)
    Q = len(J)
    g = cg(R, m, Q)
    h = np.einsum('nq,rmq->rmn', FJ, g)
    p = Dx[0].shape[1]
    Jin = np.zeros((R * N, p), complex)
    for r in range(R):
        for i in range(m):
            Jin[r * N:(r + 1) * N, :] += h[r, i][:, None] * Dx[i]
    Jf = np.zeros((R * N, R * m * Q), complex)
    c = 0
    for r in range(R):
        for i in range(m):
            Jf[r * N:(r + 1) * N, c:c + Q] = x[i][:, None] * FJ
            c += Q
    rt = rank(np.hstack([Jin, Jf]))
    rc = rank(Jf)
    return rt, rc, rt - rc


def fam_generic(N, m):
    x = cg(m, N)
    Dx = []
    for i in range(m):
        D = np.zeros((N, m * N), complex)
        D[:, i * N:(i + 1) * N] = np.eye(N)
        Dx.append(D)
    return x, Dx


def fam_product(N, sbasis):
    """x1 generic, x2 = x1 .* s, s in span(sbasis)."""
    k = sbasis.shape[1]
    x1 = cg(N)
    a = cg(k)
    s = sbasis @ a
    x = np.vstack([x1, x1 * s])
    D1 = np.hstack([np.eye(N), np.zeros((N, k))])
    D2 = np.hstack([np.diag(s), x1[:, None] * sbasis])
    return x, [D1, D2]


def fam_subspace(N, basis2):
    """x1 generic, x2 in span(basis2)."""
    k = basis2.shape[1]
    x1 = cg(N)
    x2 = basis2 @ cg(k)
    D1 = np.hstack([np.eye(N), np.zeros((N, k))])
    D2 = np.hstack([np.zeros((N, N)), basis2])
    return np.vstack([x1, x2]), [D1, D2]


def fam_product_plus(N, sbasis, wbasis):
    """x2 = x1 .* s + w, s in span(sbasis), w in span(wbasis)."""
    k, l = sbasis.shape[1], wbasis.shape[1]
    x1 = cg(N)
    s = sbasis @ cg(k)
    w = wbasis @ cg(l)
    x = np.vstack([x1, x1 * s + w])
    D1 = np.hstack([np.eye(N), np.zeros((N, k + l))])
    D2 = np.hstack([np.diag(s), x1[:, None] * sbasis, wbasis])
    return x, [D1, D2]


def fam_quadratic_random(N, k):
    """x1 generic; x2 = x1 .* (A t) + (B t) .* (C t) with t in C^k, random A,B,C (N x k)."""
    A, B, C = cg(N, k), cg(N, k), cg(N, k)
    x1 = cg(N)
    t = cg(k)
    At, Bt, Ct = A @ t, B @ t, C @ t
    x2 = x1 * At + Bt * Ct
    D1 = np.hstack([np.eye(N), np.zeros((N, k))])
    D2 = np.hstack([np.diag(At), x1[:, None] * A + Ct[:, None] * B + Bt[:, None] * C])
    return np.vstack([x1, x2]), [D1, D2]


def main():
    N, R = 36, 3
    for Q in [7, 9, 11]:
        J = list(range(Q))
        mu = Q / N
        print(f"\n=== N={N}, R={R}, J=[0,{Q}) (mu={mu:.3f}) ===")
        b1 = min(N - 1, R * (N - Q))  # m=1 benchmark (one scaling ambiguity)
        b2 = min(2 * N - 4, R * (N - 2 * Q))  # m=2 benchmark (GL(2) ambiguity)
        print(f"benchmarks: m=1 -> {b1}, m=2 -> {b2}; best integer = {max(b1, b2)}; "
              f"continuous chord R/(1+R mu)*N = {R / (1 + R * mu) * N:.1f}; "
              f"upper min(2N, R(N-Q)) = {min(2 * N, R * (N - Q))}")
        res = []
        x, D = fam_generic(N, 1)
        res.append(("1 generic stream", dof(N, J, R, x, D)))
        x, D = fam_generic(N, 2)
        res.append(("2 generic streams", dof(N, J, R, x, D)))
        for beta in [2, 4, 6, 9, 14, 20]:
            sb = tones(N, list(range(-(beta // 2), beta - beta // 2)))
            x, D = fam_product(N, sb)
            res.append((f"x2=x1*s, s lowpass dim {beta}", dof(N, J, R, x, D)))
        for k in [4, 9, 18, 27]:
            sb = tones(N, sorted(rng.choice(N, size=k, replace=False)))
            x, D = fam_product(N, sb)
            res.append((f"x2=x1*s, s random tones dim {k}", dof(N, J, R, x, D)))
        for k in [6, 12, 18, 24, 30]:
            E = np.eye(N)[:, :k]
            x, D = fam_subspace(N, E)
            res.append((f"x2 time-limited to {k} contiguous slots", dof(N, J, R, x, D)))
            E = np.eye(N)[:, sorted(rng.choice(N, size=k, replace=False))]
            x, D = fam_subspace(N, E)
            res.append((f"x2 on {k} random slots", dof(N, J, R, x, D)))
            E = np.eye(N)[:, list(range(0, N, max(1, N // k)))[:k]]
            x, D = fam_subspace(N, E)
            res.append((f"x2 on {k} periodic slots", dof(N, J, R, x, D)))
        for beta in [3, 6]:
            for k in [6, 12, 18]:
                sb = tones(N, list(range(beta)))
                wb = np.eye(N)[:, :k]
                x, D = fam_product_plus(N, sb, wb)
                res.append((f"x2=x1*s+w, s band {beta}, w {k} slots", dof(N, J, R, x, D)))
        for k in [3, 6, 12, 24]:
            x, D = fam_quadratic_random(N, k)
            res.append((f"x2=x1*(At)+(Bt)*(Ct), k={k}", dof(N, J, R, x, D)))
        best = max(b1, b2)
        for name, (rt, rc, d) in res:
            flag = "  <-- exceeds integer benchmark" if d > best else ""
            print(f"  {name:45s} rank={rt:4d} cond={rc:4d} dof={d:4d}{flag}")


if __name__ == "__main__":
    main()
