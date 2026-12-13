"""Numerical search for univariate polynomial (rational-curve) codes.

A polynomial code with A-degree n1-1 and B-degree n2-1 is a restriction
    <p1,p2,p3>  <=  P_{n1,n2}
of the polynomial-multiplication tensor: there are alpha (p1p2 x n1),
beta (p2p3 x n2) and a decoder c (p1p3 x (n1+n2-1)) with
    T[q,x,y] = sum_{i,j} c[q,i+j] alpha[x,i] beta[y,j]          (*)
where T is the matrix-multiplication tensor (q=(u,w), x=(u,v), y=(v,w)).
Any n1+n2-1 distinct evaluation points then decode, so (*) gives
recovery threshold K = n1+n2-1 for every N >= K (over R or C).

We minimise ||residual of (*)|| by Levenberg-Marquardt from random
starts (real or complex unknowns) and report the best residual.
A residual ~1e-12 is a (numerical) solution; a residual bounded away
from 0 over many restarts is only *evidence* of non-existence.

usage: python3 polycode_search.py p1 p2 p3 n1 n2 restarts seed [complex]
"""
import sys
import numpy as np
from scipy.optimize import least_squares


def mm_tensor(p1, p2, p3):
    T = np.zeros((p1 * p3, p1 * p2, p2 * p3))
    for u in range(p1):
        for v in range(p2):
            for w in range(p3):
                T[u * p3 + w, u * p2 + v, v * p3 + w] = 1.0
    return T


def make_problem(p1, p2, p3, n1, n2):
    T = mm_tensor(p1, p2, p3)
    Q, X, Y = T.shape
    L = n1 + n2 - 1
    sizes = [X * n1, Y * n2, Q * L]
    S = np.zeros((L, n1, n2))          # S[k,i,j] = [i+j == k]
    for i in range(n1):
        for j in range(n2):
            S[i + j, i, j] = 1.0

    def unpack(z):
        a = z[:sizes[0]].reshape(X, n1)
        b = z[sizes[0]:sizes[0] + sizes[1]].reshape(Y, n2)
        c = z[sizes[0] + sizes[1]:].reshape(Q, L)
        return a, b, c

    def model(z):
        a, b, c = unpack(z)
        H = np.einsum('qk,kij->qij', c, S)          # Hankel decoder slices
        return np.einsum('xi,qij,yj->qxy', a, H, b)

    def jac(z):
        a, b, c = unpack(z)
        H = np.einsum('qk,kij->qij', c, S)
        nz = sum(sizes)
        J = np.zeros((Q, X, Y, nz), dtype=z.dtype)
        HbT = np.einsum('qij,yj->qiy', H, b)
        aH = np.einsum('xi,qij->qxj', a, H)
        conv = np.einsum('xi,kij,yj->kxy', a, S, b)
        for x in range(X):
            for i in range(n1):
                J[:, x, :, x * n1 + i] = HbT[:, i, :]
        off = sizes[0]
        for y in range(Y):
            for j in range(n2):
                J[:, :, y, off + y * n2 + j] = aH[:, :, j]
        off = sizes[0] + sizes[1]
        for q in range(Q):
            for k in range(L):
                J[q, :, :, off + q * L + k] = conv[k]
        return J.reshape(Q * X * Y, nz)

    return T, sum(sizes), model, jac


def run(p1, p2, p3, n1, n2, restarts, seed, cplx=False):
    T, nz, model, jac = make_problem(p1, p2, p3, n1, n2)
    rng = np.random.default_rng(seed)
    best = np.inf
    for r in range(restarts):
        # Tikhonov rows lam*z keep the parameters bounded (so that border-rank
        # "approximate" schemes are not mistaken for exact codes) and make the
        # system overdetermined so MINPACK Levenberg-Marquardt applies.
        if not cplx:
            z = rng.standard_normal(nz)
            for lam in (1e-2, 1e-4, 1e-7):
                f = lambda z, lam=lam: np.concatenate([(model(z) - T).ravel(), lam * z])
                jf = lambda z, lam=lam: np.vstack([jac(z), lam * np.eye(nz)])
                sol = least_squares(f, z, jac=jf, method='lm', max_nfev=1500,
                                    xtol=1e-15, ftol=1e-15, gtol=1e-15)
                z = sol.x
            fun = (model(z) - T).ravel()
        else:
            w = rng.standard_normal(2 * nz)
            for lam in (1e-2, 1e-4, 1e-7):
                def f(w, lam=lam):
                    r_ = (model(w[:nz] + 1j * w[nz:]) - T).ravel()
                    return np.concatenate([r_.real, r_.imag, lam * w])

                def jf(w, lam=lam):
                    J = jac(w[:nz] + 1j * w[nz:])
                    return np.vstack([np.block([[J.real, -J.imag], [J.imag, J.real]]),
                                      lam * np.eye(2 * nz)])
                sol = least_squares(f, w, jac=jf, method='lm', max_nfev=1500,
                                    xtol=1e-15, ftol=1e-15, gtol=1e-15)
                w = sol.x
            fun = (model(w[:nz] + 1j * w[nz:]) - T).ravel()

        class _S:  # uniform reporting
            pass
        sol2 = _S(); sol2.fun = fun; sol2.x = sol.x; sol2.nfev = sol.nfev
        sol = sol2
        res = np.linalg.norm(sol.fun)
        if res < best:
            best, bestnorm = res, np.max(np.abs(sol.x))
        # a residual -> 0 with exploding parameters signals an approximate
        # (border-rank) scheme, not an exact code; report the size
        print(f"restart {r}: residual {res:.3e} max|z| {np.max(np.abs(sol.x)):.2e}"
              f" nfev {sol.nfev}", flush=True)
    print(f"RESULT p=({p1},{p2},{p3}) n1={n1} n2={n2} K={n1 + n2 - 1} "
          f"{'complex' if cplx else 'real'} restarts={restarts} seed={seed} "
          f"best_residual={best:.3e} its_max|z|={bestnorm:.2e}", flush=True)
    return best


if __name__ == '__main__':
    a = sys.argv[1:]
    run(*map(int, a[:7]), cplx=(len(a) > 7 and a[7] == 'complex'))
