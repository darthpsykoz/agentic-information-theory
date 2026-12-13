"""Referee checks for attempts/noncoherent-mimo-fading-memory/2026-12-12-codex-new-r1-d.md
(Claims 1-2) as audited in 2026-12-13-claude-opus-5-5-referee-stationary-transfer.md.

Sections (all finite-dimensional, double precision; nothing here proves an asymptotic claim):
  A. Claim 1 core inequality
        log det(I + c * sum_i D_{x_i} T_n(1_S) D_{x_i}^*) >= |S| * sum_k log(1 + c ||x_k||^2)
     for bursty (very unequal) input powers, T in {1,2,3}, interval and two-band S.
  B. Binomial-window tone approximation (conditional-entropy step of Claim 2):
     every length-N tone with frequency in the band lies within (N+a) cos(pi eps)^a of a
     fixed space of dimension <= (mu+2 eps)(N+2a)+2.  Checked on a fine frequency grid.
  C. Stationary transfer of the explicit witness: Jacobian of the *actual* stationary
     representation H = sum_j sqrt(w_j) a_j G_j + W (spectral averages a_j over intervals of
     width N^-4 of a non-flat band-limited density) at the witness point; compares its least
     singular value with the ideal cyclic witness and with the bound N^-2 (sigma_0 - o(1)).
     Also checks that the remainder covariance T_N - sum_j w_j a_j a_j^* is PSD.
  D. Homogeneity / circle-averaging bound: Monte Carlo estimate of E log|J| for the projected
     Jacobian determinant over the full Gaussian vector, versus the proven lower bound
        log|J(g0)| - D log||g0|| - D*gamma_Euler/2.

Usage: python3 referee_transfer_checks.py      (about 1-2 minutes)
"""
import numpy as np

rng = np.random.default_rng(20261213)
EULER = 0.5772156649015329


# ----------------------------------------------------------------------------- helpers
def toeplitz_indicator(n, intervals):
    """T_n(1_S) for S a finite union of intervals [lo, hi) (in cycles), entries
    int_S e^{2 pi i (k-l) lam} d lam."""
    k = np.arange(n)
    D = k[:, None] - k[None, :]
    T = np.zeros((n, n), complex)
    for lo, hi in intervals:
        with np.errstate(divide="ignore", invalid="ignore"):
            val = (np.exp(2j * np.pi * D * hi) - np.exp(2j * np.pi * D * lo)) / (2j * np.pi * D)
        val[D == 0] = hi - lo
        T += val
    return T


def tone(N, lam):
    return np.exp(2j * np.pi * np.arange(N) * lam)


# ----------------------------------------------------------------------------- Section A
def section_A():
    print("== A: Claim 1 log-det inequality (min over trials of LHS - RHS; must be >= 0) ==")
    worst = np.inf
    for trial in range(300):
        n = int(rng.integers(4, 40))
        T = int(rng.integers(1, 4))
        if trial % 2 == 0:
            lo = rng.uniform(-0.5, 0.3)
            S = [(lo, lo + rng.uniform(0.02, 0.2))]
        else:
            S = [(-0.4, -0.4 + rng.uniform(0.02, 0.15)), (0.1, 0.1 + rng.uniform(0.02, 0.2))]
        mu = sum(h - l for l, h in S)
        TS = toeplitz_indicator(n, S)
        # bursty powers: log-uniform over 12 decades, some exact zeros
        x = (rng.normal(size=(T, n)) + 1j * rng.normal(size=(T, n)))
        x *= 10 ** rng.uniform(-6, 6, size=(1, n))
        x[:, rng.random(n) < 0.2] = 0
        c = 10 ** rng.uniform(-3, 0)
        K = sum(np.diag(x[i]) @ TS @ np.diag(x[i]).conj() for i in range(T))
        # eigenvalues of the PSD matrix c*K, computed stably (K can have entries ~1e12)
        ev = np.clip(np.linalg.eigvalsh((c * K + (c * K).conj().T) / 2), 0, None)
        lhs = np.sum(np.log1p(ev))
        p = np.sum(np.abs(x) ** 2, axis=0)
        rhs = mu * np.sum(np.log1p(c * p))
        val = (lhs - rhs) / max(1.0, abs(rhs))
        assert np.isfinite(val), "non-finite value"
        worst = min(worst, val)
    print(f"   300 trials: min relative slack (LHS-RHS)/max(1,|RHS|) = {worst:.3e}")


# ----------------------------------------------------------------------------- Section B
def section_B():
    print("\n== B: binomial-window tone approximation ==")
    for (N, a, eps, mu) in [(60, 40, 0.1, 0.2), (100, 60, 0.08, 0.3), (160, 90, 0.06, 0.25)]:
        M = N + 2 * a
        lo, hi = 0.1, 0.1 + mu
        freqs = np.arange(M) / M
        def circ_dist(f, a_, b_):
            # distance on the circle from f to the interval [a_, b_]
            d = np.minimum(np.abs(((f - a_ + 0.5) % 1) - 0.5), np.abs(((f - b_ + 0.5) % 1) - 0.5))
            inside = ((f - a_) % 1) <= (b_ - a_)
            return np.where(inside, 0.0, d)
        keep = circ_dist(freqs, lo, hi) < eps
        F = np.exp(2j * np.pi * np.outer(np.arange(M), freqs[keep])) / np.sqrt(M)
        V = F[a:a + N, :]                      # restriction to the central window
        Q, s, _ = np.linalg.svd(V, full_matrices=False)
        Q = Q[:, s > 1e-13 * s[0]]
        worst = 0.0
        for lam in np.linspace(lo, hi, 400):
            e = tone(N, lam)
            r = e - Q @ (Q.conj().T @ e)
            worst = max(worst, np.linalg.norm(r))
        bound = (N + a) * np.cos(np.pi * eps) ** a
        print(f"   N={N} a={a} eps={eps} mu={mu}: dim={Q.shape[1]} <= (mu+2eps)M+2="
              f"{(mu + 2 * eps) * M + 2:.1f};  max residual={worst:.2e}  bound={bound:.2e}")


# ----------------------------------------------------------------------------- Section C/D
def density(lam, lo, mu):
    """non-flat density on [lo, lo+mu], zero elsewhere, total mass 1"""
    t = (lam - lo) / mu
    f = np.where((t > 0) & (t < 1), np.sin(np.pi * t) ** 2 * (1 + 0.8 * np.cos(6 * np.pi * t)) + 0.05 * t, 0.0)
    return f


def build_representation(N, lo, mu, theta, d, nquad=64):
    """intervals I_j of width N^-4 centred at theta + j/N (j=0..d); returns w_j, a_j."""
    norm_grid = np.linspace(lo, lo + mu, 200001)
    Z = np.trapezoid(density(norm_grid, lo, mu), norm_grid)
    half = 0.5 * N ** -4.0
    w, A = [], []
    for j in range(d + 1):
        c = theta + j / N
        g = np.linspace(c - half, c + half, nquad)
        fd = density(g, lo, mu) / Z
        wj = np.trapezoid(fd, g)
        aj = np.trapezoid(fd[None, :] * np.exp(2j * np.pi * np.outer(np.arange(N), g)), g, axis=1) / wj
        w.append(wj); A.append(aj)
    return np.array(w), np.array(A), Z


def full_toeplitz(N, lo, mu, Z, ngrid=200001):
    g = np.linspace(lo, lo + mu, ngrid)
    fd = density(g, lo, mu) / Z
    k = np.arange(N)
    r = np.array([np.trapezoid(fd * np.exp(2j * np.pi * kk * g), g) for kk in range(N)])
    T = np.empty((N, N), complex)
    for i in range(N):
        for jj in range(N):
            T[i, jj] = r[i - jj] if i >= jj else np.conj(r[jj - i])
    return T


def jacobian_actual(m, R, N, L, b, Cm, w, A, kept_js):
    """Jacobian at the witness of s_r = sum_i u_i * h_ri, w.r.t. all inputs (time domain)
    and kept fading coefficients G_{ri,j}, j in kept_js; h_ri = c_ri a_{(r-i)b} at the witness."""
    q = R - m
    U = [np.exp(2j * np.pi * np.arange(N) * (i * L) / N) for i in range(m)]
    H = {}
    for r in range(R):
        for i in range(m):
            H[(r, i)] = Cm[r, i] * A[(r - i) * b] if 0 <= r - i <= q else np.zeros(N, complex)
    cols = []
    for i in range(m):
        blk = np.zeros((R * N, N), complex)
        for r in range(R):
            blk[r * N:(r + 1) * N, :] = np.diag(H[(r, i)])
        cols.append(blk)
    for r in range(R):
        for i in range(m):
            blk = np.zeros((R * N, len(kept_js)), complex)
            for t, j in enumerate(kept_js):
                blk[r * N:(r + 1) * N, t] = U[i] * np.sqrt(w[j]) * A[j]
            cols.append(blk)
    return np.hstack(cols)


def jacobian_ideal(m, R, N, L, b, Cm, theta, kept_js):
    q = R - m
    U = [np.exp(2j * np.pi * np.arange(N) * (i * L) / N) for i in range(m)]
    car = tone(N, theta)
    cols = []
    for i in range(m):
        blk = np.zeros((R * N, N), complex)
        for r in range(R):
            if 0 <= r - i <= q:
                blk[r * N:(r + 1) * N, :] = np.diag(Cm[r, i] * car * tone(N, (r - i) * b / N))
        cols.append(blk)
    for r in range(R):
        for i in range(m):
            blk = np.zeros((R * N, len(kept_js)), complex)
            for t, j in enumerate(kept_js):
                blk[r * N:(r + 1) * N, t] = U[i] * car * tone(N, j / N) / np.sqrt(N)
            cols.append(blk)
    return np.hstack(cols)


def banded_C(m, R):
    q = R - m
    C = np.zeros((R, m), complex)
    for r in range(R):
        for i in range(m):
            if 0 <= r - i <= q:
                C[r, i] = rng.normal() + 1j * rng.normal()
    return C


def section_C():
    print("\n== C: stationary transfer of the witness (actual spectral-average representation) ==")
    print("   [m,R,b,L,N,d, sigma_min ideal, sigma_min normalized actual, ||diff||_F,"
          " sigma_min actual, sqrt(N min_j w_j)*sigma_norm, all j good (w_j>=N^-5)?, min eig remainder cov]")
    lo, mu = -0.4, 0.8   # wide enough that theta + j/N, j <= d, fits for these small N
    for (m, R, b) in [(1, 2, 2), (1, 3, 2), (2, 3, 1), (2, 3, 2), (2, 4, 2)]:
        q = R - m
        Cm = banded_C(m, R)
        for L in [R * b, R * b + 2]:
            N = m * L
            d = q * b
            theta = lo + 0.3 * (mu - d / N)       # keeps the grid theta + j/N, j<=d, inside the band
            w, A, Z = build_representation(N, lo, mu, theta, d)
            kept = list(range(d))
            J_id = jacobian_ideal(m, R, N, L, b, Cm, theta, kept)
            J_ac = jacobian_actual(m, R, N, L, b, Cm, w, A, kept)
            # normalized: divide fading columns by sqrt(N w_j)
            scale = np.ones(J_ac.shape[1])
            off = m * N
            for blk in range(R * m):
                for t, j in enumerate(kept):
                    scale[off + blk * len(kept) + t] = 1 / np.sqrt(N * w[j])
            J_norm = J_ac * scale[None, :]
            s_id = np.linalg.svd(J_id, compute_uv=False)[-1]
            s_nm = np.linalg.svd(J_norm, compute_uv=False)[-1]
            s_ac = np.linalg.svd(J_ac, compute_uv=False)[-1]
            diff = np.linalg.norm(J_norm - J_id)
            T = full_toeplitz(N, lo, mu, Z)
            Rem = T - sum(w[j] * np.outer(A[j], A[j].conj()) for j in range(d + 1))
            mineig = np.linalg.eigvalsh((Rem + Rem.conj().T) / 2)[0]
            print(f"   {m} {R} {b} {L:2d} {N:2d} {d}  {s_id:.4f}  {s_nm:.4f}  {diff:.1e}  "
                  f"{s_ac:.2e}  {np.sqrt(N * w[:d + 1].min()) * s_nm:.2e}  {bool(np.all(w >= N ** -5.0))}  {mineig:.1e}")


def section_D(nsamp=4000):
    print("\n== D: Monte Carlo E log|J| vs homogeneity/circle-averaging lower bound ==")
    lo, mu = -0.4, 0.8   # wide enough that theta + j/N, j <= d, fits for these small N
    for (m, R, b, L) in [(1, 2, 1, 2), (1, 2, 1, 3), (2, 3, 1, 3), (1, 3, 1, 3)]:
        q = R - m
        N = m * L
        d = q * b
        Cm = banded_C(m, R)
        theta = lo + 0.3 * (mu - d / N)
        w, A, Z = build_representation(N, lo, mu, theta, d)
        T = full_toeplitz(N, lo, mu, Z)
        Rem = T - sum(w[j] * np.outer(A[j], A[j].conj()) for j in range(d + 1))
        ev, evec = np.linalg.eigh((Rem + Rem.conj().T) / 2)
        Bw = evec * np.sqrt(np.clip(ev, 0, None))[None, :]     # W = Bw @ xi
        kept = list(range(d))
        nG = d + 1
        # Gaussian vector layout: U (m*N) | G (R*m*nG) | xi (R*m*N)
        def unpack(gam):
            u = gam[:m * N].reshape(m, N)
            G = gam[m * N:m * N + R * m * nG].reshape(R, m, nG)
            xi = gam[m * N + R * m * nG:].reshape(R, m, N)
            return u, G, xi
        def jac(gam):
            u, G, xi = unpack(gam)
            cols = []
            for i in range(m):
                blk = np.zeros((R * N, N), complex)
                for r in range(R):
                    h = (A.T * np.sqrt(w)[None, :]) @ G[r, i] + Bw @ xi[r, i]
                    blk[r * N:(r + 1) * N, :] = np.diag(h)
                cols.append(blk)
            for r in range(R):
                for i in range(m):
                    blk = np.zeros((R * N, len(kept)), complex)
                    for t, j in enumerate(kept):
                        blk[r * N:(r + 1) * N, t] = u[i] * np.sqrt(w[j]) * A[j]
                    cols.append(blk)
            return np.hstack(cols)
        # witness point
        dim = m * N + R * m * nG + R * m * N
        g0 = np.zeros(dim, complex)
        for i in range(m):
            g0[i * N:(i + 1) * N] = np.exp(2j * np.pi * np.arange(N) * (i * L) / N)
        for r in range(R):
            for i in range(m):
                if 0 <= r - i <= q:
                    j = (r - i) * b
                    g0[m * N + (r * m + i) * nG + j] = Cm[r, i] / np.sqrt(w[j])
        J0 = jac(g0)
        Qb, _ = np.linalg.qr(J0)
        D = J0.shape[1]
        logJ0 = np.linalg.slogdet(Qb.conj().T @ J0)[1]
        bound = logJ0 - D * np.log(np.linalg.norm(g0)) - D * EULER / 2
        vals = []
        for _ in range(nsamp):
            gam = (rng.normal(size=dim) + 1j * rng.normal(size=dim)) / np.sqrt(2)
            vals.append(np.linalg.slogdet(Qb.conj().T @ jac(gam))[1])
        vals = np.array(vals)
        print(f"   (m,R,b,L)=({m},{R},{b},{L}) N={N} D={D}: log|J(g0)|={logJ0:.2f}, "
              f"||g0||={np.linalg.norm(g0):.1f}; bound={bound:.2f} <= "
              f"MC E log|J|={vals.mean():.2f} (+-{2 * vals.std() / np.sqrt(nsamp):.2f})")


if __name__ == "__main__":
    section_A()
    section_B()
    section_C()
    section_D()
